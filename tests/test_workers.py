"""Local-only adapter tests. No Codex/Claude model completion is requested."""
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import time
import unittest
from unittest import mock

from tools.proof_orchestrator import workers


def record(stdout="", stderr="", code=0):
    streams = {}
    for name, text in (("stdout", stdout), ("stderr", stderr)):
        data = text.encode()
        streams[name] = {"bytes": len(data), "saved": len(data), "first": data, "tail": data}
    return {"exit_code": code, "duration": 0.01, "timed_out": False,
            "killed_process_group": False, "streams": streams}


class CapabilityTests(unittest.TestCase):
    def test_explicit_proxy_matches_clean_launchd_environment(self):
        cfg={"agents":{"claude":{"require_explicit_proxy":True,"env":{
            "HTTP_PROXY":"http://127.0.0.1:7897","HTTPS_PROXY":"http://127.0.0.1:7897"}}}}
        with mock.patch.dict(os.environ, {"ANTHROPIC_API_KEY":"secret", "ANTHROPIC_AUTH_TOKEN":"secret",
                "ANTHROPIC_BASE_URL":"https://wrong.invalid", "https_proxy":"http://wrong.invalid",
                "ALL_PROXY":"socks://wrong.invalid"}, clear=True):
            env=workers.worker_environment("claude",cfg)
        self.assertFalse(any(k in env for k in ("ANTHROPIC_API_KEY","ANTHROPIC_AUTH_TOKEN","ANTHROPIC_BASE_URL")))
        self.assertEqual(env["HTTP_PROXY"],env["http_proxy"])
        self.assertEqual(env["HTTPS_PROXY"],env["https_proxy"])
        self.assertEqual(env["ALL_PROXY"],"")
        with self.assertRaises(ValueError):
            workers.worker_environment("claude",{"require_explicit_proxy":True})
    @mock.patch.object(workers.shutil, "which", return_value="/local/codex")
    @mock.patch.object(workers, "_execute")
    def test_codex_subscription_does_not_prove_model_or_quota(self, execute, _which):
        execute.side_effect = [record("usage"), record(stderr="Logged in using ChatGPT")]
        value = workers.capability_probe("codex", {})
        self.assertTrue(value["available"])
        self.assertEqual(value["auth_method"], "chatgpt")
        self.assertEqual(value["subscription"], "authenticated_unverified")
        self.assertTrue(value["model_probe_required"])
        self.assertEqual([c.args[0][1:] for c in execute.call_args_list],
                         [["--help"], ["login", "status"]])

    @mock.patch.object(workers.shutil, "which", return_value="/local/claude")
    @mock.patch.object(workers, "_execute")
    def test_claude_cached_subscription_and_identity_redaction(self, execute, _which):
        execute.side_effect = [record("help"), record(json.dumps({
            "loggedIn": True, "authMethod": "claude.ai", "apiProvider": "firstParty",
            "subscriptionType": "max", "email": "private@example.invalid", "token": "secret"}))]
        value = workers.capability_probe("claude", {})
        self.assertTrue(value["available"])
        self.assertEqual(value["subscription"], "max")
        self.assertNotIn("private", json.dumps(value))
        self.assertNotIn("secret", json.dumps(value))

    @mock.patch.object(workers.shutil, "which", return_value="/local/cli")
    @mock.patch.object(workers, "_execute")
    def test_api_auth_and_unknown_plan_pause(self, execute, _which):
        execute.side_effect = [record("help"), record("Logged in using an API key: sk-redacted")]
        self.assertFalse(workers.capability_probe("codex", {})["available"])
        execute.side_effect = [record("help"), record(json.dumps({
            "loggedIn": True, "authMethod": "claude.ai", "subscriptionType": None}))]
        self.assertFalse(workers.capability_probe("claude", {})["available"])

    @mock.patch.object(workers.shutil, "which", return_value=None)
    def test_missing_cli(self, _which):
        self.assertEqual(workers.capability_probe("claude", {})["reason"], "cli_not_found")


class CommandTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()
        self.common = self.root / "common.git"
        self.gitdir = self.common / "worktrees" / "worker"
        self.gitdir.mkdir(parents=True)
        (self.common / "objects").mkdir()
        (self.root / ".git").write_text("gitdir: " + str(self.gitdir))
        (self.gitdir / "commondir").write_text("../..")
        (self.gitdir / "gitdir").write_text(str(self.root / ".git"))
        (self.gitdir / "HEAD").write_text("ref: refs/heads/auto/test\n")
        self.prompt = self.root / "prompt.txt"
        self.prompt.write_text("Prove the allocated lemma; do not use GUI.")

    def command(self, agent, mode="proof", **extra):
        spec = {"model": "gpt-example" if agent == "codex" else "fable", "worktree": str(self.root),
                "git_common_dir": str(self.common), "branch": "auto/test"}
        spec.update(extra)
        return workers.build_command(agent, {"agents": {agent: spec}}, self.prompt,
                                     self.root / "answer.json", mode)

    def test_codex_sandbox_explicit_model_json_and_prompt_literal(self):
        for mode in ("proof", "review"):
            cmd = self.command("codex", mode)
            self.assertIn("--json", cmd)
            if mode == "proof":
                self.assertNotIn("--sandbox", cmd)
                self.assertIn('default_permissions="proof-git"', cmd)
                self.assertIn('permissions.proof-git.extends=":workspace"', cmd)
                self.assertIn('permissions.proof-git.network.enabled=false', cmd)
                grants = [x for x in cmd if x.startswith("permissions.proof-git.filesystem=")]
                self.assertEqual(len(grants), 1)
                self.assertIn(json.dumps(str(self.common)) + '="read"', grants[0])
                self.assertTrue(any('/refs/heads/auto/test.lock' in x for x in grants))
                self.assertFalse(any('/config"="write"' in x or '/hooks"="write"' in x for x in grants))
            else:
                self.assertEqual(cmd[cmd.index("--sandbox") + 1], "read-only")
                self.assertFalse(any(x.startswith("permissions.proof-git") for x in cmd))
            self.assertEqual(cmd[cmd.index("--model") + 1], "gpt-example")
            self.assertEqual(cmd[-2], "--")
            self.assertEqual(cmd[-1], self.prompt.read_text())
            self.assertIn("--ignore-user-config", cmd)
        cmd = self.command("codex", "diagnostic", reasoning_effort="max")
        self.assertEqual(cmd[cmd.index("--sandbox") + 1], "read-only")
        self.assertIn('model_reasoning_effort="max"', cmd)

    def test_codex_git_profile_rejects_wrong_repository_branch_and_backlink(self):
        for extra in ({"git_common_dir": ""}, {"branch": "other"}, {"branch": "../escape"}):
            with self.assertRaises(ValueError):
                self.command("codex", **extra)
        (self.gitdir / "gitdir").write_text(str(self.root / "elsewhere"))
        with self.assertRaises(ValueError):
            self.command("codex")

    def test_detached_smoke_profile_has_no_branch_write_grant(self):
        (self.gitdir / "HEAD").write_text("a" * 40)
        args = workers.codex_git_profile_args(self.root, self.common, None)
        self.assertFalse(any('/refs/heads/' in x for x in args))

    def test_git_metadata_symlink_cannot_expand_the_trusted_scope(self):
        (self.common / "objects").rmdir()
        (self.common / "objects").symlink_to(self.root)
        with self.assertRaises(ValueError):
            self.command("codex")

    def test_claude_fable_dontask_granular_tools_no_bypass(self):
        cmd = self.command("claude")
        self.assertIn("-p", cmd)
        self.assertEqual(cmd[cmd.index("--permission-mode") + 1], "dontAsk")
        self.assertEqual(cmd[cmd.index("--model") + 1], "fable")
        self.assertIn("--no-chrome", cmd)
        self.assertIn("--safe-mode",cmd)
        self.assertIn("--no-session-persistence",cmd)
        self.assertFalse(set(cmd) & workers._FORBIDDEN_FLAGS)
        rules = cmd[cmd.index("--allowedTools") + 1]
        self.assertIn("Edit(//", rules)
        self.assertNotIn("Bash(*)", rules)
        self.assertIn("Bash(git add *)", rules)
        self.assertIn("Bash(git commit *)", rules)
        self.assertIn("Bash(git -c user.name=Claude-proof-engineer -c user.email=claude@local.invalid commit *)", rules)
        self.assertIn("Bash(git push *)", cmd[cmd.index("--disallowedTools") + 1])
        self.assertNotIn("Edit", self.command("claude", "review")[
            self.command("claude", "review").index("--tools") + 1])
        with self.assertRaises(ValueError):
            self.command("claude", "review", allowed_tools=[
                "Bash(git -c user.name=Claude-proof-engineer -c user.email=claude@local.invalid commit *)"])

    def test_reject_unrestricted_permissions_model_fallback_and_empty_prompt(self):
        for rules in (["Bash"], ["Bash(*)"], ["Edit"], ["*"]):
            with self.assertRaises(ValueError):
                self.command("claude", allowed_tools=rules)
        with self.assertRaises(ValueError):
            self.command("claude", model="another-model")
        with self.assertRaises(ValueError):
            self.command("codex", model="")
        self.prompt.write_text("")
        with self.assertRaises(ValueError):
            self.command("codex")


class ProcessTests(unittest.TestCase):
    def run_python(self, code, timeout=5, env=None):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        return workers.run_bounded([sys.executable, "-c", code], tmp.name,
                                   Path(tmp.name) / "logs", timeout, env)

    def test_success_and_environment_keys_removed(self):
        value = self.run_python(
            "import os,json;print(json.dumps({k:os.environ.get(k) for k in "
            "['OPENAI_API_KEY','ANTHROPIC_API_KEY','ANTHROPIC_AUTH_TOKEN','KEEP_ME']}))",
            env={"OPENAI_API_KEY": "secret1", "ANTHROPIC_API_KEY": "secret2",
                 "ANTHROPIC_AUTH_TOKEN": "secret3", "KEEP_ME": "yes"})
        self.assertEqual(value["classification"], "success")
        data = json.loads(Path(value["stdout_path"]).read_text())
        self.assertIsNone(data["OPENAI_API_KEY"])
        self.assertIsNone(data["ANTHROPIC_API_KEY"])
        self.assertIsNone(data["ANTHROPIC_AUTH_TOKEN"])
        self.assertEqual(data["KEEP_ME"], "yes")

    def test_both_streams_are_drained_and_logs_bounded(self):
        with mock.patch.object(workers, "MAX_OUTPUT_BYTES", 4096):
            value = self.run_python("import os;os.write(1,b'x'*200000);os.write(2,b'y'*200000)")
        self.assertEqual(value["classification"], "success")
        self.assertEqual(Path(value["stdout_path"]).stat().st_size, 4096)
        self.assertEqual(Path(value["stderr_path"]).stat().st_size, 4096)
        self.assertEqual(value["stdout_bytes"], 200000)
        self.assertTrue(value["stderr_truncated"])

    def test_log_is_visible_before_process_exit(self):
        import threading
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            result = {}
            def run():
                result.update(workers.run_bounded(
                    [sys.executable, "-c", "import time;print('started',flush=True);time.sleep(1)"],
                    tmp, root / "log", 4))
            thread = threading.Thread(target=run)
            thread.start()
            try:
                log = root / "log/stdout.log"
                deadline = time.monotonic() + 0.8
                while time.monotonic() < deadline and (not log.exists() or not log.read_bytes()):
                    time.sleep(0.01)
                self.assertEqual(log.read_bytes(), b"started\n")
                self.assertTrue(thread.is_alive(), "The assertion must observe a running process")
            finally:
                thread.join(timeout=5)
            self.assertFalse(thread.is_alive())
            self.assertEqual(result["classification"], "success")

    def test_timeout_kills_process_group_including_child(self):
        code = ("import subprocess,sys,time; "
                "p=subprocess.Popen([sys.executable,'-c','import time;time.sleep(60)']);"
                "print(p.pid,flush=True);time.sleep(60)")
        value = self.run_python(code, timeout=0.25)
        self.assertEqual(value["classification"], "timeout")
        self.assertTrue(value["killed_process_group"])
        self.assertLess(value["duration"], 3)
        child = int(Path(value["stdout_path"]).read_text().strip())
        # A killed child may briefly be a zombie awaiting its OS reaper; it
        # must not still be executing. ps is read-only and works on macOS/Linux.
        import subprocess
        status = subprocess.run(["ps", "-o", "stat=", "-p", str(child)],
                                capture_output=True, text=True).stdout.strip()
        self.assertTrue(not status or status.startswith("Z"), status)

    def test_nonzero_and_structured_error_never_fake_success(self):
        self.assertEqual(self.run_python(
            'print(\'{"type":"result","is_error":true,"result":"Enable extra usage to continue"}\')'
        )["classification"], "billing_required")
        self.assertEqual(self.run_python("import sys;sys.exit(2)")["classification"], "cli_error")
        self.assertEqual(self.run_python(
            'print(\'{"type":"result","is_error":true,"result":"usage limit reached"}\')'
        )["classification"], "quota_exhausted")
        self.assertEqual(self.run_python(
            'import sys;print("Requested model unavailable",file=sys.stderr);sys.exit(1)'
        )["classification"], "model_unavailable")
        self.assertEqual(self.run_python(
            'print("A proof may discuss quota without being an API error")'
        )["classification"], "success")
        self.assertEqual(self.run_python(
            'print(\'{"type":"error","message":"retry transport"}\');'
            'print(\'{"type":"turn.completed"}\')'
        )["classification"], "success")
        self.assertEqual(self.run_python(
            'print(\'{"type":"error","message":"retry transport"}\');'
            'print(\'{"type":"turn.failed","error":"quota"}\')'
        )["classification"], "quota_exhausted")

    def test_preserve_existing_logs_and_reject_bypass(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            workers.run_bounded([sys.executable, "-c", "pass"], tmp, p / "log", 2)
            with self.assertRaises(FileExistsError):
                workers.run_bounded([sys.executable, "-c", "pass"], tmp, p / "log", 2)
            for flag in workers._FORBIDDEN_FLAGS:
                with self.assertRaises(ValueError):
                    workers.run_bounded(["codex", flag], tmp, p / "x", 2)
            for arg in ("--sandbox=danger-full-access", "--permission-mode=bypassPermissions"):
                with self.assertRaises(ValueError):
                    workers.run_bounded(["codex", arg], tmp, p / "x", 2)


if __name__ == "__main__":
    unittest.main()
