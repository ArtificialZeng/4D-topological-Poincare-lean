"""Subscription-only CLI adapters; probes never request a model completion.

No shell is used. Claude's tool allowlist is a CLI permission boundary, not an
OS sandbox. The orchestrator must still enforce its worktree/task allocation.
Model entitlement and remaining quota require the separate real probe owned by
the orchestrator: a successful local login status is not proof of either.
"""
import json
import math
import os
from pathlib import Path
import re
import selectors
import shutil
import signal
import subprocess
import time


MAX_OUTPUT_BYTES = 1024 * 1024  # Per stream, on disk; pipes are always drained.
_EXCERPT_BYTES = 32768
_TERM_GRACE = 0.5
_FORBIDDEN_FLAGS = {
    "--dangerously-bypass-approvals-and-sandbox",
    "--dangerously-bypass-hook-trust", "--dangerously-skip-permissions",
    "--allow-dangerously-skip-permissions", "--yolo",
}
_PROVIDER_ENV = {
    "OPENAI_BASE_URL", "OPENAI_API_BASE", "OPENAI_ORG_ID", "OPENAI_PROJECT_ID",
    "ANTHROPIC_BASE_URL", "ANTHROPIC_CUSTOM_HEADERS",
    "CLAUDE_CODE_USE_BEDROCK", "CLAUDE_CODE_USE_VERTEX", "CLAUDE_CODE_USE_FOUNDRY",
    "GOOGLE_APPLICATION_CREDENTIALS", "AWS_PROFILE", "AWS_DEFAULT_PROFILE",
}


def _safe_env(extra=None):
    values = dict(os.environ)
    if extra is not None:
        values.update(extra)
    removed = []
    for key in list(values):
        upper = key.upper()
        if (upper in _PROVIDER_ENV or "API_KEY" in upper or "API_TOKEN" in upper
                or "AUTH_TOKEN" in upper or "ACCESS_TOKEN" in upper
                or "SECRET" in upper or upper.startswith("AWS_")
                or upper.startswith("AZURE_OPENAI_") or upper == "CLAUDE_CODE_OAUTH_TOKEN"):
            removed.append(key)
            del values[key]
    return values, sorted(removed)


def _settings(agent, config):
    if agent not in ("codex", "claude"):
        raise ValueError("Unsupported agent; expected codex or claude")
    result = dict(config)
    agents = config.get("agents", {})
    nested = agents.get(agent, config.get(agent, {}))
    if isinstance(nested, dict):
        result.update(nested)
    return result


def worker_environment(agent, config):
    """Identical sanitized environment for login probes and actual workers.

    Explicit per-worker proxy values also work when launchd has no shell
    environment. No credentials or account settings are written.
    """
    settings = _settings(agent, config)
    values, _ = _safe_env(settings.get("env"))
    # Machine commits must not inherit a human identity from global Git config.
    values['GIT_AUTHOR_NAME'] = values['GIT_COMMITTER_NAME'] = (
        'Claude proof engineer' if agent == 'claude' else 'Codex proof engineer')
    values['GIT_AUTHOR_EMAIL'] = values['GIT_COMMITTER_EMAIL'] = agent + '@local.invalid'
    if agent == "claude" and settings.get("require_explicit_proxy"):
        for key in ("HTTP_PROXY", "HTTPS_PROXY"):
            proxy = settings.get("env", {}).get(key)
            if not isinstance(proxy, str) or not proxy.startswith("http://127.0.0.1:"):
                raise ValueError("Claude requires its configured local HTTP/HTTPS proxy")
            values[key.lower()] = proxy
        values["ALL_PROXY"] = values["all_proxy"] = ""
    return values


def codex_git_profile_args(worktree, trusted_common_dir, expected_branch):
    """Invocation-only least-privilege Git profile; no configuration is written.

    ``expected_branch=None`` is reserved for an explicitly detached smoke tree.
    Production proof commands require their configured branch.
    """
    worktree = Path(worktree).resolve(strict=True)
    common = Path(trusted_common_dir).resolve(strict=True)
    pointer = worktree / ".git"
    raw = pointer.read_text().strip()
    if not raw.startswith("gitdir: "):
        raise ValueError("Proof workers require a linked Git worktree")
    gitdir = (worktree / raw[8:]).resolve(strict=True)
    if gitdir.parent != common / "worktrees":
        raise ValueError("Worker Git directory is outside the trusted repository")
    actual_common = (gitdir / (gitdir / "commondir").read_text().strip()).resolve(strict=True)
    if actual_common != common:
        raise ValueError("Worker common Git directory mismatch")
    if Path((gitdir / "gitdir").read_text().strip()).resolve() != pointer:
        raise ValueError("Worker Git backlink mismatch")
    head = (gitdir / "HEAD").read_text().strip()
    if expected_branch is None:
        if not re.fullmatch(r"[0-9a-f]{40,64}", head):
            raise ValueError("Smoke worktree must be detached")
    elif (not isinstance(expected_branch, str)
          or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*", expected_branch)
          or any(x in expected_branch for x in ("..", "//", "/."))
          or expected_branch.endswith(("/", ".", ".lock"))
          or head != "ref: refs/heads/" + expected_branch):
        raise ValueError("Worker branch mismatch or invalid branch")
    grants = {common: "read", gitdir: "read", common / "objects": "write"}
    for name in ("index", "HEAD", "COMMIT_EDITMSG", "logs/HEAD"):
        grants[gitdir / name] = "write"
        grants[gitdir / (name + ".lock")] = "write"
    if expected_branch is not None:
        for name in ("refs/heads/" + expected_branch, "logs/refs/heads/" + expected_branch):
            grants[common / name] = "write"
            grants[common / (name + ".lock")] = "write"
    args = ["-c", 'default_permissions="proof-git"',
            "-c", 'permissions.proof-git.extends=":workspace"',
            "-c", "permissions.proof-git.network.enabled=false"]
    for path in grants:
        if not path.resolve().is_relative_to(common):
            raise ValueError("Git metadata symlink escapes the trusted repository")
    # One inline TOML table avoids dotted-key parsing of dots in absolute paths.
    filesystem = ",".join(json.dumps(str(path)) + "=" + json.dumps(access)
                          for path, access in grants.items())
    args += ["-c", "permissions.proof-git.filesystem={" + filesystem + "}"]
    return args


def _kill_group(proc, sig):
    try:
        os.killpg(proc.pid, sig)
        return True
    except ProcessLookupError:
        return False


def _execute(argv, cwd, timeout_seconds, env, files=None, limit=MAX_OUTPUT_BYTES):
    """Bounded memory/disk capture, including a child holding inherited pipes."""
    started = time.monotonic()
    proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    selector = selectors.DefaultSelector()
    stats = {name: {"bytes": 0, "saved": 0, "first": b"", "tail": b""}
             for name in ("stdout", "stderr")}
    for name, pipe in (("stdout", proc.stdout), ("stderr", proc.stderr)):
        os.set_blocking(pipe.fileno(), False)
        selector.register(pipe, selectors.EVENT_READ, name)
    deadline = started + timeout_seconds
    timed_out = False
    killed = False
    term_time = None
    try:
        while selector.get_map() or proc.poll() is None:
            now = time.monotonic()
            if not timed_out and now >= deadline:
                timed_out = True
                term_time = now
                killed = _kill_group(proc, signal.SIGTERM) or killed
            if timed_out and term_time is not None and now >= term_time + _TERM_GRACE:
                killed = _kill_group(proc, signal.SIGKILL) or killed
                term_time = None
            for key, _ in selector.select(0.05):
                try:
                    data = os.read(key.fileobj.fileno(), 65536)
                except BlockingIOError:
                    continue
                if not data:
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                info = stats[key.data]
                info["bytes"] += len(data)
                info["first"] = (info["first"] + data)[:_EXCERPT_BYTES]
                info["tail"] = (info["tail"] + data)[-_EXCERPT_BYTES:]
                count = min(len(data), max(0, limit - info["saved"]))
                if files and count:
                    files[key.data].write(data[:count])
                    files[key.data].flush()  # Make bounded progress visible before CLI exit.
                info["saved"] += count
            # A detached grandchild is outside our process group. Do not let an
            # inherited pipe from it defeat the caller's wall-clock bound.
            if timed_out and now >= deadline + _TERM_GRACE + 1.0:
                for key in list(selector.get_map().values()):
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                break
        if timed_out:
            # The leader can exit on TERM before a TERM-ignoring descendant;
            # still kill the surviving group even when all pipes are closed.
            killed = _kill_group(proc, signal.SIGKILL) or killed
        proc.wait(timeout=1.0)
    except BaseException:
        _kill_group(proc, signal.SIGKILL)
        proc.wait(timeout=2.0)
        raise
    finally:
        selector.close()
        for pipe in (proc.stdout, proc.stderr):
            if not pipe.closed:
                pipe.close()
    return {"exit_code": proc.returncode, "duration": time.monotonic() - started,
            "timed_out": timed_out, "killed_process_group": killed, "streams": stats}


def _text(record, name):
    info = record["streams"][name]
    data = info["first"]
    if info["bytes"] > len(data):
        data += b"\n" + info["tail"]
    return data.decode("utf-8", errors="replace")


def _structured_error(text):
    failed = False
    for line in text.splitlines():
        try:
            value = json.loads(line)
        except (ValueError, TypeError):
            continue
        if not isinstance(value, dict):
            continue
        event = str(value.get("type", ""))
        subtype = str(value.get("subtype", ""))
        if event == "turn.completed":
            failed = False
        elif event == "result":
            failed = value.get("is_error") is True or subtype.startswith("error_")
        elif (value.get("is_error") is True or event in ("error", "turn.failed")
              or subtype.startswith("error_")):
            failed = True
    return failed


def _classify(record):
    if record["timed_out"]:
        return "timeout"
    text = _text(record, "stdout") + "\n" + _text(record, "stderr")
    if record["exit_code"] == 0 and not _structured_error(text):
        return "success"
    text = text.lower()
    checks = (
        ("billing_required", r"extra usage|enable.{0,30}(?:api billing|pay.as.you.go)|switch.{0,30}(?:api billing|api credits)|payment required"),
        ("quota_exhausted", r"rate.?limit|usage limit|quota|credit balance|insufficient credits|limit reached|out of credits"),
        ("authentication_required", r"not logged in|log.?in required|authentication|unauthorized|invalid api.?key|please (?:log|sign) in"),
        ("model_unavailable", r"model.{0,100}(?:not available|unavailable|not found|not supported|does not exist|access)|unsupported model"),
        ("permission_denied", r"permission denied|permission request|not allowed|requires approval"),
    )
    for label, pattern in checks:
        if re.search(pattern, text):
            return label
    return "cli_error"


def capability_probe(agent, config):
    """Read local CLI help/auth status only. Never claim model or quota access.

    ``available`` means a usable subscription-authenticated CLI, NOT model
    entitlement. API-key, unknown and unauthenticated states fail closed.
    No raw auth output, account identity or credential is returned/persisted.
    """
    settings = _settings(agent, config)
    binary = shutil.which(str(settings.get("executable", agent)))
    result = {"available": False, "auth_method": "unknown", "subscription": "unknown",
              "model_probe_required": True, "reason": "cli_not_found"}
    if not binary:
        return result
    env = worker_environment(agent, config)
    timeout = min(20.0, max(0.1, float(settings.get("probe_timeout_seconds", 8))))
    try:
        help_record = _execute([binary, "--help"], None, timeout, env, limit=65536)
        if help_record["exit_code"] != 0 or help_record["timed_out"]:
            result["reason"] = "cli_help_failed"
            return result
        args = [binary, "login", "status"] if agent == "codex" else [binary, "--safe-mode", "auth", "status", "--json"]
        auth = _execute(args, None, timeout, env, limit=65536)
    except (OSError, subprocess.SubprocessError):
        result["reason"] = "cli_probe_failed"
        return result
    if auth["timed_out"]:
        result["reason"] = "auth_status_timeout"
        return result
    raw = _text(auth, "stdout") + "\n" + _text(auth, "stderr")
    if agent == "codex":
        if auth["exit_code"] == 0 and "chatgpt" in raw.lower() and "api key" not in raw.lower():
            result.update(available=True, auth_method="chatgpt", subscription="authenticated_unverified")
        elif "api key" in raw.lower():
            result.update(auth_method="api_key", reason="api_auth_not_permitted")
            return result
    else:
        try:
            data = json.loads(_text(auth, "stdout"))
        except ValueError:
            data = {}
        if isinstance(data, dict):
            method = str(data.get("authMethod", "")).lower()
            plan = str(data.get("subscriptionType", "")).lower()
            provider = str(data.get("apiProvider", "")).lower()
            if data.get('apiKeySource'):
                result.update(auth_method='api_key',reason='api_key_source_not_permitted')
                return result
            if "api" in method and "oauth" not in method:
                result.update(auth_method="api_key", reason="api_auth_not_permitted")
                return result
            if (auth["exit_code"] == 0 and data.get("loggedIn") is True
                    and method in ("claude.ai", "oauth", "claudeai")
                    and plan in ("pro", "max", "team", "enterprise")
                    and provider in ("firstparty", "", "none")):
                result.update(available=True, auth_method="claude_subscription", subscription=plan)
    result["reason"] = ("subscription_login_present_model_and_quota_unverified"
                        if result["available"] else "subscription_login_not_confirmed")
    return result


def build_command(agent, config, prompt_path, output_path, mode="proof"):
    """Construct explicit-model, noninteractive commands; perform no CLI call."""
    if mode not in ("proof", "review", "diagnostic"):
        raise ValueError("mode must be proof, review or diagnostic")
    settings = _settings(agent, config)
    model = settings.get("model")
    if not isinstance(model, str) or not model.strip() or model.startswith("-"):
        raise ValueError("An explicit model is required; availability must be probed separately")
    binary = str(settings.get("executable", agent))
    worktree = Path(settings.get("worktree", settings.get("cwd", "."))).resolve()
    prompt = Path(prompt_path).read_text(encoding="utf-8")
    if not prompt.strip() or len(prompt.encode("utf-8")) > 65536:
        raise ValueError("Prompt must be nonempty and at most 64 KiB")
    output = str(Path(output_path).resolve())
    if agent == "codex":
        command = [binary, "--ask-for-approval", "never", "exec", "--ignore-user-config",
                "--json", "--model", model,
                "--cd", str(worktree), "--output-last-message", output]
        if mode == "proof":
            if not settings.get("git_common_dir") or not settings.get("branch"):
                raise ValueError("Codex proof requires trusted git_common_dir and branch")
            command += codex_git_profile_args(worktree, settings["git_common_dir"], settings["branch"])
        else:
            command += ["--sandbox", "read-only"]
        effort = settings.get("reasoning_effort")
        if effort:
            if effort not in ("minimal", "low", "medium", "high", "xhigh", "max"):
                raise ValueError("Unsupported explicit reasoning effort")
            command += ["-c", "model_reasoning_effort=" + json.dumps(effort)]
        return command + ["--", prompt]
    if model not in {"fable", "claude-opus-5-5"}:
        raise ValueError("Claude worker requires an explicitly authorized model; no automatic fallback")
    read_rules = ["Read", "Glob", "Grep", "Bash(rg *)", "Bash(git status*)",
                  "Bash(git diff*)", "Bash(git log*)", "Bash(git show*)"]
    write_rules = ["Edit(/" + str(worktree) + "/**)", "Write(/" + str(worktree) + "/**)",
                   "Bash(python3 tools/lean_check.py *)", "Bash(lean *)", "Bash(lake env lean *)",
                   "Bash(git add *)", "Bash(git commit *)"]
    write_rules += ['Bash(git -c user.name=Claude-proof-engineer '
                    '-c user.email=claude@local.invalid commit *)']
    rules = settings.get("allowed_tools", read_rules + (write_rules if mode == "proof" else []))
    if not isinstance(rules, (list, tuple)) or not rules:
        raise ValueError("Claude requires an explicit nonempty tool allowlist")
    for rule in rules:
        if (not isinstance(rule, str) or rule in ("*", "Bash", "Bash(*)", "Bash(**)", "Edit", "Write")
                or not re.fullmatch(r"(?:Read|Glob|Grep|Edit\([^\r\n]+\)|Write\([^\r\n]+\)|Bash\([^\r\n]+\))", rule)):
            raise ValueError("Unrestricted or unsupported Claude tool rule")
        if rule.startswith("Bash(") and re.search(r"\bgit\s+(?:push|reset|clean)\b", rule):
            raise ValueError("Remote push and destructive Git commands are not allowed")
        if mode != "proof" and (rule.startswith(("Edit", "Write"))
                                or re.search(r"\bgit\b[^)\r\n]*\b(?:add|commit)\b", rule)):
            raise ValueError("Read-only modes do not allow write tools")
    tools = "Read,Glob,Grep,Bash" + (",Edit,Write" if mode == "proof" else "")
    command = [binary, "-p", "--model", model, "--permission-mode", "dontAsk",
            "--safe-mode", "--no-session-persistence",
            "--output-format", "json", "--no-chrome", "--strict-mcp-config",
            "--mcp-config", '{"mcpServers":{}}', "--tools", tools,
            "--allowedTools", ",".join(rules), "--disallowedTools",
            "Bash(git push *),Bash(git reset *),Bash(git clean *)"]
    effort = settings.get("effort")
    if effort:
        if effort not in ("low", "medium", "high", "xhigh", "max"):
            raise ValueError("Unsupported explicit Claude effort")
        command += ["--effort", effort]
    return command + ["--", prompt]


def run_bounded(argv, cwd, log_dir, timeout_seconds, env=None):
    """Run one process group, cap each log, kill its group on wall timeout.

    stdout/stderr are captured in files, not printed. The caller owns worker
    locking, subscription/model checks, prompt allocation and any retry policy.
    This function never retries or falls back to a different model/provider.
    """
    if not isinstance(argv, (list, tuple)) or not argv or not all(isinstance(x, str) for x in argv):
        raise ValueError("argv must be a nonempty string list; shell commands are not accepted")
    if any(x.split("=", 1)[0] in _FORBIDDEN_FLAGS for x in argv):
        raise ValueError("Permission/sandbox bypass flag rejected")
    for index, arg in enumerate(argv):
        for key, bad in (("--sandbox", "danger-full-access"), ("-s", "danger-full-access"),
                         ("--permission-mode", "bypassPermissions")):
            if arg == key + "=" + bad or (arg == key and index + 1 < len(argv) and argv[index + 1] == bad):
                raise ValueError("Permission/sandbox bypass mode rejected")
    timeout = float(timeout_seconds)
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("timeout_seconds must be finite and positive")
    directory = Path(log_dir)
    directory.mkdir(parents=True, exist_ok=True)
    paths = {n: directory / (n + ".log") for n in ("stdout", "stderr")}
    values, removed = _safe_env(env)
    started = time.monotonic()
    try:
        with paths["stdout"].open("xb") as out, paths["stderr"].open("xb") as err:
            result = _execute(list(argv), str(cwd), timeout, values,
                              files={"stdout": out, "stderr": err}, limit=MAX_OUTPUT_BYTES)
    except FileExistsError:
        raise  # Preserve previous evidence; caller must choose a fresh log_dir.
    except OSError as error:
        return {"exit_code": None, "classification": "spawn_error",
                "duration": time.monotonic() - started,
                "error_type": type(error).__name__,
                "stdout_path": str(paths["stdout"]), "stderr_path": str(paths["stderr"])}
    return {"exit_code": result["exit_code"], "classification": _classify(result),
            "duration": result["duration"], "stdout_path": str(paths["stdout"]),
            "stderr_path": str(paths["stderr"]), "timed_out": result["timed_out"],
            "killed_process_group": result["killed_process_group"],
            "stdout_bytes": result["streams"]["stdout"]["bytes"],
            "stderr_bytes": result["streams"]["stderr"]["bytes"],
            "stdout_truncated": result["streams"]["stdout"]["bytes"] > MAX_OUTPUT_BYTES,
            "stderr_truncated": result["streams"]["stderr"]["bytes"] > MAX_OUTPUT_BYTES,
            "removed_environment_names": removed}
