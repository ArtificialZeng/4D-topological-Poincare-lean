"""Security-boundary tests; every Git write is in a disposable fixture repo.

The fake Lean executable tests orchestration, not mathematical correctness.
The optional real-tool smoke test uses the pinned integration environment.
Run: python3 -B -m unittest discover -s tests -p test_validation.py -v
"""

import ast
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "candidate_validation", ROOT / "tools/proof_orchestrator/validation.py")
v = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(v)

FAKE_LEAN = r'''#!/usr/bin/env python3
import os,re,sys
from pathlib import Path
if '--version' in sys.argv:
 print('Lean (version 4.35.0, fixture-only)');sys.exit(0)
objects=Path(os.environ['LEAN_PATH'].split(os.pathsep)[0])
if '--stdin' in sys.argv:
 code=sys.stdin.read()
 match=re.search(r'let targets : Array Name := #\[(.*?)\]',code)
 modules=re.findall(r'`([A-Za-z_][A-Za-z0-9_]*)',match.group(1))
 if any(b'forbidden_axiom' in (objects/(m+'.olean')).read_bytes() for m in modules):
  print('error: Bad axioms fixture');sys.exit(1)
 for m in modules:print('MODULE\t'+m)
 print('LOAD\tInit\t/fixture/toolchain/Init.olean')
 for m in modules:print('LOAD\t'+m+'\t'+str(objects/(m+'.olean')))
 for m in modules:
  if b'audit_reader_zero' in (objects/(m+'.olean')).read_bytes():continue
  print('DECL\t'+m+'\t'+m+'.proof\tfalse\tfalse\t[propext]')
  print('DECL\t'+m+'\t_private.'+m+'.0.helper\ttrue\ttrue\t[Classical.choice]')
  print('DECL\t'+m+'\t'+m+'.proof._eq_1\ttrue\tfalse\t[Quot.sound]')
 sys.exit(0)
source=next(Path(x)for x in sys.argv if x.endswith('.lean'))
body=source.read_bytes()
if b'compile_fail' in body:
 print('error: fixture compilation failed');sys.exit(1)
output=Path(sys.argv[sys.argv.index('-o')+1])
if b'fail_duplicate_compile' in body and 'duplicate-objects' in output.parts:
 print('error: duplicate fixture compilation failed');sys.exit(1)
output.write_bytes(b'fixture-object:'+body)
'''


class RepositoryTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="proof-validation-test-")
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name).resolve()
        self.repo = self.directory / "repo"
        self.repo.mkdir()
        self.tool = self.directory / "bin/lean"
        self.tool.parent.mkdir()
        self.tool.write_text(FAKE_LEAN)
        self.tool.chmod(0o755)
        self.legacy = self.directory / "legacy"
        self.legacy.mkdir()
        self.env = os.environ.copy()
        for key in list(self.env):
            if key.startswith("GIT_"):
                self.env.pop(key)
        self.env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_AUTHOR_NAME="Fixture", GIT_AUTHOR_EMAIL="fixture@local.invalid",
                        GIT_COMMITTER_NAME="Fixture", GIT_COMMITTER_EMAIL="fixture@local.invalid")
        self.git("init", "-q")
        local = {"lean": str(self.tool), "legacy_root": str(self.legacy)}
        self.base = self.commit({
            "coord/LOCAL_ENVIRONMENT.json": json.dumps(local).encode(),
            "proofs/Proof.lean": b"theorem proof : True := True.intro\n",
        })
        self.git("symbolic-ref", "HEAD", "refs/heads/integration")
        self.git("update-ref", "refs/heads/integration", self.base)
        self.git("read-tree", "--reset", "-u", self.base)
        self.candidate = self.commit({"proofs/Proof.lean": b"theorem proof : True := by trivial\n"}, self.base)
        self.config = {"root": str(self.repo), "runtime_dir": str(self.repo / ".git/proof-orchestrator"),
                       "validation_timeout_seconds": 30}
        self.review = {"status": "PASS", "candidate_sha": self.candidate,
                       "owner": "codex", "reviewer": "claude", "semantic_checked": True}

    def git(self, *args, data=None, extra_env=None):
        env = dict(self.env)
        if extra_env:
            env.update(extra_env)
        proc = subprocess.run(["git", "-C", str(self.repo), *args], input=data,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if proc.returncode:
            raise RuntimeError(proc.stderr.decode())
        return proc.stdout

    def commit(self, changes, parent=None):
        """Build fixture objects with plumbing; never invoke git commit."""
        index = self.directory / "fixture-index"
        env = {"GIT_INDEX_FILE": str(index)}
        if parent:
            self.git("read-tree", parent, extra_env=env)
        else:
            self.git("read-tree", "--empty", extra_env=env)
        for path, value in changes.items():
            if value is None:
                self.git("update-index", "--force-remove", "--", path, extra_env=env)
                continue
            mode, body = value if isinstance(value, tuple) else ("100644", value)
            blob = body.decode() if mode == "160000" else self.git("hash-object", "-w", "--stdin", data=body).decode().strip()
            self.git("update-index", "--add", "--cacheinfo", mode + "," + blob + "," + path, extra_env=env)
        tree = self.git("write-tree", extra_env=env).decode().strip()
        args = ["commit-tree", tree]
        if parent:
            args += ["-p", parent]
        return self.git(*args, data=b"Disposable fixture\n").decode().strip()

    def task(self, sha=None, base=None, sources=None):
        return {"id": "CX-TEST", "owner": "codex", "candidate_sha": sha or self.candidate,
                "base_sha": base or self.base, "allowed_paths": ["proofs/"],
                "sources": sources or ["proofs/Proof.lean"]}

    def gate(self, sha=None, task=None):
        result = v.run_lean_gate(self.repo, sha or self.candidate, task or self.task(), self.config)
        self.assertEqual(result["status"], "PASS", result)
        return result

    def validate(self, receipt=None, review=None, sha=None, base=None, scopes=None):
        return v.validate_candidate(self.repo, sha or self.candidate, base or self.base,
                                    scopes or ["proofs/"], review or self.review,
                                    receipt if receipt is not None else {}, "codex")

    def test_valid_gate_and_independent_review(self):
        receipt = self.gate()
        result = self.validate(receipt)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["all_owned_count"], 3)
        declarations = receipt["axioms"]["declarations"]
        self.assertTrue(any(d["private"] for d in declarations))
        self.assertTrue(any(d["internal"] and not d["private"] for d in declarations))
        self.assertIn("not L3", receipt["dependency_scope"])
        self.assertEqual(self.git("rev-parse", "HEAD").decode().strip(), self.base)

    def test_exact_sha_required_not_symbolic_or_shell_input(self):
        for bad in ("HEAD", self.candidate[:12], self.candidate.upper(), " " + self.candidate,
                    "a" * 39, "a" * 41, "$(touch pwned)", self.candidate + "; true"):
            with self.subTest(sha=bad):
                result = self.validate(sha=bad)
                self.assertFalse(result["ok"])
        self.assertFalse((self.repo / "pwned").exists())

    def test_wrong_or_unrelated_base_rejected(self):
        unrelated = self.commit({"unrelated.txt": b"unrelated"})
        result = self.validate(base=unrelated)
        self.assertIn("ancestor", " ".join(result["errors"]))

    def test_scope_prefix_collision_and_rename_are_rejected(self):
        bad = self.commit({"proofs-other/Other.lean": b"theorem other : True := True.intro"}, self.base)
        self.assertIn("scope", " ".join(self.validate(sha=bad)["errors"]))
        renamed = self.commit({"proofs/Proof.lean": None, "elsewhere/Proof.lean": b"old"}, self.base)
        self.assertIn("scope", " ".join(self.validate(sha=renamed)["errors"]))

    def test_unsafe_scope_patterns_and_parent_traversal_fail(self):
        for scope in ("/", "../", "proofs/../", "proof*", "proofs/**/other", ""):
            with self.subTest(scope=scope):
                self.assertFalse(self.validate(scopes=[scope])["ok"])

    def test_trailing_recursive_directory_scope_is_supported(self):
        receipt = self.gate()
        self.assertTrue(self.validate(receipt, scopes=["proofs/**"])["ok"])
        self.assertTrue(self.validate(receipt, scopes=["proofs/Proof.lean"])["ok"])

    def test_core_configuration_is_protected_even_when_whitelisted(self):
        for path in ("tools/evil.py", "AGENTS.md", "proofs/lakefile.lean",
                     "coord/LOCAL_ENVIRONMENT.json", "coord/orchestrator/config.json",
                     "coord/proof-orchestrator/config.json", "sources/readonly.lean", ".gitattributes"):
            with self.subTest(path=path):
                candidate = self.commit({path: b"changed"}, self.base)
                result = self.validate(sha=candidate, scopes=[path])
                self.assertIn("Protected", " ".join(result["errors"]))

    def test_symlink_and_submodule_tree_entries_are_rejected(self):
        candidate = self.commit({"proofs/link": ("120000", b"../../outside")}, self.base)
        result = self.validate(sha=candidate)
        self.assertIn("Symlink", " ".join(result["errors"]))
        candidate = self.commit({"proofs/Proof.lean": ("120000", b"../target")}, self.base)
        result = self.validate(sha=candidate)
        self.assertIn("Symlink", " ".join(result["errors"]))
        # A gitlink directly names a commit; it must never be treated as source.
        sub = self.commit({"proofs/module": ("160000", self.base.encode())}, self.base)
        result = self.validate(sha=sub)
        self.assertTrue(any("Symlink/submodule" in e for e in result["errors"]), result)

    def test_free_standing_pass_dictionary_is_not_evidence(self):
        fake = {"status": "PASS", "candidate_sha": self.candidate, "kernel": True,
                "axioms": True, "all_owned": True}
        self.assertFalse(self.validate(fake)["ok"])

    def test_malformed_review_and_receipt_fail_closed(self):
        for malformed in (None, [], "PASS", 1, {"status": "PASS", "receipt_path": []}):
            with self.subTest(value=malformed):
                result = v.validate_candidate(self.repo, self.candidate, self.base,
                                              ["proofs/"], self.review, malformed, "codex")
                self.assertEqual(result["status"], "FAIL")

    def test_relabelled_persisted_receipt_does_not_fake_exact_sha_gate(self):
        receipt = self.gate()
        other = self.commit({"proofs/note.txt": b"different immutable candidate"}, self.candidate)
        forged = copy.deepcopy(receipt)
        path = Path(forged.pop("receipt_path"))
        forged.pop("receipt_sha256")
        forged["candidate_sha"] = other
        forged["worktree_head_after"] = other
        body = v._json_bytes(forged)
        path.write_bytes(body)
        supplied = dict(forged, receipt_path=str(path), receipt_sha256=hashlib.sha256(body).hexdigest())
        review = dict(self.review, candidate_sha=other)
        result = self.validate(supplied, review=review, sha=other)
        self.assertFalse(result["ok"])
        self.assertIn("worktree", " ".join(result["errors"]))

    def test_review_is_exact_independent_and_semantic(self):
        receipt = self.gate()
        edits = ({"candidate_sha": self.base}, {"reviewer": " CODEX "},
                 {"semantic_checked": 1}, {"status": "AUTHOR_PASS"},
                 {"owner": "other"}, {"reviewer": ""})
        for edit in edits:
            with self.subTest(edit=edit):
                review = dict(self.review, **edit)
                self.assertFalse(self.validate(receipt, review=review)["ok"])

    def test_modified_or_stale_receipt_is_rejected(self):
        receipt = self.gate()
        altered = copy.deepcopy(receipt)
        altered["owner"] = "someone-else"
        self.assertFalse(self.validate(altered)["ok"])
        next_sha = self.commit({"proofs/Proof.lean": b"theorem next : True := True.intro"}, self.base)
        review = dict(self.review, candidate_sha=next_sha)
        self.assertFalse(self.validate(receipt, review=review, sha=next_sha)["ok"])

    def test_tampered_log_or_object_rejected(self):
        receipt = self.gate()
        run = Path(receipt["receipt_path"]).parent
        log = run / "axioms.txt"
        old = log.read_bytes()
        log.write_bytes(old + b"tampered\n")
        self.assertFalse(self.validate(receipt)["ok"])
        log.write_bytes(old)
        obj = run / "objects/Proof.olean"
        obj.write_bytes(b"replacement")
        self.assertFalse(self.validate(receipt)["ok"])

    def test_receipt_symlink_and_outside_control_store_rejected(self):
        receipt = self.gate()
        outside = self.directory / "receipt.json"
        outside.write_bytes(Path(receipt["receipt_path"]).read_bytes())
        self.assertFalse(self.validate(dict(receipt, receipt_path=str(outside)))["ok"])
        alias = Path(receipt["receipt_path"]).parent / "alias"
        alias.symlink_to(Path(receipt["receipt_path"]).parent, target_is_directory=True)
        escaped = dict(receipt, receipt_path=str(alias / "receipt.json"))
        self.assertFalse(self.validate(escaped)["ok"])

    def test_changed_source_cannot_be_omitted(self):
        sha = self.commit({"proofs/Other.lean": b"theorem other : True := True.intro"}, self.candidate)
        task = self.task(sha=sha)
        result = v.run_lean_gate(self.repo, sha, task, self.config)
        self.assertEqual(result["status"], "FAIL")
        self.assertIn("omitted", " ".join(result["errors"]))

    def test_failed_compile_and_axioms_are_not_passes_and_worktree_is_retained(self):
        for body in (b"compile_fail", b"forbidden_axiom"):
            with self.subTest(body=body):
                sha = self.commit({"proofs/Proof.lean": body}, self.base)
                result = v.run_lean_gate(self.repo, sha, self.task(sha), self.config)
                self.assertEqual(result["status"], "FAIL")
                self.assertTrue(result["worktree_retained"])
                self.assertTrue(Path(result["worktree"]).is_dir())
                self.assertTrue(Path(result["receipt_path"]).is_file())
                self.assertEqual(self.git("rev-parse", "HEAD").decode().strip(), self.base)

    def test_dependency_target_fallback_is_rejected(self):
        cache = self.legacy / "stable435/formal/.lake/build/lib/lean"
        cache.mkdir(parents=True)
        (cache / "Proof.olean").write_bytes(b"author target fallback")
        result = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
        self.assertEqual(result["status"], "FAIL")
        self.assertIn("fallback", " ".join(result["errors"]))

    def test_gate_compiles_commit_not_dirty_author_checkout(self):
        own_source = self.repo / "proofs/Proof.lean"
        own_source.write_text("compile_fail -- uncommitted working tree content\n")
        before = own_source.read_bytes()
        receipt = self.gate()
        self.assertEqual(own_source.read_bytes(), before)
        self.assertTrue(self.validate(receipt)["ok"])

    def test_conflict_probe_does_not_damage_integration(self):
        local = self.commit({"proofs/Proof.lean": b"conflicting integration body\n"}, self.base)
        self.git("read-tree", "--reset", "-u", local)
        self.git("update-ref", "refs/heads/integration", local)
        head_before = self.git("rev-parse", "HEAD")
        index_before = self.git("write-tree")
        files_before = (self.repo / "proofs/Proof.lean").read_bytes()
        result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result["status"], "FAIL", result)
        self.assertFalse(result["integration_updated"])
        self.assertEqual(self.git("rev-parse", "HEAD"), head_before)
        self.assertEqual(self.git("write-tree"), index_before)
        self.assertEqual((self.repo / "proofs/Proof.lean").read_bytes(), files_before)
        self.assertEqual(self.git("status", "--porcelain"), b"")
        self.assertTrue(Path(result["worktree"]).is_dir())

    def test_successful_probe_requires_distinct_assembled_union_gate(self):
        result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result["status"], "PASS", result)
        self.assertTrue(result["requires_union_gate"])
        self.assertFalse(result["integration_updated"])
        self.assertEqual(self.git("rev-parse", "HEAD").decode().strip(), self.base)
        assembled = result["assembled_sha"]
        self.assertEqual(self.git("show", assembled + ":proofs/Proof.lean"),
                         self.git("show", self.candidate + ":proofs/Proof.lean"))
        self.assertNotEqual(assembled, self.candidate)
        candidate_receipt = self.gate()
        review = dict(self.review, candidate_sha=assembled)
        self.assertFalse(self.validate(candidate_receipt, review=review, sha=assembled)["ok"])
        union = self.gate(sha=assembled, task=self.task(sha=assembled, base=result["integration_head"]))
        self.assertTrue(self.validate(union, review=review, sha=assembled)["ok"])

    def test_verbatim_prepublished_contract_is_idempotent_but_not_proof(self):
        path = 'coord/tasks/T.md'
        local = self.commit({path: b'exact previously published contract\n'}, self.base)
        candidate = self.commit({path: b'exact previously published contract\n',
                                'proofs/Proof.lean': b'theorem proof : True := by trivial\n'}, self.base)
        self.git('read-tree', '--reset', '-u', local)
        self.git('update-ref', 'refs/heads/integration', local)
        result = v.probe_cherry_pick(self.repo, candidate, self.base, self.config)
        self.assertEqual(result['status'], 'PASS', result)
        self.assertEqual(result['already_present_identical_contracts'][0]['path'], path)
        self.assertTrue(result['requires_union_gate'])
        self.assertEqual(self.git('rev-parse', 'HEAD').decode().strip(), local)
        self.assertEqual(self.git('show', result['assembled_sha'] + ':' + path),
                         self.git('show', candidate + ':' + path))

    def test_changed_prepublished_contract_remains_a_conflict(self):
        path = 'coord/tasks/T.md'
        local = self.commit({path: b'another contract\n'}, self.base)
        candidate = self.commit({path: b'candidate contract\n'}, self.base)
        self.git('read-tree', '--reset', '-u', local)
        self.git('update-ref', 'refs/heads/integration', local)
        result = v.probe_cherry_pick(self.repo, candidate, self.base, self.config)
        self.assertEqual(result['status'], 'FAIL', result)
        self.assertEqual(result.get('already_present_identical_contracts'), [])

    def test_identical_added_lean_source_is_not_omitted(self):
        path = 'proofs/Extra.lean'
        local = self.commit({path: b'theorem extra : True := True.intro\n'}, self.base)
        candidate = self.commit({path: b'theorem extra : True := True.intro\n'}, self.base)
        self.git('read-tree', '--reset', '-u', local)
        self.git('update-ref', 'refs/heads/integration', local)
        result = v.probe_cherry_pick(self.repo, candidate, self.base, self.config)
        self.assertEqual(result['status'], 'FAIL', result)
        self.assertEqual(result.get('already_present_identical_contracts'), [])

    def test_dirty_integration_does_not_get_probed(self):
        (self.repo / "proofs/Proof.lean").write_text("uncommitted integration work")
        result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result["status"], "FAIL")
        self.assertIn("dirty", " ".join(result["errors"]))

    def duplicate_audit_task(self, body=b"import Proof\n-- audit_reader_zero\n", second=None,
                             first_path=None, second_path=None):
        first_path = first_path or "coord/milestones/CX-TEST/first/AllOwned.lean"
        second_path = second_path or "coord/milestones/CX-TEST/second/AllOwned.lean"
        candidate = self.commit({first_path: body, second_path: body if second is None else second}, self.candidate)
        task = self.task(candidate, sources=["proofs/Proof.lean", first_path, second_path])
        task["allowed_paths"] = ["proofs/", "coord/milestones/"]
        review = dict(self.review, candidate_sha=candidate)
        return candidate, task, review

    def reseal_fixture_receipt(self, receipt):
        # Test structural checks beyond the outer receipt/artifact hash boundary.
        value = {k: x for k, x in receipt.items() if k not in ("receipt_path", "receipt_sha256")}
        path = Path(receipt["receipt_path"])
        payload = v._json_bytes(value)
        path.write_bytes(payload)
        return dict(value, receipt_path=str(path), receipt_sha256=hashlib.sha256(payload).hexdigest())

    def refresh_fixture_artifact(self, receipt, name):
        path = Path(receipt["receipt_path"]).parent / name
        next(a for a in receipt["artifacts"] if a["path"] == name)["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()

    def test_existing_noncollision_v1_receipt_still_validates_without_new_fields(self):
        receipt = self.gate()
        receipt.pop("source_plan")
        receipt.pop("zero_owned_audits")
        self.assertTrue(self.validate(self.reseal_fixture_receipt(receipt))["ok"])

    def test_byte_identical_milestone_audits_both_compile_and_validate(self):
        candidate, task, review = self.duplicate_audit_task()
        receipt = self.gate(candidate, task)
        self.assertEqual(len(receipt["kernel"]["runs"]), 3)
        self.assertEqual(receipt["axioms"]["modules"], ["Proof", "AllOwned"])
        self.assertEqual(len(receipt["zero_owned_audits"]), 2)
        self.assertEqual(len({r["object"] for r in receipt["source_plan"]}), 3)
        self.assertEqual(len({r["log"] for r in receipt["source_plan"]}), 3)
        self.assertFalse(any("duplicate-objects" in p for _, p in receipt["actual_loader"]))
        self.assertEqual(receipt["axioms"]["count"], 3)
        self.assertTrue(self.validate(receipt, review, candidate, scopes=task["allowed_paths"])["ok"])

    def test_audit_duplicates_reject_nonidentical_or_wrong_task_or_nonmilestone(self):
        cases = [dict(second=b"import Proof\n-- different bytes audit_reader_zero\n"),
                 dict(first_path="proofs/AllOwned.lean"),
                 dict(second_path="coord/milestones/ANOTHER/second/AllOwned.lean")]
        for kwargs in cases:
            with self.subTest(kwargs=kwargs):
                candidate, task, _ = self.duplicate_audit_task(**kwargs)
                result = v.run_lean_gate(self.repo, candidate, task, self.config)
                self.assertEqual(result["status"], "FAIL", result)
                self.assertIn("Duplicate module", " ".join(result["errors"]))

    def test_identical_audits_with_private_or_generated_owners_are_rejected(self):
        candidate, task, _ = self.duplicate_audit_task(b"private theorem exported_by_accident : True := True.intro\n")
        result = v.run_lean_gate(self.repo, candidate, task, self.config)
        self.assertEqual(result["status"], "FAIL", result)
        self.assertIn("owns declarations", " ".join(result["errors"]))

    def test_second_identical_audit_compile_failure_is_not_skipped(self):
        candidate, task, _ = self.duplicate_audit_task(b"import Proof\n-- audit_reader_zero fail_duplicate_compile\n")
        result = v.run_lean_gate(self.repo, candidate, task, self.config)
        self.assertEqual(result["status"], "FAIL", result)
        self.assertEqual(len(result["kernel"]["runs"]), 3)
        self.assertEqual(result["kernel"]["runs"][-1]["exit_code"], 1)
        self.assertTrue((Path(result["receipt_path"]).parent / "objects/AllOwned.olean").is_file())

    def test_duplicate_copy_object_log_command_and_zero_audit_are_receipt_bound(self):
        for kind in ["object", "log", "command", "missing_run", "missing_zero", "forged_zero", "zero_fallback", "false_zero_exit", "missing_object"]:
            with self.subTest(kind=kind):
                candidate, task, review = self.duplicate_audit_task()
                receipt = self.gate(candidate, task)
                run = Path(receipt["receipt_path"]).parent
                row = receipt["source_plan"][-1]
                if kind == "object":
                    (run / row["object"]).write_bytes(b"replacement")
                elif kind == "log":
                    receipt["kernel"]["runs"][-1]["log"] = receipt["kernel"]["runs"][-2]["log"]
                elif kind == "command":
                    receipt["kernel"]["runs"][-1]["command"] = receipt["kernel"]["runs"][-2]["command"]
                elif kind == "missing_run":
                    receipt["kernel"]["runs"].pop()
                elif kind == "missing_zero":
                    receipt["zero_owned_audits"].pop()
                elif kind == "false_zero_exit":
                    receipt["zero_owned_audits"][-1]["exit_code"] = False
                elif kind == "zero_fallback":
                    name = row["zero_audit"] + ".txt"
                    path = run / name
                    path.write_text(path.read_text().replace(str(run / row["object"]),
                                    str(run / receipt["source_plan"][-2]["object"])))
                    self.refresh_fixture_artifact(receipt, name)
                elif kind == "missing_object":
                    receipt["artifacts"] = [a for a in receipt["artifacts"] if a["path"] != row["object"]]
                else:
                    name = row["zero_audit"] + ".txt"
                    with (run / name).open("a") as stream:
                        stream.write("DECL\tAllOwned\t_private.AllOwned.0.hidden\ttrue\ttrue\t[propext]\n")
                    self.refresh_fixture_artifact(receipt, name)
                forged = self.reseal_fixture_receipt(receipt)
                self.assertFalse(self.validate(forged, review, candidate, scopes=task["allowed_paths"])["ok"])

    def test_duplicate_prefix_cannot_replace_primary_in_mathematical_loader(self):
        candidate, task, review = self.duplicate_audit_task()
        receipt = self.gate(candidate, task)
        run = Path(receipt["receipt_path"]).parent
        primary, duplicate = receipt["source_plan"][-2:]
        old, new = str(run / primary["object"]), str(run / duplicate["object"])
        log = run / "axioms.txt"
        log.write_text(log.read_text().replace(old, new))
        receipt["actual_loader"] = [[m, new if p == old else p] for m, p in receipt["actual_loader"]]
        self.refresh_fixture_artifact(receipt, "axioms.txt")
        self.assertFalse(self.validate(self.reseal_fixture_receipt(receipt), review, candidate,
                                       scopes=task["allowed_paths"])["ok"])

    def test_primary_milestone_audit_object_is_not_allowed_to_own_constants(self):
        # A zero sibling does not excuse declarations from the primary copy.
        original = v._parse_audit
        calls = []
        def primary_nonzero(log, modules, allow_empty=False):
            rows, loaded = original(log, modules, allow_empty=allow_empty)
            if allow_empty:
                calls.append(True)
                if len(calls) == 1:
                    rows.append({"module": "AllOwned", "name": "hidden", "internal": True, "private": True, "axioms": []})
            return rows, loaded
        candidate, task, _ = self.duplicate_audit_task()
        try:
            v._parse_audit = primary_nonzero
            result = v.run_lean_gate(self.repo, candidate, task, self.config)
        finally:
            v._parse_audit = original
        self.assertEqual(result["status"], "FAIL", result)
        self.assertIn("owns declarations", " ".join(result["errors"]))

    def test_real_pinned_lean_duplicate_audit_readers_have_zero_owners(self):
        local_path = ROOT / "coord/LOCAL_ENVIRONMENT.json"
        if not local_path.is_file():
            self.skipTest("Pinned environment not present")
        local = json.loads(local_path.read_text())
        if not Path(local.get("lean", "")).is_file():
            self.skipTest("Pinned Lean unavailable")
        base = self.commit({"coord/LOCAL_ENVIRONMENT.json": json.dumps(local).encode()}, self.base)
        (self.repo / "coord/LOCAL_ENVIRONMENT.json").write_text(json.dumps(local))
        reader = (b"import Proof\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n"
                  b" let env := (\xe2\x86\x90 getEnv).setExporting false\n"
                  b" unless env.header.moduleNames.contains `Proof do throwError \"Missing actual proof\"\n")
        first = "coord/milestones/CX-TEST/first/AllOwned.lean"
        second = "coord/milestones/CX-TEST/second/AllOwned.lean"
        candidate = self.commit({"proofs/Proof.lean": b"theorem native_duplicate_smoke : True := True.intro\n",
                                 first: reader, second: reader}, base)
        task = self.task(candidate, base, ["proofs/Proof.lean", first, second])
        task["allowed_paths"] = ["proofs/", "coord/milestones/"]
        result = self.gate(candidate, task)
        self.assertEqual(result["axioms"]["count"], 1)
        self.assertEqual(len(result["zero_owned_audits"]), 2)
        print("REAL_DUPLICATE_AUDIT_FIXTURE " + json.dumps({
            "tool_version": result["tool_version"], "source_sha256": result["source_sha256"],
            "compile_exit_codes": [r["exit_code"] for r in result["kernel"]["runs"]],
            "native_math_owned": result["axioms"]["count"],
            "zero_owned_exit_codes": [z["exit_code"] for z in result["zero_owned_audits"]],
            "zero_owned_modules": [z["module"] for z in result["zero_owned_audits"]],
            "temporary_fixture_only": True}, sort_keys=True))
        self.assertEqual([r["exit_code"] for r in result["kernel"]["runs"]], [0, 0, 0])
        review = dict(self.review, candidate_sha=candidate)
        self.assertTrue(self.validate(result, review, candidate, base, task["allowed_paths"])["ok"])

    def test_python39_syntax(self):
        ast.parse((ROOT / "tools/proof_orchestrator/validation.py").read_text(), feature_version=(3, 9))
        ast.parse(Path(__file__).read_text(), feature_version=(3, 9))

    def test_real_pinned_lean_gate_smoke_when_available(self):
        local_path = ROOT / "coord/LOCAL_ENVIRONMENT.json"
        if not local_path.is_file():
            self.skipTest("Pinned environment not present")
        local = json.loads(local_path.read_text())
        if not Path(local.get("lean", "")).is_file():
            self.skipTest("Pinned Lean executable not available")
        base = self.commit({"coord/LOCAL_ENVIRONMENT.json": json.dumps(local).encode()}, self.base)
        (self.repo / "coord/LOCAL_ENVIRONMENT.json").write_text(json.dumps(local))
        candidate = self.commit({"proofs/Proof.lean": b"theorem native_validation_smoke : True := True.intro\n"}, base)
        result = v.run_lean_gate(self.repo, candidate, self.task(candidate, base=base), self.config)
        self.assertEqual(result["status"], "PASS", result)
        self.assertNotIn("fixture", result["tool_version"])
        self.assertEqual(result["axioms"]["count"], 1)
        review = dict(self.review, candidate_sha=candidate)
        verified = self.validate(result, review=review, sha=candidate, base=base)
        self.assertTrue(verified["ok"], verified)


if __name__ == "__main__":
    unittest.main()
