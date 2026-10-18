"""Reviewer-added negatives; all fixture Git state is disposable and local.

The production checkout is only read. The real-tool test is mandatory here:
it fails, rather than skips, if the pinned compiler is unavailable.
"""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import unittest


W = Path(__file__).resolve().parent
ROOT = W.parents[2]
SPEC = importlib.util.spec_from_file_location('alias_author_fixtures', ROOT / 'tests/test_validation.py')
fixture = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fixture)
v = fixture.v


class IndependentAliasNegatives(unittest.TestCase):
    def setUp(self):
        self.h = fixture.RepositoryTest(methodName='runTest')
        self.h.setUp()
        self.addCleanup(self.h.doCleanups)

    def archive(self, label, receipt, extra):
        destination = W / 'evidence' / label
        destination.mkdir(parents=True, exist_ok=False)
        run = Path(receipt['receipt_path']).parent
        for row in receipt['artifacts']:
            source = run / row['path']
            self.assertEqual(hashlib.sha256(source.read_bytes()).hexdigest(), row['sha256'])
            target = destination / 'gate-artifacts' / row['path']
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        shutil.copyfile(run / 'receipt.json', destination / 'original-receipt.json')
        (destination / 'observations.json').write_text(json.dumps(dict(
            extra, original_runtime=str(run), retained_copy_is_archival_not_reusable_receipt=True,
            production_checkout_git_operations=False), indent=2) + '\n')

    def test_real_private_theorem_cannot_be_an_audit_alias(self):
        h = self.h
        local = json.loads((ROOT / 'coord/LOCAL_ENVIRONMENT.json').read_text())
        self.assertTrue(Path(local['lean']).is_file(), 'Pinned official Lean is required, not optional')
        base = h.commit({'coord/LOCAL_ENVIRONMENT.json': json.dumps(local).encode()}, h.base)
        (h.repo / 'coord/LOCAL_ENVIRONMENT.json').write_text(json.dumps(local))
        first = 'coord/milestones/CX-TEST/first/AllOwned.lean'
        second = 'coord/milestones/CX-TEST/second/AllOwned.lean'
        body = b'import Proof\nprivate theorem hiddenAuditOwner : True := True.intro\n'
        candidate = h.commit({'proofs/Proof.lean': b'theorem native_alias_negative : True := True.intro\n',
                              first: body, second: body}, base)
        task = h.task(candidate, base, ['proofs/Proof.lean', first, second])
        task['allowed_paths'] = ['proofs/', 'coord/milestones/CX-TEST/']
        receipt = v.run_lean_gate(h.repo, candidate, task, h.config)
        self.assertEqual(receipt['status'], 'FAIL', receipt)
        self.assertIn('owns declarations', ' '.join(receipt['errors']))
        self.assertNotIn('fixture', receipt['tool_version'])
        self.assertEqual([r['exit_code'] for r in receipt['kernel']['runs']], [0, 0])
        row = receipt['source_plan'][1]
        native = (Path(receipt['receipt_path']).parent / (row['zero_audit'] + '.txt')).read_text()
        self.assertIn('DECL\tAllOwned\t_private.AllOwned.', native)
        self.assertIn('\ttrue\ttrue\t', native)
        self.archive('real-private-owner-rejected', receipt, {
            'expected_outcome': 'FAIL after successful real primary-copy compilation and native private-owner discovery',
            'candidate_sha': candidate, 'tool_version': receipt['tool_version'],
            'compile_exit_codes': [r['exit_code'] for r in receipt['kernel']['runs']],
            'private_owned_native_record_present': True})

    def test_third_copy_omission_and_different_sha_do_not_validate(self):
        h = self.h
        body = b'import Proof\n-- audit_reader_zero\n'
        names = ['coord/milestones/CX-TEST/%s/AllOwned.lean' % s for s in ['first', 'second', 'third']]
        candidate = h.commit({name: body for name in names}, h.candidate)
        task = h.task(candidate, sources=['proofs/Proof.lean', *names])
        task['allowed_paths'] = ['proofs/', 'coord/milestones/CX-TEST/']
        review = dict(h.review, candidate_sha=candidate)
        receipt = h.gate(candidate, task)
        self.assertEqual(len(receipt['kernel']['runs']), 4)
        self.assertEqual(len(receipt['zero_owned_audits']), 3)
        self.assertEqual(len({r['object'] for r in receipt['source_plan']}), 4)
        self.assertTrue(h.validate(receipt, review, candidate, scopes=task['allowed_paths'])['ok'])
        other = h.commit({'coord/milestones/CX-TEST/new-note.txt': b'different candidate\n'}, candidate)
        wrong_sha = h.validate(receipt, dict(review, candidate_sha=other), other,
                               scopes=task['allowed_paths'])
        self.assertFalse(wrong_sha['ok'])
        self.assertIn('different SHA', ' '.join(wrong_sha['errors']))

        # This forgery is structurally consistent for the remaining sources and
        # intentionally leaves every real artifact available. The exact candidate
        # changed-Lean inventory must still catch the omitted byte-identical copy.
        omitted = copy.deepcopy(receipt)
        omitted['sources'].pop()
        omitted['source_plan'].pop()
        omitted['source_sha256'].pop(names[-1])
        omitted['kernel']['runs'].pop()
        omitted['zero_owned_audits'].pop()
        forged = h.reseal_fixture_receipt(omitted)
        outcome = h.validate(forged, review, candidate, scopes=task['allowed_paths'])
        self.assertFalse(outcome['ok'])
        self.assertIn('Changed Lean source omitted', ' '.join(outcome['errors']))
        # Restore the genuine record before archival; the forgery is preserved
        # separately as test data, not passed off as a real compiler receipt.
        h.reseal_fixture_receipt(receipt)
        self.archive('three-copy-inventory-rejected', receipt, {
            'expected_outcome': 'all three aliases genuinely compiled/audited; both negative validations FAIL',
            'uses_fake_compiler_for_structural_receipt_test': True,
            'wrong_sha_result': wrong_sha, 'omitted_third_source_result': outcome,
            'forged_receipt_test_payload': forged})


if __name__ == '__main__':
    unittest.main(verbosity=2)
