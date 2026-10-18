"""Offline tests only: no AXLE, model, SDK authentication or network calls."""
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location('axle_assist_under_test', Path(__file__).parents[1] / 'axle_assist.py')
axle = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(axle)
VALID = 'import Mathlib.Tactic\ntheorem sample (n : Nat) : n + 1 > n := by omega\n'
STATEMENT = 'import Mathlib.Tactic\ntheorem sample (n : Nat) : n + 1 > n := by sorry\n'
OK = {'okay': True, 'failed_declarations': [], 'lean_messages': {'errors': []}, 'tool_messages': {'errors': []}}


class AxleAssistTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.source = self.root / 'Proof.lean'; self.source.write_text(VALID)
        self.statement = self.root / 'Statement.lean'; self.statement.write_text(STATEMENT)

    def call(self, op='check', response=None, name='out', **kw):
        body = json.dumps(OK if response is None else response).encode()
        with patch.object(axle, '_request_once', return_value=(200, body, 0)) as mocked:
            value = axle.assist(op, self.source, self.root / name, send_to_axle=True, **kw)
        return value, mocked

    def test_check_exact_request_raw_hash_and_no_acceptance(self):
        value, mocked = self.call(response={**OK, 'unknown_preserved': [1, 2]})
        self.assertTrue(value['helper_ok']); self.assertFalse(value['proof_accepted'])
        method, req = mocked.call_args.args
        self.assertEqual(method, 'check'); self.assertEqual(req['content'], VALID)
        self.assertEqual(req['environment'], 'lean-4.35.0'); self.assertIs(req['ignore_imports'], False)
        self.assertEqual(req['timeout_seconds'], 30); self.assertIs(req['theorems_only'], False)
        self.assertEqual(json.loads((self.root/'out/raw-response.json').read_text())['unknown_preserved'], [1, 2])
        self.assertEqual(value['source']['sha256'], hashlib.sha256(VALID.encode()).hexdigest())
        self.assertEqual(value['source']['imports'], ['Mathlib.Tactic'])
        self.assertEqual(self.source.read_text(), VALID); mocked.assert_called_once()

    def test_check_requires_exact_true_and_explicit_empty_failure_list(self):
        for i, response in enumerate([{'okay': True}, {'okay': 1, 'failed_declarations': []},
                {**OK, 'failed_declarations': ['bad']}, {**OK, 'failed_declarations': None},
                {**OK, 'lean_messages': {'errors': ['false theorem']}}, {'okay': False, 'failed_declarations': []}]):
            with self.subTest(response=response):
                value, _ = self.call(response=response, name='out'+str(i))
                self.assertFalse(value['helper_ok']); self.assertFalse(value['proof_accepted'])

    def test_check_refuses_sorry_and_axiom_false_green(self):
        for i, text in enumerate(['import Mathlib\ntheorem bad : False := by sorry\n',
                'import Lean\naxiom bad : False\n', 'import Lean\ndef bad : False := Lean.sorryAx _ true\n']):
            self.source.write_text(text)
            value, _ = self.call(name='bad'+str(i))
            self.assertFalse(value['helper_ok']); self.assertEqual(value['status'], 'AUXILIARY_CHECK_REJECTED')

    def test_verify_independent_statement_strict_flags(self):
        value, mocked = self.call('verify', statement_path=self.statement)
        self.assertTrue(value['helper_ok'])
        method, req = mocked.call_args.args
        self.assertEqual(method, 'verify_proof'); self.assertEqual(req['formal_statement'], STATEMENT)
        self.assertEqual(req['permitted_sorries'], [])
        self.assertIs(req['allow_statement_axioms'], False); self.assertIs(req['allow_bv_decide'], False)
        self.assertFalse(value['proof_accepted'])

    def test_verify_negative_or_mismatched_result_not_accepted(self):
        value, _ = self.call('verify', response={'okay': False, 'failed_declarations': ['signature mismatch']}, statement_path=self.statement)
        self.assertFalse(value['helper_ok']); self.assertFalse(value['proof_accepted'])

    def test_verify_requires_distinct_explicit_statement(self):
        for kwargs in [{}, {'statement_path': self.source}]:
            with self.subTest(kwargs=kwargs), patch.object(axle, '_request_once') as mocked:
                with self.assertRaises(axle.InputError):
                    axle.assist('verify', self.source, self.root/'out', send_to_axle=True, **kwargs)
                mocked.assert_not_called()
        self.statement.write_text(VALID)
        with self.assertRaises(axle.InputError):
            axle.assist('verify', self.source, self.root/'out', statement_path=self.statement, send_to_axle=True)

    def test_states_accepts_sorry_and_unclosed_goals_as_diagnostics(self):
        self.source.write_text(STATEMENT)
        response = {'proof_states': [{'line': 2, 'proof_state': 'n : Nat\n⊢ n < n + 1'}], 'lean_messages': {'errors': ['unsolved goal']}}
        value, _ = self.call('states', response=response)
        self.assertEqual(value['status'], 'DIAGNOSTICS_ONLY_NOT_ACCEPTANCE')
        self.assertEqual(value['states_by_line'], response['proof_states'])
        self.assertFalse(value['helper_ok']); self.assertFalse(value['proof_accepted'])

    def test_repair_explicit_modes_preserves_input_and_only_writes_candidate(self):
        self.source.write_text(STATEMENT)
        value, mocked = self.call('repair', response={'okay': True, 'content': VALID},
            repairs=['apply_terminal_tactics', 'remove_extraneous_tactics'], terminal_tactics=['omega'])
        self.assertEqual(value['status'], 'REPAIR_CANDIDATE_NOT_VERIFIED')
        self.assertEqual((self.root/'out/repair-candidate.lean').read_text(), VALID)
        self.assertEqual(self.source.read_text(), STATEMENT); self.assertFalse(value['proof_accepted'])
        req = mocked.call_args.args[1]
        self.assertEqual(req['terminal_tactics'], ['omega'])
        self.assertEqual(req['repairs'], ['apply_terminal_tactics', 'remove_extraneous_tactics'])

    def test_repair_rejects_holes_axioms_import_changes_and_size(self):
        candidates = [STATEMENT, 'import Mathlib.Tactic\naxiom bad : False\n',
                      VALID.replace('Mathlib.Tactic', 'Mathlib'), 'x'*(axle.MAX_SOURCE_BYTES+1)]
        for i, candidate in enumerate(candidates):
            with self.subTest(i=i):
                value, _ = self.call('repair', name='out'+str(i), response={'okay': True, 'content': candidate}, repairs=['remove_extraneous_tactics'])
                self.assertFalse(value['helper_ok']); self.assertFalse((self.root/('out'+str(i))/'repair-candidate.lean').exists())

    def test_unsupported_options_refused_without_cloud_call(self):
        cases = [('repair', {'repairs': ['theorem2sorry']}), ('repair', {}),
                 ('repair', {'repairs': ['apply_terminal_tactics']}),
                 ('repair', {'repairs': ['apply_terminal_tactics'], 'terminal_tactics': ['sorry']}),
                 ('check', {'repairs': ['remove_extraneous_tactics']}), ('states', {'statement_path': self.statement})]
        for op, kw in cases:
            with self.subTest(op=op, kw=kw), patch.object(axle, '_request_once') as mocked:
                with self.assertRaises(axle.InputError): axle.assist(op, self.source, self.root/'out', send_to_axle=True, **kw)
                mocked.assert_not_called()

    def test_explicit_cloud_flag_required_before_read_or_call(self):
        with patch.object(axle, '_request_once') as mocked:
            with self.assertRaises(axle.InputError): axle.assist('check', self.root/'Missing.lean', self.root/'out')
            mocked.assert_not_called()
        self.assertFalse((self.root/'out').exists())

    def test_custom_imports_rejected_including_multiline_and_modifiers(self):
        for text in ['import MyProject\n', 'import Mathlib.Tactic Secret\n', 'import\n Mathlib\n Secret.Module\n',
                     'module\npublic import DifferentialGeometry.Topology\n', 'import MathlibExtra\n', 'import Lean.«Secret»\n']:
            with self.subTest(text=text):
                self.source.write_text(text)
                with patch.object(axle, '_request_once') as mocked:
                    with self.assertRaises(axle.InputError): axle.assist('check', self.source, self.root/'out', send_to_axle=True)
                    mocked.assert_not_called()

    def test_exact_imports_ignore_nested_comments_and_strings(self):
        text = '/- outer /- import Secret -/ -/\nmodule\npublic import Mathlib.Tactic\nimport\n Lean\n Std\nopen Nat\ndef s := "import Secret"\n-- import Nope\n'
        self.assertEqual(axle.exact_imports(text), ['Mathlib.Tactic', 'Lean', 'Std'])
        self.assertFalse(axle._has_holes_or_axioms('def s := "sorry axiom" -- sorry\n'))

    def test_oversize_symlink_and_nonlean_input_refused(self):
        self.source.write_bytes(b'x'*(axle.MAX_SOURCE_BYTES+1))
        with self.assertRaises(axle.InputError): axle.assist('check', self.source, self.root/'out', send_to_axle=True)
        alias = self.root/'Alias.lean'; alias.symlink_to(self.source)
        with self.assertRaises(OSError): axle.assist('check', alias, self.root/'out', send_to_axle=True)
        with self.assertRaises(axle.InputError): axle.assist('check', self.root/'data.txt', self.root/'out', send_to_axle=True)

    def test_output_never_overwritten(self):
        out = self.root/'out'; out.mkdir(); keep = out/'keep'; keep.write_text('unchanged')
        with patch.object(axle, '_request_once') as mocked:
            with self.assertRaises(FileExistsError): axle.assist('check', self.source, out, send_to_axle=True)
            mocked.assert_not_called()
        self.assertEqual(keep.read_text(), 'unchanged')

    def test_http_error_and_timeout_never_retried(self):
        with patch.object(axle, '_request_once', return_value=(429, b'{"error":"rate limit"}', 0)) as mocked:
            v = axle.assist('check', self.source, self.root/'http', send_to_axle=True)
            self.assertFalse(v['helper_ok']); mocked.assert_called_once()
        with patch.object(axle, '_request_once', side_effect=subprocess.TimeoutExpired('bounded', 60)) as mocked:
            v = axle.assist('check', self.source, self.root/'timeout', send_to_axle=True)
            self.assertTrue(v['remote_completion_unknown']); self.assertFalse(v['helper_ok']); mocked.assert_called_once()
        self.assertEqual(json.loads((self.root/'timeout/result.json').read_text())['error_type'], 'TimeoutExpired')

    def test_transport_is_single_fixed_anonymous_request_with_stripped_environment(self):
        proc = subprocess.CompletedProcess([], 0, b'200\n{"okay":true,"failed_declarations":[]}', b'')
        with patch.dict(os.environ, {'AXLE_API_KEY': 'DO_NOT_READ', 'HTTPS_PROXY': 'secret-proxy'}), patch.object(axle.subprocess, 'run', return_value=proc) as mocked:
            status, raw, code = axle._request_once('check', {'environment':'lean-4.35.0', 'ignore_imports':False})
        self.assertEqual((status, code), (200, 0)); self.assertIsInstance(raw, bytes)
        kwargs = mocked.call_args.kwargs
        self.assertEqual(kwargs['timeout'], 60); self.assertEqual(set(kwargs['env']), {'PATH', 'LANG'})
        self.assertNotIn('DO_NOT_READ', str(mocked.call_args))
        self.assertIn("ProxyHandler({})", axle._HTTP_CHILD)
        self.assertIn('NoRedirect', axle._HTTP_CHILD)
        self.assertIn('https://axle.axiommath.ai/api/v1/', axle._HTTP_CHILD)
        self.assertEqual(axle.API_KEY, '')

    def test_one_active_call_and_lock_released(self):
        def handler(*unused):
            with self.assertRaises(axle.InputError):
                axle.assist('check', self.source, self.root/'nested', send_to_axle=True)
            return (200, json.dumps(OK).encode(), 0)
        with patch.object(axle, '_request_once', side_effect=handler) as mocked:
            v = axle.assist('check', self.source, self.root/'out', send_to_axle=True)
            self.assertTrue(v['helper_ok']); mocked.assert_called_once()
        self.assertFalse((self.root/'nested').exists())
        value, _ = self.call(name='after'); self.assertTrue(value['helper_ok'])

    def test_cli_states_prints_line_diagnostics_and_advertises_cloud(self):
        body = json.dumps({'proof_states':[{'line':2,'proof_state':'⊢ True'}]}).encode()
        with patch.object(axle, '_request_once', return_value=(200, body, 0)), contextlib.redirect_stdout(io.StringIO()) as out:
            code = axle.main(['states', str(self.source), '--out', str(self.root/'out'), '--send-to-axle'])
        self.assertEqual(code, 0); self.assertIn('"line": 2', out.getvalue()); self.assertIn('NOT_ACCEPTANCE', out.getvalue())


if __name__ == '__main__':
    unittest.main()
