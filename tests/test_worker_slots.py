"""No-model tests of multiple Codex execution slots in the one task registry."""
import json
import tempfile
import time
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch, Mock
from tools.proof_orchestrator import core, workers


class SlotTests(TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)
        self.cfg={'agents':{'codex':{'worktree':str(self.root/'primary'),
                      'branch':'auto/codex','model':'gpt-6.1-sol','daily_calls':48},
                      'claude':{'worktree':str(self.root/'claude'),'branch':'auto/claude'}},
                  'codex_slots':[{'id':'codex-2','worktree':str(self.root/'secondary'),
                      'branch':'auto/codex-2'}], 'max_concurrency':3,
                  'worker_timeout_seconds':10,'daily_calls_per_worker':12}
        self.e=core.Engine.__new__(core.Engine)
        self.e.cfg=self.cfg;self.e.root=self.root;self.e.runtime=self.root/'runtime'
        self.e.runtime.mkdir();self.e.config_path=self.root/'config.json'
        self.e.statepath=self.root/'state.json'
        self.e.state={'enabled':True,'jobs':{},'tasks':{},'daily_calls':{},'events':[]}
        self.e.changed=False
    def test_slot_is_role_preserving_and_cannot_override_credentials_or_model(self):
        selected=core.slot_config(self.cfg,'codex','codex-2')
        self.assertEqual(selected['agents']['codex']['worktree'],str(self.root/'secondary'))
        self.assertEqual(selected['agents']['codex']['model'],'gpt-6.1-sol')
        self.assertEqual(self.cfg['agents']['codex']['worktree'],str(self.root/'primary'))
        with self.assertRaises(ValueError):core.slot_config(self.cfg,'claude','codex-2')
        self.cfg['codex_slots'][0]['model']='unauthorized'
        with self.assertRaises(ValueError):core.worker_slots(self.cfg,'codex')
    def test_legacy_and_new_leases_occupy_distinct_slots(self):
        self.e.state['jobs']['OLD']={'agent':'codex','task':'OLD'}
        self.assertEqual(self.e.free_slot('codex'),'codex-2')
        self.e.state['jobs']['NEW']={'agent':'codex','worker_slot':'codex-2','task':'NEW'}
        self.assertIsNone(self.e.free_slot('codex'))
        self.assertEqual(self.e.free_slot('claude'),'claude')
    def test_role_quota_not_multiplied_by_slots(self):
        self.e.state['daily_calls'][core.now()[:10]]={'codex':48}
        self.assertFalse(self.e.quota_ok('codex'))
    def test_duplicate_task_and_overlapping_proof_scope_never_launch(self):
        old={'id':'OLD','allowed_paths':['research/common/']}
        self.e.state['tasks']['OLD']=old
        self.e.state['jobs']['J']={'agent':'codex','task':'OLD','kind':'proof'}
        with patch.object(self.e,'prepare_worktree') as prepare:
            self.assertFalse(self.e.launch(old,'review','codex'))
            other={'id':'OTHER','allowed_paths':['research/common/Proof.lean']}
            self.assertFalse(self.e.launch(other,'proof','codex'))
            prepare.assert_not_called()
    def test_parallel_dispatch_keeps_codex_role_and_persists_slot(self):
        self.e.state['jobs']['OLD']={'agent':'codex','task':'OLD','kind':'review'}
        self.e.state['tasks']['OLD']={'allowed_paths':['old/']}
        t={'id':'NEW','state':'READY','allowed_paths':['new/'],'history':[]}
        with patch.object(self.e,'prepare_worktree',return_value=self.root/'secondary') as prepare, \
             patch.object(self.e,'prompt',return_value='bounded task'), \
             patch.object(self.e,'save'),patch.object(core,'git',return_value='a'*40), \
             patch.object(core.subprocess,'Popen',return_value=Mock(pid=123)):
            self.assertTrue(self.e.launch(t,'proof','codex'))
            prepare.assert_called_once_with('codex',t,'proof',worker_slot='codex-2')
            j=next(j for j in self.e.state['jobs'].values() if j['task']=='NEW')
            self.assertEqual(j['worker_slot'],'codex-2');self.assertEqual(j['agent'],'codex')
            self.assertEqual(self.e.state['daily_calls'][core.now()[:10]],{'codex':1})
            self.assertEqual(json.loads((Path(j['out'])/'job.json').read_text())['worker_slot'],'codex-2')
    def test_live_runner_binds_slot_cwd_and_passes_selected_branch(self):
        out=self.e.runtime/'jobs/J';out.mkdir(parents=True)
        j={'id':'J','task':'T','agent':'codex','worker_slot':'codex-2','kind':'review',
           'cwd':str(self.root/'secondary'),'out':str(out),'deadline':time.time()+60}
        def write():
            (out/'job.json').write_text(json.dumps(j))
            self.e.statepath.write_text(json.dumps({'jobs':{'J':j}}))
        write();log=out/'stdout.log';log.write_text('{"verdict":"BLOCKED"}')
        with patch.object(workers,'capability_probe',return_value={'available':True}), \
             patch.object(workers,'build_command',return_value=['fake']) as build, \
             patch.object(workers,'run_bounded',return_value={'exit_code':0,'stdout_path':str(log)}):
            core.run_job(self.e,'J')
            self.assertEqual(build.call_args.args[1]['agents']['codex']['branch'],'auto/codex-2')
            self.assertTrue((self.e.runtime/'codex-2.lock').exists())
            self.assertFalse((self.e.runtime/'codex.lock').exists())
        (out/'result.json').unlink();j['cwd']=str(self.root/'primary');write()
        with patch.object(workers,'capability_probe') as cap:
            with self.assertRaises(ValueError):core.run_job(self.e,'J')
            cap.assert_not_called()
    def test_duplicate_slot_ids_rejected(self):
        self.cfg['codex_slots'].append(dict(self.cfg['codex_slots'][0]))
        with self.assertRaises(ValueError):core.worker_slots(self.cfg,'codex')
    def test_reconfigured_branch_cannot_replay_old_lease(self):
        out=self.e.runtime/'jobs/J';out.mkdir(parents=True)
        j={'id':'J','task':'T','agent':'codex','worker_slot':'codex-2','kind':'review',
           'worker_branch':'auto/old-branch','cwd':str(self.root/'secondary'),
           'out':str(out),'deadline':time.time()+60}
        (out/'job.json').write_text(json.dumps(j))
        self.e.statepath.write_text(json.dumps({'jobs':{'J':j}}))
        with patch.object(workers,'capability_probe') as cap:
            with self.assertRaises(ValueError):core.run_job(self.e,'J')
            cap.assert_not_called()
