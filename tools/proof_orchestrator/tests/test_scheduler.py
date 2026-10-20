"""Isolated fake-runner lifecycle tests; no real model or existing Lean file is touched."""
import json,sys,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from proof_orchestrator.core import Engine,atomic

def task(id='T',owner='codex',state='READY'):
    return {'id':id,'owner':owner,'state':state,'spec_approved':True,'dependencies':[],
            'theorem_statement':'True','mathematical_source':'Synthetic scheduler fixture only',
            'allowed_paths':['research/fixture/'],'sources':['research/fixture/Test.lean'],
            'attempts':{},'history':[]}

class SchedulerTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.root=Path(self.tmp.name)
        self.e=Engine.__new__(Engine);e=self.e
        e.root=self.root;e.runtime=self.root/'runtime';e.runtime.mkdir();e.common=self.root
        e.statepath=self.root/'coord/orchestrator/state.json';e.changed=False
        e.cfg={'max_attempts':2,'retry_backoff_seconds':1,'max_concurrency':2,'intake_enabled':False,
               'daily_calls_per_worker':12,'agents':{}}
        e.state={'tasks':{},'jobs':{},'events':[],'milestones':[],'human_reports':[],
                 'workers':{'codex':{'status':'AVAILABLE'},'claude':{'status':'PAUSED'}},
                 'daily_calls':{},'enabled':True}
    def tearDown(self): self.tmp.cleanup()
    def test_duplicate_and_cycle_rejected(self):
        self.e.add_task(task())
        with self.assertRaises(ValueError): self.e.add_task(task())
        x=task('C',state='BLOCKED');x['dependencies']=['C']
        with self.assertRaises(ValueError): self.e.add_task(x)
    def test_recovery_allowlist_and_external_desktop_reservation(self):
        self.e.cfg['recovery_task_ids']=['ISOLATED']
        self.assertFalse(self.e.task_dispatch_allowed(task('OLD')))
        self.assertTrue(self.e.task_dispatch_allowed(task('ISOLATED')))
        self.e.state['external_reservations']={'desktop':{
            'status':'AWAITING_HANDOFF','task_ids':['ISOLATED'],'allowed_paths':[]}}
        self.assertFalse(self.e.task_dispatch_allowed(task('ISOLATED')))
        self.e.state['external_reservations']['desktop']['task_ids']=[]
        self.e.state['external_reservations']['desktop']['allowed_paths']=['research/fixture/']
        self.assertFalse(self.e.task_dispatch_allowed(task('ISOLATED')))
        self.e.state['external_reservations']['desktop']['allowed_paths']=['research/fixture/**']
        child=task('ISOLATED');child['allowed_paths']=['research/fixture/sub/Proof.lean']
        self.assertFalse(self.e.task_dispatch_allowed(child))
        self.e.state['external_reservations']['desktop']['status']='HANDED_OFF'
        self.assertTrue(self.e.task_dispatch_allowed(task('ISOLATED')))
    def test_idle_tick_never_calls_model(self):
        with patch.object(self.e,'preflight'),patch.object(self.e,'save'),patch.object(self.e,'launch') as launch:
            self.e.tick();launch.assert_not_called()
    def test_opposite_review_worker_only(self):
        self.e.state['tasks']['T']=task(owner='claude',state='SUBMITTED')
        with patch.object(self.e,'preflight'),patch.object(self.e,'save'),patch.object(self.e,'launch') as launch:
            self.e.tick();self.assertEqual(launch.call_args.args[1:],('review','codex'))
    def test_milestone_policy_does_not_launch_routine_review(self):
        self.e.state['validation_cadence']={'mode':'milestone_based'}
        self.e.state['tasks']['T']=task(owner='claude',state='SUBMITTED')
        with patch.object(self.e,'preflight'),patch.object(self.e,'save'),patch.object(self.e,'launch') as launch:
            self.e.tick();launch.assert_not_called()
    def test_milestone_request_still_launches_opposite_review(self):
        self.e.state['validation_cadence']={'mode':'milestone_based'}
        t=task(owner='claude',state='SUBMITTED');t['milestone_review_requested']=True
        self.e.state['tasks']['T']=t
        with patch.object(self.e,'preflight'),patch.object(self.e,'save'),patch.object(self.e,'launch') as launch:
            self.e.tick();self.assertEqual(launch.call_args.args[1:],('review','codex'))
    def test_submitted_review_does_not_block_next_author_task(self):
        self.e.state['validation_cadence']={'mode':'milestone_based'}
        self.e.state['tasks']['OLD']=task('OLD',owner='codex',state='SUBMITTED')
        self.e.state['tasks']['NEXT']=task('NEXT')
        with patch.object(self.e,'preflight'),patch.object(self.e,'save'),patch.object(self.e,'launch') as launch:
            self.e.tick();self.assertEqual(launch.call_count,1)
            self.assertEqual(launch.call_args.args[0]['id'],'NEXT')
            self.assertEqual(launch.call_args.args[1:],('proof','codex'))
    def test_pause_blocks_new_jobs(self):
        self.e.state['tasks']['T']=task();self.e.state['enabled']=False
        with patch.object(self.e,'preflight'),patch.object(self.e,'save'),patch.object(self.e,'launch') as launch:
            self.e.tick();launch.assert_not_called()
    def test_retry_is_bounded_with_single_diagnostic(self):
        t=task(state='IN_PROGRESS');self.e.state['tasks']['T']=t
        self.e.failure(t,'proof','compile error');self.assertEqual(t['state'],'RETRYABLE_ERROR')
        t['state']='IN_PROGRESS';self.e.failure(t,'proof','second failure')
        self.assertEqual(t['state'],'BLOCKED');self.assertEqual(self.e.state['tasks']['DIAG-T']['state'],'READY')
        self.e.diagnostic(t,'same failure');self.assertEqual(len(self.e.state['tasks']),2)
    def test_diagnostic_does_not_spawn_infinite_chain(self):
        t=task('DIAG-T',state='IN_PROGRESS');t['diagnostic_only']=True;t['attempts']={'diagnostic':1}
        self.e.state['tasks'][t['id']]=t;self.e.failure(t,'diagnostic','failed')
        self.assertEqual(list(self.e.state['tasks']),['DIAG-T'])
    def test_quota_pauses_only_affected_worker(self):
        t=task(state='IN_PROGRESS');self.e.state['tasks']['T']=t
        out=self.root/'out';out.mkdir();atomic(out/'result.json',{'exit_code':1,'classification':'quota'})
        self.e.state['jobs']['J']={'out':str(out),'task':'T','kind':'proof','agent':'codex'}
        self.e.complete_jobs();self.assertEqual(self.e.state['workers']['codex']['status'],'PAUSED')
        self.assertEqual(self.e.state['workers']['claude']['status'],'PAUSED')
    def test_restart_uses_receipt_once(self):
        t=task(state='SUBMITTED');t['candidate_sha']='a'*40;self.e.state['tasks']['T']=t
        out=self.root/'out';out.mkdir()
        atomic(out/'result.json',{'exit_code':0,'classification':'success','answer':{
            'verdict':'PASS','candidate_sha':'a'*40,'reviewer':'claude','semantic_checked':True}})
        self.e.state['jobs']['J']={'out':str(out),'task':'T','kind':'review','agent':'claude','candidate_sha':'a'*40}
        atomic(self.e.statepath,self.e.state);self.e.state=json.loads(self.e.statepath.read_text())
        self.e.complete_jobs();self.e.complete_jobs()
        self.assertEqual(self.e.state['tasks']['T']['state'],'PEER_REVIEWED')
        self.assertEqual(len(self.e.state['tasks']['T']['history']),1)
    def test_stale_review_rejected(self):
        t=task(state='SUBMITTED');self.e.state['tasks']['T']=t
        out=self.root/'out';out.mkdir();atomic(out/'result.json',{'exit_code':0,'classification':'success','answer':{
            'verdict':'PASS','candidate_sha':'b'*40,'reviewer':'claude','semantic_checked':True}})
        self.e.state['jobs']['J']={'out':str(out),'task':'T','kind':'review','agent':'claude','candidate_sha':'a'*40}
        self.e.complete_jobs();self.assertEqual(t['state'],'RETRYABLE_ERROR')
    def test_model_budget(self):
        from proof_orchestrator.core import now
        self.e.state['daily_calls'][now()[:10]]={'codex':12}
        self.assertFalse(self.e.quota_ok('codex'));self.assertTrue(self.e.quota_ok('claude'))
    def test_explicit_unlimited_local_worker_call_count(self):
        from proof_orchestrator.core import now
        self.e.cfg['agents']={'deepseek':{'daily_calls':None}}
        self.e.state['daily_calls'][now()[:10]]={'deepseek':10**9}
        self.assertTrue(self.e.quota_ok('deepseek'))

if __name__=='__main__': unittest.main()
