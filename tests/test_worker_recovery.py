"""Zero-model recovery tests: active lease identity and real-run proxy flow."""
import json
from pathlib import Path
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from tools.proof_orchestrator import core, workers


class RecoveryTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        root=Path(self.tmp.name);out=root/'jobs'/'J';out.mkdir(parents=True)
        self.out=out
        self.e=SimpleNamespace(runtime=root,statepath=root/'state.json',cfg={
            'worker_timeout_seconds':10,'agents':{'claude':{'worktree':str(root),
            'model':'fable','require_explicit_proxy':True,'env':{
                'HTTP_PROXY':'http://127.0.0.1:7897','HTTPS_PROXY':'http://127.0.0.1:7897'}}}})
        self.job={'id':'J','task':'ISOLATED','agent':'claude','kind':'proof',
                  'cwd':str(root),'out':str(out),'deadline':time.time()+10}
        self.write()
    def write(self):
        (self.out/'job.json').write_text(json.dumps(self.job))
        self.e.statepath.write_text(json.dumps({'jobs':{'J':self.job}}))
    def test_reject_desktop_replay_and_completed_job(self):
        with patch.object(workers,'capability_probe') as cap:
            self.job['transport']='desktop-pull';self.write()
            with self.assertRaises(ValueError):core.run_job(self.e,'J')
            self.job['transport']='cli';self.write()
            (self.out/'result.json').write_text('{}')
            with self.assertRaises(ValueError):core.run_job(self.e,'J')
            cap.assert_not_called()
    def test_actual_runner_receives_explicit_sanitized_environment(self):
        log=self.out/'stdout.log';log.write_text('{"outcome":"BLOCKED","reason":"fixture"}')
        with patch.object(workers,'capability_probe',return_value={'available':True}), \
             patch.object(workers,'build_command',return_value=['fake']), \
             patch.object(workers,'run_bounded',return_value={'exit_code':0,
                 'classification':'success','stdout_path':str(log)}) as run:
            core.run_job(self.e,'J')
            env=run.call_args.kwargs['env']
            self.assertEqual(env['HTTPS_PROXY'],'http://127.0.0.1:7897')
            self.assertEqual(env['https_proxy'],env['HTTPS_PROXY'])
            self.assertNotIn('ANTHROPIC_API_KEY',env)
            self.assertNotIn('ANTHROPIC_AUTH_TOKEN',env)
            self.assertNotIn('ANTHROPIC_BASE_URL',env)
            self.assertEqual(env['GIT_AUTHOR_EMAIL'],'claude@local.invalid')
    def test_unregistered_or_expired_job_never_probes(self):
        self.job['deadline']=time.time()-1;self.write()
        with patch.object(workers,'capability_probe') as cap:
            with self.assertRaises(ValueError):core.run_job(self.e,'J')
            cap.assert_not_called()
    def test_local_help_failure_is_not_claimed_as_authentication_loss(self):
        with patch.object(workers,'capability_probe',return_value={
                'available':False,'reason':'cli_help_failed'}), \
             patch.object(workers,'run_bounded') as run:
            core.run_job(self.e,'J')
            self.assertEqual(json.loads((self.out/'result.json').read_text())['classification'],
                             'local_probe_error')
            run.assert_not_called()
    def test_disk_deadline_cannot_extend_persistent_lease(self):
        self.job['deadline']=time.time()-1;self.write()
        changed={**self.job,'deadline':time.time()+1000}
        (self.out/'job.json').write_text(json.dumps(changed))
        with patch.object(workers,'capability_probe') as cap:
            with self.assertRaises(ValueError):core.run_job(self.e,'J')
            cap.assert_not_called()
    def test_runner_pid_publication_does_not_invalidate_live_lease(self):
        log=self.out/'stdout.log';log.write_text('{"outcome":"BLOCKED","reason":"fixture"}')
        def publish_pid(*_):
            state=json.loads(self.e.statepath.read_text())
            state['jobs']['J']['pid']=12345
            self.e.statepath.write_text(json.dumps(state))
        with patch.object(core.fcntl,'flock',side_effect=publish_pid), \
             patch.object(workers,'capability_probe',return_value={'available':True}), \
             patch.object(workers,'build_command',return_value=['fake']), \
             patch.object(workers,'run_bounded',return_value={'exit_code':0,
                 'classification':'success','stdout_path':str(log)}) as run:
            core.run_job(self.e,'J')
            run.assert_called_once()


if __name__=='__main__':unittest.main()
