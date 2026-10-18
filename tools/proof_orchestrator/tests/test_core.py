import json,sys,tempfile,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from proof_orchestrator.core import transition,ready,overlaps,parse_answer,safe_relative

class StateTests(unittest.TestCase):
    def test_complete_path(self):
        t={'state':'READY'}
        for s in ['CLAIMED','IN_PROGRESS','SUBMITTED','PEER_REVIEWED','VERIFIED','MERGED']: transition(t,s,'test')
        self.assertEqual(len(t['history']),6)
    def test_no_compile_to_merged_shortcut(self):
        for s in ['READY','SUBMITTED','IN_PROGRESS']:
            with self.assertRaises(ValueError): transition({'state':s},'MERGED','forged')
    def test_dependencies_not_author_claims(self):
        t={'spec_approved':True,'dependencies':['A']}
        self.assertFalse(ready(t,{}))
        self.assertFalse(ready(t,{'A':{'state':'SUBMITTED'}}))
        self.assertFalse(ready(t,{'A':{'state':'VERIFIED'}}))  # A label is not a receipt.
    def test_unapproved_spec(self): self.assertFalse(ready({'dependencies':[]},{}))
    def test_overlapping_scopes(self):
        self.assertTrue(overlaps(['research/foo/'],['research/foo/X.lean']))
        self.assertFalse(overlaps(['research/foo/'],['research/foobar/']))
    def test_path_escape(self):
        for p in ['/tmp/p','../p','foo/../../p','.git/config','x/.git/config']: self.assertFalse(safe_relative(p))
        self.assertTrue(safe_relative('research/Proof.lean'))
    def test_final_only(self):
        self.assertEqual(parse_answer('{"verdict":"PASS"}')['verdict'],'PASS')
        with self.assertRaises(ValueError): parse_answer('Looks good: PASS')
        events='\n'.join([json.dumps({'type':'item.completed','item':{'type':'command_execution','text':'{"verdict":"PASS"}'}}),json.dumps({'type':'item.completed','item':{'type':'agent_message','text':'{"verdict":"FAIL"}'}})])
        self.assertEqual(parse_answer(events)['verdict'],'FAIL')
    def test_claude_envelope_is_not_the_task_answer(self):
        inner={'outcome':'SUBMITTED','candidate_sha':'a'*40,'base_sha':'b'*40}
        envelope={'type':'result','is_error':False,'subtype':'success',
                  'modelUsage':{'claude-opus-5-5':{}},'result':json.dumps(inner)}
        self.assertEqual(parse_answer(json.dumps(envelope)),inner)
        with self.assertRaises(ValueError):parse_answer(json.dumps({'type':'result','result':'ordinary prose'}))
    def test_terminal_state(self):
        with self.assertRaises(ValueError): transition({'state':'MERGED'},'READY','again')

if __name__=='__main__': unittest.main()
