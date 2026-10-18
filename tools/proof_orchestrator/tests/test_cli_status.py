import importlib.util
from pathlib import Path
import sys
import unittest

TOOLS=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(TOOLS))
spec=importlib.util.spec_from_file_location('orchestrator_cli_for_test',TOOLS/'orchestrate.py')
cli=importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)


class StatusTests(unittest.TestCase):
    def test_empty_status_is_useful(self):
        out=cli.status_summary({})
        self.assertIn('Scheduler: paused',out)
        self.assertIn('Active jobs: 0',out)
        self.assertIn('complete: false',out)

    def test_large_receipt_and_worker_transcript_are_not_dumped(self):
        state={'enabled':True,'jobs':{},'milestones':[{'huge':'x'*100000}],
               'workers':{'claude':{'status':'PAUSED','reason':'auth absent','transcript':'PRIVATE'}},
               'tasks':{'CL-2':{'state':'SUBMITTED','owner':'claude','proof_receipt':'PRIVATE'}},
               'human_reports':[{'category':'E','status':'OPEN','subject':'Sign in'},
                                {'category':'B','status':'CLOSED','subject':'Resolved dispute'}]}
        out=cli.status_summary(state)
        self.assertIn('CL-2: SUBMITTED (claude)',out)
        self.assertIn('claude: PAUSED',out)
        self.assertIn('E: Sign in',out)
        self.assertNotIn('PRIVATE',out)
        self.assertNotIn('Resolved dispute',out)
        self.assertLess(len(out),1200)


if __name__=='__main__': unittest.main()
