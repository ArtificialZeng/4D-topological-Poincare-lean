"""No models, Git writes or project data; bounded lock-entry regressions."""
import contextlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from dsh_queue_worker import shared_lock


class FakeEngine:
    def __init__(self, failures):
        self.failures = failures
        self.entries = 0
        self.acquired = 0
        self.exits = 0

    @contextlib.contextmanager
    def lock(self):
        self.entries += 1
        if self.entries <= self.failures:
            raise BlockingIOError('synthetic temporary contention')
        self.acquired += 1
        try:
            yield
        finally:
            self.exits += 1


class LockTests(unittest.TestCase):
    def test_transient_contention_reloads_then_runs_body_once(self):
        e = FakeEngine(2)
        waits, bodies = [], []
        with shared_lock(e, attempts=3, sleep=waits.append):
            bodies.append('single actual operation')
        self.assertEqual((e.entries, e.acquired, e.exits), (3, 1, 1))
        self.assertEqual(len(waits), 2)
        self.assertEqual(len(bodies), 1)

    def test_body_blocking_error_never_repeats_commit(self):
        e = FakeEngine(0)
        with self.assertRaises(BlockingIOError):
            with shared_lock(e, sleep=lambda _: None):
                raise BlockingIOError('host body failure after acquisition')
        self.assertEqual((e.entries, e.acquired, e.exits), (1, 1, 1))

    def test_persistent_contention_is_bounded(self):
        e = FakeEngine(99)
        with self.assertRaises(BlockingIOError):
            with shared_lock(e, attempts=3, sleep=lambda _: None):
                self.fail('must not execute without lock')
        self.assertEqual((e.entries, e.acquired, e.exits), (3, 0, 0))


if __name__ == '__main__':
    unittest.main()
