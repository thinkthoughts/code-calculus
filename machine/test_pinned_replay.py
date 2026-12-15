"""Pinned-replay snapshot check (deliverable 3)."""

import hashlib
import os
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))

PINNED_SHA256 = "7c3536a3b12ee1bbb126b5623102f829f3dc260343342818a33dbf374c6de21f"
REPLAY_PATH = os.path.join(HERE, "experiments", "pinned_challenge_replay.json")


class PinnedReplayTests(unittest.TestCase):
    def test_pinned_replay_hash_unchanged(self):
        with open(REPLAY_PATH, "rb") as f:
            actual = hashlib.sha256(f.read()).hexdigest()
        if actual != PINNED_SHA256:
            raise AssertionError(
                "the pinned report changed and requires an explicit, disjoint PR to re-pin: "
                "expected %s, got %s" % (PINNED_SHA256, actual)
            )


if __name__ == "__main__":
    unittest.main()
