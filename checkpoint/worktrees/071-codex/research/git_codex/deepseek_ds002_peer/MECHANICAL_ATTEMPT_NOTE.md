The first independent whole-source compile EXIT0 had exactly the expected three
warning diagnostic heads. The reviewer guard mistakenly counted the prose
phrase “silence this warning:” as a fourth diagnostic. No mathematical source
was edited. Original runner and all logs/hash controls remain byte-preserved
in verify-attempt1.py / attempt1-evidence. The corrected guard counts only
actual location-prefixed warning diagnostic heads; the final run starts with
an independent new empty evidence/objects prefix.

The second fresh whole-source and all-owned audit both passed. The extra
reviewer-created nonvacuity reader used a wrong lemma namespace
EuclideanSpace.norm_single; the actual pinned API is PiLp.norm_single.
This reader-only error and its failed audit remain in attempt2-evidence,
calibration-reader-attempt2.txt, and verify-attempt2.py. Original DS002 source
remains byte-identical. Final gate rebuilds the same source in a new empty prefix.
