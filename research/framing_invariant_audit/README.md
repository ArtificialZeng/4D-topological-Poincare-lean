# Relative normal winding

`REPORT.md` records the primary-source framing obligation, the exact usable APIs, a shortest genuine geometric route and the remaining preferred-framing gaps.

The frozen new proof `PuncturedNormalWinding.lean` constructs actual polar coordinates on a punctured complex closed disk, defines native loop winding, proves based-homotopy invariance, and computes the winding of the actual product/finite-outer twist normal trajectory as its integer m. This integer is relative to the chosen product coordinates. It is not a preferred zero-framing theorem for an immersed core or a comparison with an old chosen tube.

Author gate: official Lean 4.35.0 **PASS**, one whole source with empty diagnostics, 25 public declarations using only the standard three axioms, 4,976 actual import-header sources and 5,013 unchanged recorded hashes, no forbidden proof token/unresolved import. `evidence/verification.json` and `source-freeze.json` give the exact source identity and checks. Independent review is a separate gate.

No canonical, previous frozen proof, or historical archive was changed. The official native Mathlib circle-winding target was built as an additional artifact, without changing its source or package configuration.

Replay: `python3 research/framing_invariant_audit/verify.py` from the workspace root.
