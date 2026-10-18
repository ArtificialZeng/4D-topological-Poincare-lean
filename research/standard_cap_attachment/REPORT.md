# Independent radial cap — marked attachment coordinates

**Author FINAL PASS; root independent FINAL PASS is recorded separately.**

Author official Lean 4.35.0 gate: 2 freshly compiled complete sources with empty diagnostics; all 45 public declarations use only `propext`, `Classical.choice`, and `Quot.sound`; zero forbidden tokens and unresolved imports. All 5190 actual recursive import-header sources / 5227 tracked source-config-record hashes are unchanged. Both frozen source hashes match. No author compiler remains live.

Source order and SHA256:

1. `CapDomeChart.lean` — 29 public declarations — `87758d251ff5c5cfb7eef65defeb333bbe09720fa4ab7f093fa0f04c232c95a3`.
2. `StandardCapAttachment.lean` — 16 public declarations — `89516423e15bc787447e00113b88d66c3e6ac0e8b38cefe789edaf37602316b1`.

Reproduction command from the project root: `python3 research/standard_cap_attachment/verify.py`. It removes the previous author object directory before compiling. Exact commands, diagnostics, all-public axiom output, actual resolved import headers/configuration hashes, and object hashes are in `evidence/`. The separate independent review is `research/standard_cap_attachment_peer_review/REPORT.md` and its `evidence/verification.json`; the root reported complete independent fresh PASS without source edits.

The key result is a genuinely constructed whole-body homeomorphism

`markedCoordinates hε hε1 hr hεr : radialBody ε ≃ₜ I×closedBall (0:ℂ) r`

for `0<ε<1`, `0<r`, `ε²+r²<1`. For every closed-disk parameter w it satisfies the literal formula `markedCoordinates (domeDisk w)=(1,w)` and its exact inverse. The dome itself is the actual graph `(sqrt(1−‖w‖²),w)` in the independent radial body.

The proof derives the full local cap-frontier/sphere identification on the open halfspace ρ>ε, constructs the explicit graph homeomorphism with inverse reading the full complex w, and transports it by the existing ambient cap straightening to a real S2 partial chart. It proves the complete radius-r disk lies in the actual open source and that the explicit plane-center pole `(ε,0)` is in the cap frontier and omitted by that chart. The spherical disk extension theorem then gives a whole-ball comparison retaining every parameter before the actual cylinder coordinates are applied. None of these chart, pole, source, or marked-comparison facts is a desired conclusion placed into a structure field.

This result is the marked radial-body input for a later complete cut-space/standard-tube comparison. It does not itself assert that the entire attaching pair or the actual parent is a dotted complement, or that any specified framing is zero. Canonical, configuration, controlled reference, and earlier frozen proof sources were unchanged.
