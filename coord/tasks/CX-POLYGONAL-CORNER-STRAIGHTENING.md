# CX-POLYGONAL-CORNER-STRAIGHTENING

Owner Codex geometry worker. State IN_PROGRESS. No proof/peer/integration SHA yet.
Write scope research/git_codex/polygonal_corner_straightening/ only.
Worktree /Users/zeng/Lean4D-worktrees/codex; branch agent/codex.
Mathematical source: explicit elementary piecewise-linear elbow straightening,
local flatness input for Lashof p.308 step7 polygonal ray construction.
Dependencies: Mathlib linear independence/basis extension, continuous linear
equivalences, product shears. DS004 consumer depends on this output, not conversely.

## Exact intended target

For E4 = EuclideanSpace R (Fin4), two linearly independent original u,v,
construct an actual H:E4≃ₜE4 fixing zero and with
H(t•e0)=(-t)•u for t≤0 and H(t•e0)=t•v for 0≤t.
Prove exact image equality of the WHOLE axis with the two nonnegative rays,
not just containment. Produce the needed coordinate linear equivalence from
independence, never assume H or an equivalent desired straightening.
A relative strengthening uses B e0=-u, B e1=v+u and the positive-part shear;
then H(x)=B(x) for every x with x0≤0, preserving an entire buffered incoming
product collar. A translate handles original nonzero corner z.

First search existing APIs to prevent duplicate infrastructure. Build actual
official Lean4.35.0; all owned declarations standard-three axioms and safety,
exact dependency source/object provenance; independent semantic review before
acceptance. Include actual u=e0,v=e1 calibration. No sorry/admit/custom axioms,
unsafe shortcuts or theorem weakening. No Git operations by subagent.

Not yet an arbitrary TOP-chart transition extension, compactly supported
corridor-controlled deformation, infinite proper ray, normal tube, or final
4D theorem. If only a normalized special case is achieved, record that exact
scope and keep arbitrary independent pair OPEN. Next consumer DS004 local
corner flatness; further controlled finite extension remains separate.
