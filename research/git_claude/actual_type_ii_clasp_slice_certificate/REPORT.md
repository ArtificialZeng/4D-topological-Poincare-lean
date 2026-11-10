# Lead diagnostic certificate: clasp-sector slice at the fourth level (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Target frozen in `0a06f6b4b` before any proof.

**Proved** (official Lean 4.35.0, `-001` exit 0 for all three modules, axioms `propext`, `Classical.choice`,
`Quot.sound`): `claspSliceCertificate_holds : claspSliceCertificateTarget`.

On a unary tree, from the lower hatch `hatchAlpha false = π/2 + 3/16` and the tags `true, false, true`, the accepted
angle recursion `α ↦ −sigmaOf b α` gives exactly

| level | angle | status |
|---|---|---|
| 2 | `15π/8 + 15/64` (`= secondInputAngle false true`) | generic |
| 3 | `25π/32 + 33/256` | generic |
| 4 | `−7π/128 + 225/1024 ≈ 0.0479` | in the open clasp sector `(−15/128, 15/128)`; no generic representative |

At the fourth angle the constant-angle slice `tubeChart '' stageT ∩ {x | x.1 = α₄}` contains four pairwise disjoint
nonempty meridian disks: two on arc I (parameters `p0`, `p0 + π/2`) and two on arc III (`p3 − π/2`, `p3`).

**What it does not show.** Nothing about `descPiece` at depth three or four: the third- and fourth-port analogues of
the accepted second-port theorem are not proved. It is a statement about the angle recursion and the actual tube
chart only.

**Why it matters.** `slice_generic` cannot describe the trace at every depth with the present parametrization: the
children's clasp sits at parameter `0`, inside arc III, where an ancestor's hatch trace can land. The October file
`WhiteheadSpanningDiskSlice.lean` already recorded hook witnesses at depths 4 and 7 as script evidence; this is the
first of them as a theorem. The lane decision that follows is in the lead plan
(`integration coord/lead/LEAD_PLAN-20261110.md`).

**Receipts.** `TypeIIClaspSliceCertificateTarget-001`, `TypeIIClaspSliceCertificate-001` (empty logs),
`AuditTypeIIClaspSliceCertificate-001` (41 owned declarations std3 and safe, exact frozen type, eight consumed names
pinned to their modules). Environment sha256 in the receipts; the first-normal-inverse environment with this scope's
objects prepended. Probe runs 001–006 archived in `dev/probe-runs` (two ordinary failures: an unimported Mathlib
`π > 3` lemma, replaced by the project's `pi_gt_three''`; two unsimplified membership steps).

Light per-leaf record under the lead's review cadence: no independent review yet; it is due at the next milestone.
The original theorem is INCOMPLETE.
