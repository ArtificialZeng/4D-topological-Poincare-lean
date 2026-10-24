# Freeze — CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 001 compiled the same Target without receipts.

Objects (`E`, `H`, `raw` are root's `ActualFiniteOutsideSheetPS`, `6bbdd0c86`):
- `domain = {h < r/2, θ ∈ (−π,π), R − 1/32 < ‖z‖ < R + 1/32}` inside `H` (`h ≥ 0`, including 0), with
  `z = equivRealProdCLM.symm p.2.2` and `w = (r − h) • exp(c + θ)`.
- `chartPoint c d = ⟨(z,w), chartPoint_mem⟩ : ClosedSource`, a point of my FULL closed-normal seam source
  (`977e69632`), which is NOT shrunk.
- `halfspaceChart sign a c = finiteClosedSeamMap sign a ∘ chartPoint c`.
- `seamPair c x = (z, w)` globally on `E`.
- `lowPhysical = if a.2 then signedSwap (sign a.1) (seamPair) else seamPair`.
- `highPhysical = (center a + z, w)`.

`closedSeamHalfspaceTarget`:
- `seamPair = root physical 0 false` (reuse).
- **(1)** `IsOpen domain`; every `chartPoint c` is an `IsOpenEmbedding` with ambient coordinates `seamPair`.
- **(2)** Every `halfspaceChart sign a c` is an `IsOpenEmbedding` into the SAME `FiniteKinkPlumbing.Space`, with
  boundary iff `h = 0`.
- **(3)** EVERY original port `(a,p)` with `‖p.2‖ = r` has `c` and `d` with `h = θ = 0`, `z = p.1` and `w = p.2`, and
  the chart value equals both `localInclusion (localPorts (a.2,p))` and `outsideInclusion (outsidePort ⟨a,p⟩)`.
- **(4)** Low piece: `∃ q`, chart = `localInclusion q` with `closedRealization q = lowPhysical`. High piece: `∃ r`,
  chart = `outsideInclusion r` with pair `= highPhysical`. Both branches are `ContDiff ℝ ∞` with injective
  derivative at every `d`.

No success premise. NOT claimed: quotient differentiability, Stage PS, framing, DET.
