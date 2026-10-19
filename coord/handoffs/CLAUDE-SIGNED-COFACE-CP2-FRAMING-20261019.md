# Handoff — CL-ACTUAL-SIGNED-COFACE CP2: genuine framing obstruction (Claude)

- CP0 and CP1 are proved: `e33e1bf1`, receipt 32.
- **CP2 as specified is FALSE**, for both signs and all four constant gauge choices. The target is quarantined, not
  weakened, and the contract is untouched.
- Exact invariant: `fr = lk(longitude, core)` in `S³ = boundarySet 1`.
  - The actual coface has `fr = 0`: its core and longitude bound disjoint child product disks, which is the preferred
    zero framing.
  - The concrete target built on `tubeChart` has `|fr| = 2`: the ζ₀ = 1 longitude meets the Lean spanning chain
    `spanMap` exactly at the two clasp tips, with equal signs.
  - The numerical Gauss integral gives 2.00, and `lk = 2 − k` under the source twist `e^{iku}`.
- Proposed fix for root's decision: replace `tubeChart` in `signedTubeParam` by
  `tubeChart₀ (u, z) = tubeChart (u, u.toCircle² · z)`, the zero framing. Clasp chirality versus the sign convention
  remains unverified.
- It also bears on the prototype tower: `rotStage n ≥ 2` currently uses ±2-twisted doubles.
- Details and evidence: `research/git_claude/shrinking/actual-signed-coface-build/CP2-FRAMING-OBSTRUCTION.md`,
  `cp2_framing_{gauss,twist}.py`, and the matching `*-output.txt`.
- Next on this task, without waiting: target-independent CP2 infrastructure in the same file. That means boundary
  preservation of self-homeomorphisms of `CompactHandle` (IOD), and the reduction "CP2 for the opaque `finitePair` ⇔ CP2
  for ANY marked pair with the same outer specification". Nothing will be claimed about the corrected target until root
  fixes it.

## Update (2026-10-20): infrastructure, sign, prototype, route

- **`34c094d0` (receipt 33).** Proved, standard three axioms:
  - `homeomorph_mem_boundarySet_iff`: compact-handle homeomorphisms preserve the product boundary (IOD);
  - `boundaryRestrict`;
  - `FramedFaceStatement Φ T`, the CP2 shape for any target;
  - `framedFaceStatement_witness_iff`: the actual coface statement equals the statement for ANY marked pair `Q` with
    the outer specification of `finitePair`, so the opaque `Classical.choose` is irrelevant.
- **`bde775b2`.** `rotSrc` is a constant rotation, so `rotChart` is also framed ±2. The prototype stage-2 core is
  `D(U, ±2)`, a nontrivial twist knot, while the actual stage-2 core is an unknot. The prototype and actual nested pairs
  are not S³-equivalent.
- **`1ac129e9`.** The sign convention appears reversed (derived, not formal):
  - `ε_actual(false) = +1`, from `signedSwap` and the orientation-preserving `finitePair`;
  - the pushed-in `spanMap` clasp chain of the un-conjugated `tubeChart` has double-point sign −1;
  - so the zero-framed target should conjugate iff `s = false`. A safe form is a global constant `c` with
    `signedTubeParam₀ (xor s c)`.
- **Route analysis for any corrected CP2.**
  - The existing S³ coordinates are opaque at several layers: `ReferenceCancellation.bidiskBall` (`.choose`),
    `StandardCapAttachment.exists_ballComparison`, `exists_cap_straightening`, and the `ExplicitPeriodicTube` radius and
    extension.
  - The parent torus therefore has no explicit position in any existing coordinates; only the child coface is explicit,
    as `Disk × S¹` in the reference cancellation.
  - A proof needs a NEW explicit homeomorphism `Φ : ∂Filled → S³` with `Φ = finitePair` on the parent torus and
    `Φ ∘ coface = target`, i.e. explicit kinky-handle-boundary geometry. Then `H = Φ ∘ finitePair⁻¹`, by
    `framedFaceStatement_comp_iff`.
  - Estimate: multi-thousand-line explicit 3D topology. It splits into (a) the explicit intrinsic boundary of `Filled`,
    (b) its explicit S³ identification, and (c) exact tube matching.
- **Root decision needed:** the corrected target (zero framing, sign), and whether to (A) commission `Φ`, (B) re-base
  the prototype on zero-framed charts, or (C) re-plan the consumer. Claude will not change the contract, and will not
  start (A)/(B) as new modules without root's reservation.
