# SPEC revision 2 — answers to review LEAD-CL-REVIEW-H1-HANDLE (R1–R5)

LEAD-CL-H1-HANDLE r2, 2026-11-13. Supersedes SPEC.md §2–§4 (r1 files kept, not edited). The original theorem is
INCOMPLETE. Freedman's text was read this time (F:3462–3536); the r1 limitation "text not readable" is lifted.

## R1 — half-handle cocores (BLOCKER fixed) — `H1HandleTargetR2`
- `Placement = interior | half s | mixed s`, `s ∈ {bottom (V), top (V')}`. Interior handles are as in r1.
- Cocores: domain `CD k = ℝ^(4−k) × ℝ` (dimension 5 − k), sup-norm unit ball.
  - interior: full (5−k)-ball, off V ∪ V'.
  - half s: the HALF-ball `q.2 ≥ 0`, flat face `q.2 = 0` in `V_s`, rest off V ∪ V' (the half-disk `{0} × Q` of review
    F1.2/F1.3). Its curved boundary (`sphere ∩ {q.2 ≥ 0}`) lies in the new frontier.
  - mixed s: a (5−k)-ball INSIDE `V_s` (ARGUED: a mixed k-handle adds a (k−1)-handle to `X ∩ V_s`, and its strata-
    preserving dual is the (5−k)-disk dual to that one inside `V_s`; see REPORT "truth checks").
- `HandleResultR2.retract_cocore` targets `frontier tail ∪ ⋃ cocores` with these cocores. `retract_core` is unchanged.

## R2 — I4 with mixed sites
`mixed s` site: core = half-disk `closedBall ∩ {fc x ≥ 0}` in ℝ^k; curved arc `sphere ∩ {fc ≥ 0}` → `Fr X`,
transverse to `Fr X` (radial ρ-derivative, also at the two corners); flat face `fc = 0` → `V_s`, with the inward normal
`e₀` NOT tangent to `V_s` (`NotTangent`, via `mfderiv` of `bottom`/`top`); open core and the open face on the
removed side. So the attaching circle lies in `Fr X ∪ (X ∩ V_s)` and crosses the corner `Fr ∩ V_s` transversally,
twice (F:3510, F:3515). `i4Allowed`: subtract, k = 2, any placement (both sides; F:3510 uses V' for n odd, V for n
even). I5 keeps `interior` (F:3531–3532: "in interior (W) and with attaching region in Fr(Wn)").
DESIGN-OPEN (stated precisely): attaching circles meeting the corner more than twice, or lying wholly in
`V'_n \ Fr`. ARGUED: a circle wholly in `V'_n` can be homotoped inside `V'_n` to reach `Fr ∩ V'` (no component of
`V'_n` lies in `int W_n`, since `V'` has no compact component and `W_n` excludes a neighbourhood of a compact set), which
does not change the class in `H₂(W_n, ∂⁻W_n)`. I have no argument for ≥ 4 corner crossings. A polygonal core
(m faces) is the extension if needed.

## R3 — sequences of batches
`iterProg step L` / `seqProg step`: finitely many steps, each chosen after seeing the previous result (nested ∀/∃).
`stepR2 allowed`: one batch of EITHER mode ("back and forth", F:3478, F:3502, F:3531).
- i2: k = 1, any placement, both modes (the (5,4) pairs of F:3495–3496 are `half`).
- i3: k ≤ 2, any placement, both modes (γ′ ⊂ V_{n−1}, F:3504–3505: `half` 1-handles or `mixed` 2-handles along V; nested
  sub-disks of Δ, F:3506, by alternating subtract/attach steps).
- i4: subtract, k = 2, any placement (mixed included).
- i5: interior, k = 2, both modes.

## R4 — the handle-model split (attach mode only; subtraction is PROVED from attachment)
- `HandleModel X N S O`: for each site a chart `MS k = ℝ^k × ℝ^(5−k) → W U`, `ContMDiffOn` and an immersion
  (`mfderivWithin`) on `modelRegion` (domain ∩ box of radius 40), injective there, open image of the relatively open
  part, `chart (x,0) = core x`, model face `modelFace` (half: `fc z = 0`; mixed: `fc x = 0`) → `V_s`, the rest → off V ∪ V',
  disjoint images in `O`, and NORMAL FORM `chart w ∈ X ↔ μ₀ w ≥ 0`, `μ₀ = |x|² − |z|² − 1`.
- `μ₁ = μ₀ + 2·β(|x|² + 2|z|²)`, `β(s) = smoothTransition((1000 − s)/999)` (1 for s ≤ 1, 0 for s ≥ 1000).
  ARGUED regularity: `∂μ₁/∂|x|² = 1 + 2β' > 0`, `∂μ₁/∂|z|² = −1 + 4β' < 0` (β' ≤ 0 and |β'| ≤ sup smoothTransition'/999),
  so the only critical point is the origin, where `μ₁ = 1`; same on the faces. `μ₁ = μ₀` near the region's edge.
- `HandleModel.tail` = X off the charts ∪ charts of `{μ₁ ≥ 0}`. Model sets `modelTrace`, `modelCore`, `modelCocore`.
- HA0 `handleModelExistsTarget U` (tubular neighbourhood + collar + normal form; XL).
- HA1 `handleNeatModelTarget U`: the model tail is closed and has a `NeatFrontier`.
- HA2a `modelRetractTarget`: the two face-preserving Euclidean strong deformation retractions of `modelTrace` onto
  `(trace ∩ {μ₀ = 0}) ∪ modelCore` and onto `(trace ∩ {μ₁ = 0}) ∪ modelCocore`, all placements, k = 1, 2.
- HA2b `handleGlueTarget U`: HA2a ⇒ for every model with a neat model tail, a `HandleResultR2` with that tail
  (gluing through the charts; continuity where the trace thins).
- PROVED: `handleNeatTargetR2_attach_of_split : HA0 → HA1 → HA2a → HA2b → handleNeatTargetR2 U .attach`.

## R5 — reductions and the vacuity hole
- `AfterBatchR2` contains `Nonempty (HandleResultR2 …)`; `runs_seqR2` proves that official programs run WITHOUT any
  handle hypothesis, so `iℓGeometryR2 R ⇒ improveTarget R (ℓ−1)` outright. `not_afterBatchR2_of_isEmpty`: the
  reviewer's empty-result batch (C1) cannot discharge an official step.
- Weak forms `iℓGeometryW` (∀-only, what a Freedman worker proves) are converted with the handle leaf:
  `handleNeatTargetR2 U .attach → iℓGeometryW R → improveTarget R (ℓ−1)`; `afterBatchW_of_isEmpty` shows why they
  must never be used without it.
