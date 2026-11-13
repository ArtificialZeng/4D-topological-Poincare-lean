# REVIEW R2 — LEAD-CL-REVIEW-H1-HANDLE: re-review of revision 2 (commit `557523406`)

Reviewer: Claude (Opus 5.5), independent, 2026-11-13. Reviewed: `lead_h1_handle_leaf/SPEC_R2.md`,
`source/H1HandleTargetR2.lean` (cited `T2:line`), `H1HandleReduceR2.lean`, `H1HandleSanityR2.lean`.
Text: `freedman1982.txt` (`F:line`).

Labels:
- **COMPILED**: checked by Lean 4.35.0 in `source/RevHHR2Checks.lean`, `build/RevHHR2Checks-002.json`, exit 0.
  Attempt 001 failed on a missing `open scoped`. No `sorry`. Axioms are exactly `propext`, `Classical.choice`,
  `Quot.sound` (probe run 011). The R2 imports were probed first (run 006, exit 0 apart from one test name).
- **ARGUED**: a mathematical argument written here and not checked by Lean.

## Verdicts

| Q | Subject | Verdict |
|---|---|---|
| 1 | Are R1–R5 resolved? | **PASS_WITH_SCOPE.** R1 PASS. R2 PASS_WITH_SCOPE. R3 PASS. R4: see Q3. R5 PASS_WITH_SCOPE: closed for the official forms (COMPILED), still open for the weak `W` forms (COMPILED), and those are what `improveTargets_of_split` consumes. |
| 2 | Is HA1 true, and is the `smoothTransition` slope bound right? | **PASS.** COMPILED: `|deriv smoothTransition x| ≤ 45` for every `x`. So `|β'| ≤ 45/999 < 1/4`, which gives `1 + 2β' > 0` and `−1 + 4β' < 0` (`RevHHSlope.mu1_partials`). The author needed `< 999/2`. Given that bound, HA1 is true (ARGUED, Q2). |
| 3 | Are HA0–HA2b precise enough, and is HA0 sized right? | **PASS_WITH_SCOPE.** HA2a and HA2b are precise and true (ARGUED, explicit retractions below). HA0 is correctly XL, arguably more. HA1 is undersized: it needs the inverse of a chart at boundary points, and no Mathlib theorem gives that. Fix: add the inverse to `HandleModel` (C1). |
| 4 | Does I4 need attaching circles that cross the corner more than twice? | **PASS_WITH_SCOPE.** Not needed (ARGUED): with Inv3, which I4's input provides, such a class splits into classes that cross at most twice. Circles lying wholly in `V′_n` still need the author's finger move, under a stated condition. |
| **Overall** | | **PASS_WITH_SCOPE.** No BLOCKER and no MAJOR. The r1 BLOCKER is fixed. Changes C1–C3 below are required before the stated assignments. |

## Q1. R1–R5

**R1: PASS (ARGUED).**
- Half-handle cocore (T2:128–140): the half-ball `q.2 ≥ 0` of the sup-norm cube in `ℝ^{4−k} × ℝ`. Its flat face is
  in `V_s`, its curved boundary is in `fY`, and the rest is off `V ∪ V′`. This is exactly the half-disk `{0} × Q`
  of my r1 F1.3.
- With it, the trace retracts onto `fY ∪ Ĉ`, and `fY ∪ Ĉ ≃ fY` because `Ĉ ∩ fY` is a disk. The r1 homology
  obstruction disappears.
- Mixed cocore, a (5−k)-ball inside `V_s`: I checked it independently.
  - k = 1: the mixed 1-handle punctures `fX` and adds a 4-ball component to `X ∩ V`. Then `fY ∪ C ≅ fX` with the
    puncture refilled, and `T ≃ fX`.
  - k = 2: the 4-ball `A×D³` is replaced by `D²₊×S²`, and `fY ∪ C ≃ fX ≃ T`.

  So both retractions are consistent in homotopy, and on `V` they restrict to the dual retraction of the
  4-dimensional (k−1)-handle.

**R2: PASS_WITH_SCOPE.**
- `mixed s` (T2:62–100) is a half-disk core. Its arc goes to `Fr X` and its flat face to `V_s`, crossing the corner
  twice, with transversality at the corners (`Transverse` on the closed arc, plus `FaceTransverse`).
- `i4Allowed` (T2:214) admits it, which matches F:3510–3515. Scope: Q4.

**R3: PASS (COMPILED structure).**
- `stepR2` is either mode (T2:195). `iterProg` and `seqProg` choose each step after the previous result (T2:202–207).
- `iterProg _ 0 … Q ↔ Q X N` (V3), so zero steps is not a loophole.
- i3 now allows k ≤ 2 in both modes and every placement (T2:212). This covers my r1 F3 (a) (γ′ ⊂ V_{n−1}, through
  half 1-handles or mixed 2-handles) and F3 (b) (alternating subtract and attach).

**R5: PASS_WITH_SCOPE.**
- My r1 trick fails against the official step: if no admissible batch has a result, `AfterBatchR2` is false for
  every goal (`afterBatchR2_needs_result`, V1, COMPILED).
- But `AfterBatchW` is still vacuous on a batch with no result (`afterBatchW_vacuous`, V2, COMPILED; the author's
  `afterBatchW_of_isEmpty` says the same).
- `improveTargets_of_split` (H1HandleReduceR2:275) takes `iℓGeometryW`. The split DAG is therefore safe only as long
  as HA0–HA2b are true. A `W` leaf proved through an empty-result batch would be a disproof of the HA conjunction
  (`handleNeatTargetR2_attach_of_split`), presented as progress. This affects which proofs the gate accepts, not
  soundness. See C3.

## Q2. HA1 and the slope bound

**Slope (COMPILED, `RevHHSlope`).**
- `deriv_bound`: `|deriv smoothTransition x| ≤ 45` for all `x`.
- Proof:
  - On `(0,1)`, `smoothTransition = (1 + exp(1/x − 1/(1−x)))⁻¹`.
  - The derivative is `E/(1+E)²·(x⁻² + (1−x)⁻²)`.
  - `E/(1+E)² ≤ min(E, E⁻¹)`.
  - `e^{2−t}(t²+4) ≤ 45` for `t ≥ 2`, using `e^t ≥ t³/6` and `e² < 7.4`.
  - Outside `[0,1]` the derivative is 0. At the two points 0 and 1 the bound follows by continuity and density.
- `beta_slope`: `|β′(s)| < 1/4`.
- `mu1_partials`: `0 < 1 + 2β′` and `−1 + 4β′ < 0` everywhere. These are the two signs SPEC_R2 §R4 uses.

**HA1 true (ARGUED).**
- Write `ξ = |x|²`, `η = |z|²`. Then `∇μ₁ = (2x·∂_ξ, 2z·∂_η)`, and both factors are nonzero (COMPILED). So the only
  critical point is the origin, where `μ₁ = 1 ≠ 0`. On the face hyperplane (`fc z = 0` or `fc x = 0`), the same
  formula in the remaining variables gives the same conclusion.
- `β = 1` for `s ≤ 1` and `β = 0` for `s ≥ 1000`.
- On the box edge `ξ + 2η ≥ 1600`, so `μ₁ = μ₀` near the edge. The modification lies in `|x| < 31.7`, `|z| < 22.4`.
- `M.tail` is closed: at the edges, points of `X` satisfy `μ₀ ≥ 0`, hence `μ₁ ≥ 0`.
- Defining function: glue with a cut-off φ, `ρ' − c = φ·μ₁∘chart⁻¹ + (1−φ)(ρ−c)`, with φ ≡ 1 on the modification.
  Where 0 < φ < 1 we have `μ₁ = μ₀`. `μ₀∘chart⁻¹` and `ρ − c` are regular and have the same zero set and the same
  positive side (`normal`, T2:289). The `∇φ` term vanishes on the level set, so the combination is regular there,
  and likewise on `V` and `V′`.
- **Gap (sizing, not truth):** this needs `chart⁻¹` to be smooth, including at face points for half and mixed
  placements, where the modification touches `V`. `HandleModel` gives only `ContMDiffOn`, `InjOn` and an injective
  `mfderivWithin` on a closed region (T2:275–279). That is an inverse function theorem on a half-space into the
  capped charts, which is not in Mathlib as far as I know (ARGUED). → C1.

## Q3. HA0–HA2b

**HA2a (T2:317) is precise and true (ARGUED, explicit).** All formulas scale `x` or `z` by nonnegative scalars,
which keeps `modelDomain` and `modelFace` (`fc` of the scaled block) and stays in the box.
- Onto `(trace ∩ {μ₀=0}) ∪ core`: shrink `z` radially. `μ₀` and `μ₁` both increase, since `∂_η < 0` (COMPILED sign).
  Stop where `μ₀` reaches 0, or at `z = 0`, where `μ₀ ≤ 0` forces `|x| ≤ 1`, i.e. a core point.
- Onto `(trace ∩ {μ₁=0}) ∪ cocore`: shrink `x`. `μ₁` decreases (`∂_ξ > 0`) and `μ₀ ≤ 0` is kept. Stop at `μ₁ = 0`,
  or at `x = 0`, a cocore point.
- In each case the straight-line homotopy to the stopping map stays in the trace. The stopping parameter is
  continuous because `μ` is strictly monotone along the ray, and trace points cannot approach the switching locus.
- Size: M.

**HA2b (T2:327) is precise and true (ARGUED).**
- `chart` is an injective continuous map on a compact set, so it is a homeomorphism onto its image.
- The model homotopies fix the edge, where `trace = {μ₀ = 0}`. Gluing with the identity on the rest of `fX` is
  continuous by the pasting lemma on a finite closed cover.
- The worker must also prove:
  - `frontier M.tail ∩ chart = chart{μ₁ = 0}` (from `∇μ₁ ≠ 0`; `RevHHSlope` can be reused);
  - a homeomorphism from the sup-norm cube in `CD k` to the Euclidean (half) ball `{x = 0, μ₁ ≥ 0}` that sends
    `q.2` to `fc z`.
- Size: L.

**HA0 (T2:299) is correctly XL, arguably more (ARGUED).**
- A core disk need not fit in one chart of `W U`, so a real tubular neighbourhood is needed (Mathlib has none).
- It also needs:
  - a collar of `fX` near the attaching sphere;
  - straightening `fX` to the hyperboloid `μ₀ = 0` on the whole radius-40 box;
  - boundary and corner versions for the half and mixed placements;
  - flows on a manifold with boundary (Mathlib's integral curves are for the boundaryless case).
- Recommend splitting HA0 into:
  - HA0a: collar of a neat level near a compact set;
  - HA0b: a trivialised tubular neighbourhood of an embedded disk, including the face cases;
  - HA0c: normal form, together with the inverse chart (C1).

## Q4. Corner crossings > 2 (ARGUED: not needed)

Let a generator disk `D` have boundary in `∂⁻ = Fr ∪ V′_n`, crossing the corner `2m` times (m ≥ 2), so its arcs
alternate `Fr, V′, …`.
1. Pick an arc `δ ⊂ D` joining interior points of two V′-arcs that are adjacent, i.e. separated by exactly one
   Fr-arc.
2. I4's input satisfies `InvUpTo 3`, which includes Inv3: `π₁(W_n, V′_n) = 0` for n odd (`V_n` for n even, which
   matches `∂⁻` there). So `δ` is homotopic, with endpoints in `V′_n`, into `V′_n`. The homotopy is a disk `H`
   whose boundary consists of `δ` and pieces of `V′_n`.
3. Then `[D] = [D₁ ∪ H] + [D₂ ∪ H̄]` in `H₂(W_n, ∂⁻)`. The first piece crosses the corner twice (a mixed site). The
   second has `m − 1` Fr-arcs. Induct.
4. General position (2-disks in a 5-manifold, circles in the 4-manifold `∂⁻`) makes the pieces embedded, pairwise
   disjoint and transverse at the corners.

So generators with at most two crossings suffice.

Scope: circles lying wholly in `V′_n` still use the author's finger move across the corner. That needs every
component of `X ∩ V′` to meet `Fr X`. It holds when no component of `V′` lies inside `X` (for example, `V′`
connected and `X ≠` the whole tail). Otherwise a different argument is needed. The polygonal core is not required.

## Required changes

| # | When | Change |
|---|---|---|
| C1 | Before assigning HA1 | Add to `HandleModel` a smooth inverse, e.g. `inv i : W U → MS k` that is `ContMDiffOn` on `chart i '' modelOpen` with `inv ∘ chart = id` there. This moves the boundary inverse function theorem into HA0. Otherwise re-size HA1 to XL. |
| C2 | Before assigning HA0 | Split HA0 into HA0a, HA0b and HA0c (Q3), and record the "component of `X ∩ V_s` meets `Fr X`" condition used for I4 (Q4). |
| C3 | Gate rule | Accept a proof of an `iℓGeometryW` leaf only together with closed HA0–HA2b, or ask workers for the official `iℓGeometryR2`. Whichever form is accepted, the gate must reject any proof that discharges a step through an empty-result batch (V2). |
