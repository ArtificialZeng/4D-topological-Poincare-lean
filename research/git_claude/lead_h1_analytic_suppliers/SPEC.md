# SPEC — the two analytic suppliers of the H1 handle model (LEAD-CL-H1-ANALYTIC, 2026-11-13)

Original theorem INCOMPLETE. Both suppliers stay OPEN; this file is a construction route.
Status words: **PROVED** = official build exit 0 in this scope; **FROZEN** = statement compiled in
`source/HA2Statements.lean`, not proved; **DESIGN** = argued on paper only, not checked by Lean.

Setting: `W U ⊆ P × [0,1]` (open), `haPi : W U → P`, `haHeight : W U → ℝ`, `V = {height 0}`,
`V' = {height 1}`. `P` is a T2 smooth 4-manifold, NOT assumed σ-compact, so every gluing below
uses finitely many bump functions over a compact set.

## 0. Finding that changes the task (PROVED, `HA1Mixed`)

`HandleSiteR2.core` is smooth on all of `ℝ^k`, with values in the manifold with boundary `W U`.
At a face point of a mixed site the height `haHeight ∘ core : ℝ^k → [0,1]` has an interior
extremum, so `d core (e₀)` is height-horizontal, hence tangent to `V_s` — contradicting
`face_transverse`. Therefore **no site with `placement = .mixed s` exists**
(`HandleSiteR2.placement_ne_mixed`), and
`ht_oneCoreTubularTarget U ↔ ha_oneCoreTubularNonMixed U` (interior + half only).
The corner case of supplier 2 is vacuous for the frozen definition. This is a defect of the
frozen site definition, not a theorem about Freedman's mixed handles: I3/I4 batches as frozen
can never contain a mixed site (`i3Allowed`, `i4Allowed` allow them, nothing can inhabit them).
A repaired definition (core smooth on the half-space `fc x ≥ 0` only) is NOT covered by this
spec; section 4 says what would change.

## 1. Engines that already exist (checked by `#check` on this LEAN_PATH)

| Need | Existing constant | Limits |
|---|---|---|
| complete flow on `W U` of a compactly supported field tangent to the ends | `NativeBoundaryFlow.exists_capped_complete_solution_family`, wrapper `hc_uniform_capped_flow` | joint smoothness only near time 0 |
| uniqueness of integral curves THROUGH the boundary | `NativeFlow.integralCurveOn_Ioo_eqOn`, `NativeFlow.integralCurve_eq` | – |
| local normalised field at an interior regular point | `RegularSlabFields.exists_interior_local_field` (`dg(V) = −1`) | – |
| local horizontal field near an end from a product-form function `f(x) + r(t)` | `RegularSlabFields.exists_local_horizontal_transport` | needs product form; apply it to the CLOCKS `haQb`, `haQt` (`r = 0`), not to `ρ` |
| whole-slab gluing | `glue_compact_native_fields` (private, needs `SigmaCompactSpace`) | NOT usable: copy the algebra, replace the partition of unity by finite bumps |
| bumps on manifolds with corners | `SmoothBumpFunction.nhds_basis_tsupport`, `.eventuallyEq_one`, `.contMDiff`, `ContMDiffOn.smul_section_of_tsupport` | – |
| `W U ≅ P × I` locally | `openSubtypePartialDiffeomorph`, `isInvertible_mfderiv_partialDiffeomorph` | – |
| ordinary inverse function theorem | `HasStrictFDerivAt.toOpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm` | boundaryless only |
| tangent vectors of `W U` | `ha_tangent_eq_zero`, `ha_bottom_range`, `ha_top_range`, `ha_core_height_deriv_zero` (PROVED here) | – |

Not found and NOT needed by the routes below: a tubular neighbourhood theorem, a trivialisation
of a normal bundle, an inverse function theorem on manifolds with boundary, smooth dependence of
ODE solutions on parameters, an extension of `ρ` across the boundary.

## 2. Supplier 1 — `hcCompactLevelCollarsTarget U`

Route: ONE vector field, no chart straightening of `ρ`.

* **S1-R (PROVED, `HA3Flow` + `HA3Collar`, 571 lines)**
  `hcCompactLevelCollarsTarget_of_levelField : ha_levelFieldTarget U → hcCompactLevelCollarsTarget U`.
  Input `HALevelFieldData N K`: smooth compactly supported `V` tangent to the ends, `dρ(V) = 1`
  on an open `N0 ⊇ K`, bottom clock `haQb w = ρ(haPi w, 0)` with `d haQb(V) > 0` on an open
  `Nb ⊇ K ∩ V`, top clock `haQt` likewise on `Nt ⊇ K ∩ V'` (over `U`).
  Construction: `fflow = Φ^V`; `bflow (p,t) = Φ^V((p,t), ρ(p,0) − ρ(p,t))`;
  `tflow (u,t) = Φ^V((u,1−t), ρ(u,1) − ρ(u,1−t))`. Level laws: `d/ds ρ(Φ_s w) = 1` while the
  flow line stays in `N0` (uniform time by the tube lemma). Injectivity without any inverse
  function theorem: equal collar points have base points on one flow line (group law), with
  equal clock values, and the clock is strictly monotone on the line.
* **S1-L (FROZEN `ha_localLevelFieldTarget`, new, est. 250–350 lines)**. At a level point:
  interior — negate `exists_interior_local_field`; bottom — `exists_local_horizontal_transport`
  with `g := haQb N`, `f := ρ ∘ bottom`, `r := 0` gives a horizontal `W₀` with
  `d haQb(W₀) = −1`; `dρ(W₀) = −1` at the bottom points (`ha_bottom_range`: horizontal vectors
  there are `d bottom (u)` and `ρ ∘ bottom = haQb ∘ bottom`), so `y ↦ dρ_y(W₀ y)` (smooth:
  `ContMDiff.contMDiff_tangentMap`) is negative on a smaller open set and `V := W₀ / dρ(W₀)`
  works; top — the same through `eA.trans eB` as in `exists_top_local_field`. Shrink to
  height `< 1/2`, resp. `> 1/2` and over `U`.
* **S1-G (FROZEN `ha_glueLevelFieldTarget`, new, est. 300–400 lines)**. Cover `K` by finitely
  many `{φ_i = 1}` of bumps with `tsupport φ_i ⊆ O_i`; `D = Σ φ_i`,
  `g = θ(D) / (D + 1 − θ(D))` with `θ = Real.smoothTransition (4·D − 1)` (denominator positive,
  `g = 1/D` where `D ≥ 1/2`); `V = g • Σ φ_i • V_i`, `N0 = {D > 1/2}`,
  `Nb = N0 ∩ {height < 1/2} \ ⋃_{interior i} tsupport φ_i`. All three conditions are linear in
  `V` pointwise, so only `mfderiv` linearity is needed after the smoothness of the section.

## 3. Supplier 2 — `ht_oneCoreTubularTarget U` (interior and half placements)

Route: shrink the core to its centre by a flow, take ONE chart there, flow back; then correct
the levels by a flow time shift that is a first integral. Every inverse is explicit.

* **T1 (FROZEN `ha_flowRegularityTarget`, new, est. 200–300 lines)**: the engine's flow is
  jointly smooth on `ℝ × W U`. Near `(t₀, w₀)`: cover the compact arc `Φ(w₀, [0,t₀])` by the
  engine's local smoothness boxes, take `n` with `t₀/n` below their common time, write
  `Φ_t = Φ_{t₀/n}ⁿ ∘ Φ_{t−t₀}`-type compositions with the group law.
* **T2a (FROZEN `ha_centerChartTarget`, new, est. 300–400 lines)**: a chart at `core 0` with the
  core as the `x`-plane. Interior: `(x,z) ↦ ext⁻¹(ext(core x) + L z)` and the ordinary inverse
  function theorem. Half: the same in a chart of `P` for `haPi ∘ core` (an immersion at 0 by
  `ha_tangent_eq_zero` + `ha_core_height_deriv_zero`), times the height: `chart (x,(z₀,z')) =
  haIb (ψ⁻¹(…), z₀)`; the inverse is `(ψ ∘ haPi, haHeight)`, smooth through the boundary
  (`haIb_smooth`, PROVED).
* **T2b (FROZEN `ha_radialFieldTarget`, new, est. 350–400 lines)**: a field `R` in `G`, tangent
  to the ends, with `R (core x) = d core_x (−x)` on the closed unit disk. Local extension through
  a local left inverse of the immersion; injectivity + compactness make the local pieces agree
  with the core on the whole disk; finite bumps and the normalisation `g` of S1-G (the condition
  is affine). Half: horizontal lifts from `P`; `d core = d (bottom ∘ haPi ∘ core)` also on the
  unit sphere by `ha_tangent_eq_zero`.
* **T3 (FROZEN `ha_shrinkTubeTarget`, new, est. 350–400 lines)**:
  `tube (x,z) = Φ^R_{−s}(chart (e^{−s} x, ε z))`, `inv = scale⁻¹ ∘ chart.inv ∘ Φ^R_s`.
  Core: `τ ↦ core (e^{−τ} x)` is an integral curve of `R` on `(0, s+1)`; uniqueness
  (`integralCurveOn_Ioo_eqOn`) and `τ → 0⁺`. Strata and `in_V`: the flow preserves both ends
  and `tsupport R ⊆ G`. No injectivity argument, no radius-40 reparametrisation: `s` is large.
* **T4 (FROZEN `ha_adaptTubeTarget`, new, est. 600–800 lines, split in two modules)**:
  (a) in tube coordinates `Y = b · (x ∂_x) / ∂_r(ρ ∘ tube)`, cut off near `|x| = 1`, `z` small;
  pushed to `W U` it is smooth (`ContMDiffOn.contMDiffOn_tangentMapWithin`), tangent to the ends
  (no `z`-component), `dρ(Y) = 1` near the attaching sphere (positivity from `S.transverse`
  and continuity), and `x/|x|`, `z` are first integrals. (b) `Θ w = Φ^Y (w, c − ρ(tube (x̂ w, z w)))`
  with a cut-off of the time; its inverse is the same formula with the opposite sign because the
  time is constant on flow lines; `Θ` fixes the core and sends the slices `|x| = 1` to
  `{ρ = c} = Fr X` (`neatLevelTarget_holds`); the adapted tube is `Θ ∘ tube ∘ (id × ε)`.
* **Assembly (PROVED, `HA4Tube.ht_oneCoreTubularTarget_of_parts`)**: T1, T2a, T2b, T3, T4 give the
  frozen supplier; the support is `C.G`, the given collar flows are not used.

## 4. Risks and what is not covered

1. S1-L/S1-G, T1–T4 are DESIGN + FROZEN, not proved. The statements were written to be true as
   stated; only S1-F (`ha_levelFieldTarget`) has been validated by a consumer proof (S1-R).
2. T4 is the largest and least certain item (smooth push-forward of a field through a chart with
   boundary, first integrals). If it stalls, the fallback is a parametrised inverse function
   theorem on a half-space for height-preserving maps (pure Euclidean, est. 350–400 lines).
3. A repaired mixed placement would need T2a with a corner chart and a radial field tangent to
   `V_s` along the face; T3 and T4 are placement-independent in form. Not designed further.
4. Line estimates are estimates; none was measured.
