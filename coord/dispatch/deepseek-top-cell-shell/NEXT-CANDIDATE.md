# Proposed next edge: upgrade the SAME top-cell shell move to a relative ambient isotopy

**Root decision pending; not assigned or dispatched.** No new task ID, code change or worker message is created. This is a bounded source/API design check along the DS025 handoff chain, not a mathematical re-review or build.

## Why this is the next nonduplicate edge

The actual DS025 candidate is `71be4ba955ca12bc3626d7279f736defa861f7a9`, with post-completion verification `674ccabc77ee577979b5a73e01cb7f74a6c167e4`. `TopCellShell.lean`, SHA `e94bf94efc039f0d747f05adbb32279d3fc6eaf856c721d411276b530fb43148`, proves the original `TopCellShellContract E`. Its handoff explicitly leaves **formal-datum/source-isotopy compatibility** outside the result. The existing `FiniteHandleConsumer.md §5` names precisely that next use: the endpoint shell move alone transports an actual family but does not retain the chosen original formal datum/comparison.

A useful next geometric input is therefore an **actual source ambient isotopy**, relative to a single neighborhood of the entire original attaching trace, ending at the SAME H of a selected DS025 witness. It must not be another shell theorem, identity calibration, compact-set HandleData, arbitrary finite fold, source restriction, or a conditional “given the desired isotopy” statement.

The necessary generic isotopy and joint extension machinery already exists. **Do not rederive the three-stretch norm regimes or create a new parametric radial compression library.** The new obligation is to connect those tools to the original derived cell, retain the original c/H endpoint witness, and produce uniform relative support in the original E.

## Exact proposed original-input terminal

Use exactly the original contract inputs, with no supplied c,H,isotopy or fitted chart:

```lean
{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
[FiniteDimensional ℝ E]
(h4 : Module.finrank ℝ E = 4)
(R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
(hR : IsCombinatorialManifoldWithBoundary 4 R)
(s : Finset E) (hs : s ∈ R.faces)
(hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5)
(V : TopologicalSpace.Opens E) (htrace : lowerTrace R s ⊆ V)
(ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1/2)
```

Write `E4 := EuclideanSpace ℝ (Fin 4)`, `C := (derivedNeighborhoodCell R s).space`, `A := lowerTrace R s`. Proposed conclusion, with a single fixed c and family Ht:

```lean
∃ c : OpenPartialHomeomorph E4 E,
  c.source = Set.univ ∧
  c '' Metric.closedBall (0 : E4) 1 = C ∧
  c '' Metric.sphere (0 : E4) 1 = A ∧
  c '' Metric.closedBall (0 : E4) (2*ρ) ⊆ interior C ∧
  ∃ Ht : unitInterval → E ≃ₜ E,
    Continuous (fun z : unitInterval × E => Ht z.1 z.2) ∧
    Continuous (fun z : unitInterval × E => (Ht z.1).symm z.2) ∧
    Ht 0 = Homeomorph.refl E ∧
    (∀ t, Ht t '' C = C) ∧
    Ht 1 '' (C \ c '' Metric.closedBall (0 : E4) ρ) ⊆ V ∧
    (∃ K : Set E, IsCompact K ∧ K ⊆ interior C ∧
      ∀ t x, x ∉ K → Ht t x = x) ∧
    (∃ O : TopologicalSpace.Opens E, A ⊆ O ∧
      ∀ t x, x ∈ O → Ht t x = x)
```

An implementation may first prove a reusable **witness upgrade**: take the actual c,H,O output of DS025, derive the model support, and construct Ht with `Ht 1 = H`. Then instantiate it using `topCellShell E` to discharge all those intermediate inputs in the original-input terminal above. This explicitly preserves a chosen original endpoint instead of selecting a new shell move. The intermediate helper's given endpoint is legitimate; it must not replace the final original-input theorem.

The outside-interior identity follows from the common K; retaining it explicitly as a companion is fine. Do **not** require `Ht t '' (C\hole) ⊆ V` at every t: at t=0 that would demand the original shell already lie in V, which the original contract does not assume. Only the endpoint shell inclusion is required. No center/whole-small-hole fixation is added.

## Existing tools checked; required reuse

Only the DS025 main/handoff, original contract/finite consumer, and these directly adjacent reference files were inspected:

1. `DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean`: actual `radialStretchHomeomorph`, fixed-parameter `continuous_radialStretch`, `exists_radial_compression_supported`. No existing DS025 ambient-isotopy terminal was found here. The static radial constructor is already done; do not repeat it.
2. **`DifferentialGeometry/Topology/Homeomorph/Alexander.lean`**, namespace `Homeomorph`: `rescale`, `continuous_rescale`, `rescale_symm`, and especially **`Homeomorph.alexander_trick`**. For a genuine `f : E4 ≃ₜ E4` fixed outside `ball 0 b`, this already produces a jointly continuous forward/inverse family, identity at0, endpoint f at1, and both maps fixed outside that same ball for all times (plus the shrinking support refinement on [0,1]). Its bounded-displacement argument and continuity at zero are proved, not new assumptions.
3. **`DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean:138`**, `DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding`. Inputs: actual open embedding j, a family of real homeomorphisms e_t, one compact K with uniform exterior fixation, and joint forward/inverse continuity. Outputs: ambient family with exact values on j, uniform exterior fixation, joint forward/inverse continuity and identity normalization. The parameter T is arbitrary. This generic family extension must be reused rather than re-proved.
4. `DifferentialGeometry/Topology/ClosedBall/AlexanderTrick.lean` has a differently scoped sphere-homeomorphism cone extension; it is not the needed relative ambient-isotopy theorem. `ClosedBall/RadialShell.lean` deforms an open shell to its sphere but is **not** an ambient isotopy; it must not be substituted.

Absolute reference root:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/`.

The current original contract requires a real global-source open chart, not merely the closed pair. DS025 correctly supplies it through `LashofNormChartBridge.exists_round_protected_expanded_chart`. There is no new Schoenflies or extension-of-closed-pair premise to invent.

## Short source-faithful proof route

1. Select the actual DS025 c,H,O witness unchanged. Since H fixes outside `interior C` and C lies inside the open chart target, H preserves that **actual target** in both directions. Prove this from injectivity/exterior fixation; do not assume it. Conjugate its target restriction through the actual chart to obtain a genuine model `e : E4 ≃ₜ E4` satisfying `c(e x)=H(c x)`.
2. Compactness of the model sphere and the **existing** `DSTopCellShell.exists_shell_radius` applied to the identity neighborhood O give `0<b<1` such that H is identity on the charted closed outer shell. Outside the unit cell it is already fixed. Thus e fixes every point with `b≤‖x‖`. No computation of the original three radial stretches is needed.
3. Apply the existing **`Homeomorph.alexander_trick e`** at radius b and restrict its time parameter to I. It provides joint continuity at0, actual homeomorphisms and joint inverses with uniform support in `closedBall 0 b`.
4. Apply the existing **family** compact-support extension through `j=↑c`. Exact chart values and exterior fixation give `Ht 1 = H` globally, not just on the cell. The extension's normalization gives `Ht 0 = refl`. Uniform support is in the single compact image `c '' closedBall 0 b ⊆ interior C`, hence every time preserves the original cell. The actual open complement of that support gives one full-trace identity neighborhood.
5. Endpoint shell inclusion and doubled-hole containment are inherited from the **same** DS025 witness. This is a new relative source-isotopy edge, not a reconstruction or re-acceptance of its static geometry.

This route can use one small upgrade helper plus the direct original-input terminal, preferably one new source such as `TopCellShellIsotopy.lean` under a root-approved scope. It should import the frozen `TopCellShell` candidate and the two original generic tools; it need not import all the earlier helper/scratch modules, which repeat declarations. The flat/canonical dependency identity issue remains explicit; choose one coherent DS025 environment and do not weaken or redefine the original contract to solve an import collision.

## Actual next consumer and honest boundary

An original formal datum defined on the full chart can be pulled along this actual Ht, with identity on one common attaching neighborhood. This is the missing **source-isotopy data** used when comparing the transported endpoint family `g∘Ht1` with the original formal datum in `FiniteHandleConsumer.md §5` (Lashof printed p305, top-handle omission / relative comparison step). Root owns the formal-germ carrier/differential and its comparison machinery; this proposal does not duplicate that moving work or claim to have constructed a formal BMR homotopy.

In particular, the old actual family g on V need not be defined on all intermediate images of the new shell. Do not claim that `g∘Ht` on one fixed enlarged source is automatically meaningful at every time. The isotopy supplies real geometric data; the formal-domain/common-germ adapter remains a separate exact consuming proof. S2, full B, DET and the original theorem remain open.

If root approves: normal official435 complete-source compilation plus the terminal axiom query and a short exact commit/handoff suffice for author delivery. No new routine old-library audit, no waiting for routine peer review before distinct downstream development, and no duplicate worker are needed. This file itself authorizes none of those actions.
