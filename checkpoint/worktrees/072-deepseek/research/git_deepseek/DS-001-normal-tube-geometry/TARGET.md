# DS-001-NORMAL-TUBE-GEOMETRY: target and interface

Owner: DeepSeek. Scope: `research/git_deepseek/DS-001-normal-tube-geometry/` plus the
`coord/handoffs/DS-001-*` and `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/` handoffs. The
DS-001 consumer body (`research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`) is frozen
at proof HEAD `e4c73edc` (547 owned declarations, author-checked pending independent review);
this scope imports its receipt olean (`20261018T115428Z`) and adds only new declarations.

This document is the requested interface statement. It is not a claim that the geometry is
proved; the original 4D topological Poincaré theorem and the global tube producer remain open.

## 1. The target, exactly

The remaining DS-001 input is an inhabitant of the **anchored** chart-level geometric
structure in the actual topological 4-manifold `M`, with the original prescribed centers
`p : ι → M`:

```lean
structure AnchoredFlatChartFamily (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*)
    extends FlatChartFamily M k ι where
  p : ι → M
  hpU : ∀ i, p i ∈ U i
  hcenter : ∀ i, φ i ⟨p i, hpU i⟩ = (1, 0)
```

`FlatChartFamily` (in the frozen consumer body) supplies, per tube, an open chart domain
`U i`, a chart `φ i : ↥(U i) ≃ₜ ℝ × ℝ^k`, and a **closed-in-original-`M`** tube `T i` that is
exactly the half-space preimage, plus family disjointness and local finiteness of the chart
domains. `AnchoredFlatChartFamily` adds the original centers, in their own charts, normalized
to the model center `(1, 0)`.

**Why anchoring is the right normal form.** Without `p`, `FlatChartFamily`'s derived discs are
coordinate preimages of `modelDisc` and inhabiting it says nothing about the original omitted
centers (Codex's check 1). With the normalization, the derived disc of tube `i` contains
`p i` (compiled: `center_mem_tube`, `center_mem_D`), and the interior statement
`p i ∈ interior (A.toChartFamilyData.D i)` is the next lemma to prove. This ties the tube
family to the original bad set; a family of unrelated new discs would not.

**Interface to the frozen consumer.** The consumer contract is the same bridge as before:

```lean
noncomputable def AnchoredFlatChartFamily.toChartFamilyData :
    AnchoredFlatChartFamily M k ι → ChartFamilyData M k ι
-- then, in the frozen body:
--   ChartFamilyData.toProducer : TubeChartProducer M k ι
--   TubeChartProducer.toGlobalIsotopy : the p.309 push-off conclusion
--   TubeChartProducer.toHomeomorphismCompanion : the companion conclusion
```

So an anchored family feeds both conclusion forms with no interface change to the frozen
body; the anchoring constrains the discs, it does not change the consumer.

## 2. Three-way provenance (what is proved, pending, new)

**(a) Already proved (imported, frozen).**

* The p.309 consumer chain and the per-tube chart contract (`TubeChart`,
  `halfspaceCoordinateOfChart`, `TubeChart.ofChart`, interior matching and boundary collar
  automatic), the producer interfaces (`TubeChartProducer`, `ChartFamilyData`,
  `FlatChartFamily`), the end-to-end push-off isotopy and the homeomorphism companion, with
  their non-vacuity instances (`slab`/`twoSlab`/`euclidean`) — reviewed at `3f3d9628` (143
  declarations) and author-checked after (547 declarations, standard three axioms).
* DS-001's L4-a local-finiteness expansion (`exists_locallyFinite_open_superset`) and the
  chart-to-coordinate bridge.
* **This scope so far**: the anchored structure, `center_mem_tube`, `center_mem_D`,
  `center_mem_interior_D` (the original center is an **interior point** of the derived disc:
  the coordinate of the center is `(1,0)`, a small open coordinate ball around it lies in the
  model disc, and the center is in the interior of the tube, so the coordinate preimage of
  that ball is an ambient-open neighbourhood inside the disc), and the consumer bridge
  `toChartFamilyData` (compiled at the current receipt).

**(b) Pending, owned by the other workers (do not duplicate here).**

* `DS-002` (worker 2): proper, locally flat, pairwise disjoint embedded rays with the same
  prescribed starts and locally finite whole images, in the original `M`; no global
  smooth/PL atlas.  Partial progress only (finite-point avoidance in a convex chart domain).
* `DS-003` (worker 3): **delivered** `exists_locallyFinite_disjoint_open_thickenings`
  (proof `02315c86`, independently rebuilt by DS-001) — from a locally finite disjoint closed
  family, open corridors with pairwise-disjoint **closures**, locally finite, subordinate to
  prescribed neighborhoods.  Its interface to this scope is compiled:
  `exists_corridor_controlled_tube_family` and
  `tubeFamily_disjoint_and_locallyFinite_of_corridors` — any tube family chosen inside the
  corridors automatically has the disjointness and local finiteness required by
  `FlatChartFamily`.  So the disjointness/local-finiteness fields of the tube data are no
  longer a gap; the remaining geometric input is the tube **charts**.

**Concrete anchored-family instance compiled.**  `modelTwoTube_center` and
`modelTwoTube_center_interior`: the two-tube model family (chart domains the whole model) is
anchored and its center lies in the tube and in the interior of the derived disc — a concrete
non-vacuity check of the family-to-anchored bridge.

**General straightening non-vacuity compiled.**  `rayStraighteningExists_of_chart`: any
`RegularRayChart` witnesses `RayStraighteningExists` for its own ray with its range as the
corridor; and `modelBentProduce_range`: the bent-ray producer with the chart's **non-universal**
range as corridor.

**Bent-ray producer non-vacuity compiled.**  `modelBentProduce`: the conditional producer
instantiates at the model's **genuinely bent** ray with the universal corridor, yielding a tube
family — non-vacuity beyond the straight ray (the `modelBentRayStraighteningExists` witness plus
the producer instantiation).

**Iterated-stage assembly tool compiled.**  `RegularRayChart.ambientExtendList` (finite lists of
ambient homeomorphisms), `ambientExtend_ambientExtend_tube` (the iterated tube is the double
image) and `collar_subset_ambientExtendList_tube`: a collar fixed pointwise by **every**
homeomorphism of a finite list stays inside the tube of the iterated extension — the
finite-stage assembly tool for the normal-tube producer.

**Engulfing producer integrated (external file).**  In
`research/git_deepseek/DS-001-engulfing-build/CollarExtension.lean` (compiled against the
merged-farm environment), `exists_engulfing_extended_ray_chart` uses the repository's
protected-polyhedron engulfing producer to obtain an ambient homeomorphism `H` fixing a closed
collar `C ⊆ r.tube` pointwise and an extended regular ray chart `r.ambientExtend H` whose tube
still contains `C` — the relative-extension step of the normal-tube producer, compiled
(conditional on the explicit Newman hypothesis; no axiom).

**Family-level ambient transfer compiled.**  `exists_family_rechartAmbient_of_regular`:
conjugating a family of regular ray charts by **one** ambient homeomorphism gives a
`RayTubeChartFamily` whose tubes are the images of the original tubes (disjointness by
injectivity, local finiteness by the image lemma).  This closes the family-level loop for the
producer's ambient corrections: the engulfing producer's fixed-collar homeomorphism can act on a
whole tube family at once.

**Locally finite image lemma compiled.**  `LocallyFinite.image_homeomorph`: a locally finite
family of sets pushes forward under a homeomorphism (`{i | (e '' f i ∩ e '' W).Nonempty}` has the
same index set as `{i | (f i ∩ W).Nonempty}` up to the homeomorphism), the tool needed for the
family-level ambient transfer.

**Collar-preservation corollaries compiled.**  `ambientExtend_agrees_on_collar` (the extended
chart agrees with the original on a protected collar that `H` fixes) and
`collar_subset_ambientExtend_tube` (a collar inside the original tube and fixed by `H` is still
inside the extended tube) make the collar-extension interface concrete.

**Ambient chart extension compiled.**  `RegularRayChart.ambientExtend`: composing a regular ray
chart with **any** ambient homeomorphism of `M` gives another regular ray chart with the
transformed tube (`ambientExtend_tube`: the new tube is `H '' r.tube`), agreeing with the
original wherever `H` is the identity (`ambientExtend_apply_of_fixed`).  This is the outside-in
dual of `compHom`/`targetHom`; in particular the engulfing producer's fixed-collar
homeomorphism (see `research/git_deepseek/DS-001-engulfing-build/CollarExtension.lean`)
extends a chart's tube while preserving the collar.

**Family-to-anchored bridge compiled.**  `RayTubeChartFamily.toAnchoredFlatChartFamily` (given
local finiteness of the chart domains): every `RayTubeChart` carries the center data, so a tube
family is also an `AnchoredFlatChartFamily`, and the anchored center lemmas
(`RayTubeChartFamily.center_mem_tube`, `center_mem_D`, `center_mem_interior_D`) apply to any
family.

**Two-bent family compiled.**  `modelMirrorBentChart` (the reflection composed with the bent
chart: a genuinely bent chart whose tube lies in `{x₁ ≤ -1}`) and `modelTwoBentFamily`: a
two-tube family with **two genuinely bent rays** in disjoint closed tubes, plus both p. 309
conclusions (`modelTwoBent_pushoff`, `modelTwoBent_companion`).  The multi-tube path is
non-vacuous with bent rays on both tubes.

**Family re-charting compiled.**  `RayTubeChart.rechart`: composing the chart with a model
homeomorphism that preserves the closed half-space and fixes the center gives another
`RayTubeChart` with the same tube and center; `RayTubeChartFamily.rechart` does this per chart,
with the disjointness and local finiteness transferring.  This is the interface for the
producer's per-chart model-side corrections (collar/transition adjustments) while keeping the
family structure.

**Bent multi-tube instance compiled.**  `modelTwoTubeBentFamily` (for `k ≥ 1`): a two-tube
family with a **genuinely bent** ray in the first tube (the two-bend shear chart) and the
mirrored straight chart in the second (`{x₁ ≤ -1}`), with both p. 309 conclusions
(`modelTwoTubeBent_pushoff`, `modelTwoTubeBent_companion`).  So the multi-tube path is
non-vacuous with bent rays, not only straight ones.

**Multi-tube end-to-end conclusions compiled.**  `modelTwoTube_pushoff` and
`modelTwoTube_companion` instantiate **both p. 309 conclusions** for the two-tube model family,
completing the multi-tube non-vacuity check end-to-end.

**Multi-tube model family compiled.**  `modelMirrorRayTubeChart` (the reflected chart with the
opposite closed tube `{x₁ ≤ -1}`, centered at `(-2,0)`) and `modelTwoTubeFamily`: a genuine
`RayTubeChartFamily` over `Fin 2` with **two disjoint closed tubes** (`{x₁ ≥ 0}` and
`{x₁ ≤ -1}`), so the family-level path is non-vacuous with more than one tube.

**Family constructor from given charts compiled.**  `exists_rayTubeChartFamily_of_regular`: if
the geometric producer supplies a `RegularRayChart` per tube with pairwise disjoint tubes and
local finiteness, the `RayTubeChartFamily` (hence both p. 309 conclusions) follows directly.
This is the convenience API for the geometry worker; `produce_rayTubeChartFamily` remains the
version from the reserved straightening hypothesis.

**Target-side gauge compiled.**  `RegularRayChart.targetHom`: an ambient homeomorphism that
fixes the tube pointwise produces another `RegularRayChart` with the **same tube**, the same
model coordinates on the whole half-space, and the transformed ray.  This is the dual of
`compHom` (which acts on the model side) and gives the ambient gauge freedom for
collar/transition adjustments without changing the tube chart data.

**Explicit polygonal ray formula compiled.**  `RegularRayChart.shearSeqChart_ray_apply`: the ray
of the shear-sequence chart at parameter `t` is the original chart at the **explicit model point**
`(1 + t, - Σ_j max 0 (1 + t - c_j) • v_j)`.  This is the concrete axis formula the producer
reads off, combining the closed-form axis with the chart.

**Protected chart extension compiled.**  `protected_chart_extension`: if an ambient
homeomorphism `H` fixes a protected set `C` pointwise, then `H ∘ j` is again an open embedding
for any open embedding `j`, agreeing with `j` on the whole preimage `j ⁻¹' C`
(`protected_chart_extension_image` for the image).  This is the elementary consumer step of the
protected-polyhedron engulfing producer located in Codex's reuse audit.  **Cache finding (now precise)**: the
engulfing modules (`ProtectedPolyhedron`, `NewmanTheorem`) are **not built** in the pinned
differential-geometry cache, and an attempted build of its 66-module import closure (37/66
built) failed on **missing pinned-Mathlib oleans** (`Radon`, `Caratheodory`, `AbsConvex`,
`Michael`, deeper `TotallyBounded`): the pinned Mathlib is a **deliberately incomplete shared
build** (`.mathlib-shared-incomplete`). So the engulfing input is **environment-blocked**, not
merely unbuilt; see `coord/handoffs/DS-001-ENGULFING-BUILD-REPORT.md` and
`research/git_deepseek/DS-001-engulfing-build/`.

**Generic chart transfer compiled (shared interface).**  `halfHomeomorphOf` restricts any
tube-preserving ambient model homeomorphism to the closed half-space, and
`RegularRayChart.compHom`: composing a `RegularRayChart` with **any** model homeomorphism that
preserves the closed half-space gives another `RegularRayChart` with the **same tube** (and the
transformed ray).  This is the interoperability interface for a geometric correction map
supplied by another worker (e.g. Codex's corner homeomorphism): no shear-specific argument is
needed.

**Quantitative deviation bound compiled.**  `shearSeq_deviation_bound`: the transverse
displacement of the finite shear sequence is bounded by `Σ_j max 0 (x₁ - c_j) * ‖v_j‖`.  So the
polygonal transition is a **controlled perturbation** of the axis (small shears ⇒ small
deviation), quantitatively usable by the collar/transition construction.

**Preassigned-collar matching compiled.**  If every cutoff is at least `1`, the finite shear
sequence fixes the incoming collar `{x₁ ≤ 1}` pointwise (`shearSeq_fixes_collar_one`,
`shearSeq_fixes_of_le`), so the polygonal chart keeps the original center
(`shearSeqChart_center`: `F (1,0)` unchanged) and fixes the original incoming collar
pointwise (`shearSeqChart_fixes_collar`).  This is the exact-matching property for a
preassigned transition/collar: the correction acts only beyond the center.

**Bent-ray end-to-end model instance compiled.**  `modelBentRayChart` (for `k ≥ 1`): the model
chart composed with a two-bend shear sequence, a `RegularRayChart` with the **same half-space
tube** but a genuinely polygonal ray (`modelBentRayChart_tube`); the reserved hypothesis holds
for it (`modelBentRayStraighteningExists`), and the conditional producer applies end-to-end
(`modelBentRayTubeChartFamily`).  So the chain is non-vacuous for bent rays, not only straight
axes.

**Polygonal ray chart compiled.**  `RegularRayChart.shearSeqChart`: for any ambient chart and
any finite shear sequence, the composite is again a `RegularRayChart` (same open-embedding and
properness properties), whose ray is the **polygonal axis** and whose **tube is the same** as
the original (`shearSeqChart_tube`).  This is the finitely-bent locally flat ray inside a fixed
closed normal tube.  Supporting tools: `shearSeqHomeomorph` (the model homeomorphism),
`shearSeqHalfHomeomorph` (its restriction to the closed half-space), and the
continuity/injectivity/openness lemmas for the shear sequence.

**Finite shear sequence compiled (polygonal axis, any number of bends).**  `shearSeq`
composes `n` buffered shears; `shearSeq_apply` gives the closed form (first coordinate fixed,
transverse coordinate shifted by `Σ_j (max 0 (x₁ - c_j)) • v_j` — the polygonal axis formula);
`shearSeq_image_HalfSpace` preserves the closed half-space; `shearSeq_fixes_collar` fixes the
collar `{x₁ ≤ c 0}` pointwise when the first cutoff is minimal.  Kernel note: the higher-order
recursion initially compiled to `shearSeq._unsafe_rec` (rejected by the axiom audit); defining
the sequence with the safe `Nat.rec` fixes it — a real audit finding, recorded in handoff 22.

**Two-bend (polygonal) transition compiled.**  `positiveShearAtComp` composes two buffered
shears with ordered cutoffs `c₁ ≤ c₂`: the collar `{x₁ ≤ c₁}` is still fixed pointwise
(`positiveShearAtComp_fixes_le`), the closed half-space tube is preserved
(`positiveShearAtComp_image_HalfSpace`), and any ambient chart precomposed with the composite is
still an open embedding with the **same tube** while its axis becomes a two-bend polygonal
path (`positiveShearAtComp_preserves_tube`).  This is the multi-bend transition mechanism.

**Elbow transition compiled.**  `positiveShearAt_preserves_tube`: precomposing an ambient
chart `r.F` with the buffered shear keeps it an **open embedding with the same tube** (the
shear permutes the half-space), while the axis is sheared — the model-side elbow/transition:
the collar `{x₁ ≤ c}` is fixed pointwise and the outgoing axis is tilted by `-v`.  This is the
concrete transition mechanism the relative producer needs, not a generic wrapper.

**Buffered collar shear compiled.**  `positiveShearAt k c v` translates the transverse
coordinate by `-(max 0 (x₁ - c)) • v`: a homeomorphism of the model that fixes the **entire
collar `{x₁ ≤ c}` pointwise** (a positive buffer before the bend, exactly the elbow
condition), preserves the closed half-space tube, and reduces to `positiveShear` at `c = 0`.

**Shear group law compiled.**  `positiveShear_zero` (the zero shear is the identity),
`positiveShear_comp` (shears compose additively in their vector parameter) and
`positiveShear_ne_self_of_pos` (a nonzero shear moves every point of the open positive part)
make the shears a vector-parameter family: transitions can be composed and undone, the
incoming collar stays pointwise fixed, and the positive part really moves.

**Transition/collar map compiled (Codex takeover response).**  `positiveShear`: the ambient
model homeomorphism `(x₁, x₂) ↦ (x₁, x₂ - (max 0 x₁) • v)` (with `positiveShearInv`,
`positiveShearHomeomorph`), which fixes the **entire incoming negative half-space**
`{x₁ ≤ 0}` pointwise (`positiveShear_fixes_nonpos`) and preserves the closed half-space tube
(`positiveShear_image_HalfSpace`) and the negative half-space (`positiveShear_image_nonpos`).
This is the concrete transition/collar map for the ambient elbow/transition construction (the
positive-part shear that preserves an incoming negative half-space), not another generic
wrapper.

**End-to-end model instance compiled (non-vacuity of the whole chain).**  In the model case
`M = ℝ × ℝ^k`, the identity ambient chart with the axis ray is a `RegularRayChart`; the
reserved hypothesis `RayStraighteningExists` holds; the conditional producer yields a
`RayTubeChartFamily`; and both p.309 conclusions (`model_p309_pushoff`,
`model_p309_companion`) are instantiated.  So the conditional chain
(regular ray chart ⇒ straightening ⇒ family ⇒ consumers) is non-vacuous end-to-end, while the
geometric existence in the general case remains the open `RayStraighteningExists`.

**Ambient-model specialization compiled.**  `relativeFramedTubeExtension_of_model`: for
consecutive compact model pieces `K₀, A ⊆ ℝ × ℝ^k` with compact union, continuous injective
pieces agreeing on the attachment overlap and collision-free extend to one closed embedding of
`K₀ ∪ A`.  This is the form the geometric stage extension will instantiate; the previous
round's deferral is resolved.

**Compact escape ⇒ properness compiled.**  `CompactEscape F` (the half-restriction's
preimages of compact sets are bounded in the model) plus continuity gives
`IsProperMap (fun x : ↥H => F x.1)` when the target is Hausdorff and compactly coherent
(automatic for locally compact Hausdorff spaces, in particular manifolds).  This is the
alternative to assuming `IsProperMap` directly in the producer contract (GPT-6's Q4), so the
geometric producer may supply either form.

**Non-vacuity check.**  The compact pasting interface is exercised on a non-vacuous instance
(two disjoint one-point closed pieces covering a two-point compact space, with genuine
continuous injective pieces into `ℝ`), so `relativeFramedTubeExtension` is not a vacuous
schema.

**Shell closedness alternative compiled.**  `tube_closed_of_locallyFinite_shells`: for a
continuous `F : ℝ × ℝ^k → M` into a Hausdorff space, compact shells `S : ℕ → Set ↥H` covering
the half-space whose **images** are locally finite, the tube is closed in `M` (each shell image
is compact hence closed; the locally finite union is closed).  This is GPT-6's step-3
alternative to properness; note the cumulative images are nested and never locally finite, so
the annular shells are the right objects.

**Relative extension interface compiled.**  `relativeFramedTubeExtension` names GPT-6's
interface in its abstract, Lean-checkable form: closed cover `X = K₀ ∪ A` of a compact space,
continuous injective pieces agreeing on the attachment overlap and collision-free (images
meeting only along the overlap) extend to one closed embedding.  This is
`exists_closedEmbedding_paste` under the producer-plan name; the geometric correction
homeomorphism is what must supply the overlap agreement, and the ambient-model specialization
is a coercion-only wrapper for when that data is available.

**Finite assembly core compiled.**  `exists_closedEmbedding_paste`: on a closed cover
`X = A ∪ B` of a **compact** space, continuous injective pieces `f : A → M`, `g : B → M` that
agree on `A ∩ B` and whose images meet **only** along the overlap paste to a **closed
embedding** `X → M` extending both (compactness gives closedness via
`Continuous.isClosedMap`, injectivity gives the embedding).  This is GPT-6's finite-assembly
core: no homeomorphism of the pieces is needed, only the pieces, the exact overlap agreement
and the collision-free condition.

**Conditional producer and the reserved geometric gap (GPT-6's step 4).**  The geometric
frontier is now isolated as a `Prop`, `RayStraighteningExists M k ι rays C` (every prescribed
ray with its corridor admits an anchored ambient straightening whose range lies in the
corridor) — an **explicit hypothesis**, not an axiom.  `produce_rayTubeChartFamily` builds a
`RayTubeChartFamily` from the rays, the corridors (local finiteness and pairwise disjoint
closures) and that hypothesis, with every tube inside its corridor; `produce_p309_pushoff` and
`produce_p309_companion` then give both p. 309 conclusions conditionally.  The unproved
geometric implication (locally flat proper ray ⇒ anchored straightening) is exactly
`RayStraighteningExists`.

**Countable assembly compiled.**  `CoherentOpenStages` (open model stages `O n : ℝ × ℝ^k`,
open ambient stages `V n ⊆ M`, monotone covering `O`, exact-compatible homeomorphisms
`e n : O n ≃ₜ V n`) assembles to one open embedding `F : ℝ × ℝ^k → M` agreeing with each stage
(`assembleFun_eq`), via `continuous_of_continuousOn_iUnion_of_isOpen` for continuity, a common
stage for injectivity, and open-cover piecewise openness.  This is GPT-6's step 2.

**Adopted minimal contract (GPT-6 guidance).**  `RegularRayChart M k`: an open embedding
`F : ℝ × ℝ^k → M` whose restriction to the closed half-space is **proper**, plus the ray-axis
condition `F (1+t, 0) = ray t`.  From it this scope now derives: the chart domain is open; the
tube (the image of the half-space) is **closed in the original `M`** via
`IsProperMap.isClosedMap` (no relative-closedness assumption); the ambient chart and the tube
coordinate; the center is `F (1,0) = ray 0` with chart value `(1,0)`; and the conversion to
`RayTubeChart` (hence to the frozen consumer data).  This is stronger than `T ≃ₜ H` because it
supplies the ambient chart the consumer needs.

**(c) New, this scope: the exact producer interface and the local-to-global tube theorem.**

The producer target is now pinned in Lean as `RayTubeChart` (per tube: open chart domain `U`,
chart `φ : U ≃ₜ ℝ × ℝ^k` with the closed tube `T` as the half-space preimage, plus the
original center `p ∈ U` normalized to `(1,0)`) and `RayTubeChartFamily` (a family of such
charts with pairwise disjoint tubes and local finiteness).  Everything downstream is derived:
`toChartFamilyData`, `toTubeChart`, the center lemmas (`center_mem_tube`, `center_mem_D`,
`center_mem_interior_D`), and both consumers (`toGlobalIsotopy`, `toHomeomorphismCompanion`).
The disjointness and local finiteness can be supplied by DS-003's corridors via
`exists_corridor_controlled_tube_family`.  So the **remaining geometric input is exactly a
`RayTubeChartFamily`** (equivalently, the per-tube charts); the interface and the consumers are
compiled.

**The local-to-global tube theorem**

The actual new mathematics is: given the ray/corridor input (b), produce the anchored closed
normal tubes of (1) — i.e., a **controlled finite chart/tube extension and countable
compatible assembly**, with the ambient coordinates agreeing on overlaps and the whole tube
closed in the original `M`, without adding a global smooth/PL atlas.

**Reuse credit.**  The general closed-cover gluing is **not reproved**: as Codex's reuse note
(`coord/handoffs/DS-001-reuse-existing-closed-cover-gluing.md`) records, the repository already
has `Homeomorph.liftClosedCover`
(`stable435/differential-geometry/DifferentialGeometry/Topology/ClosedCover.lean`), with
forward and inverse compatibility on the overlaps.  `homeomorph_of_locallyFinite_cover_glue`
below is a **derivation** of the exact-overlap form from it: the forward compatibility is the
pairwise agreement, and the inverse compatibility is derived from the exact-overlap condition
(`φ i '' (T i ∩ T j) = R i ∩ R j`).  The two-piece statement is kept as the consumer-facing
specialization used by `exists_homeomorph_of_cap_cover`.

The **assembly tool is now compiled**: `homeomorph_of_locallyFinite_cover_glue` — for a
**locally finite closed cover** `T : ι → Set X` with charts `φ i : T i ≃ₜ R i` onto a locally
finite closed cover `R : ι → Set Y`, agreeing pairwise on the intersections and mapping each
`T i ∩ T j` **exactly onto** `R i ∩ R j`, the pasted map `X → Y` is a homeomorphism.  This is
the countable assembly step of the tube construction (the pieces are locally finite,
consecutive pieces overlap in collars, and the coordinates agree there); the two-piece version
is `homeomorph_of_closed_cover_exact_overlap`.

The **local-to-local gluing tool and its first tube application are compiled**:
`exists_homeomorph_of_cap_cover` — if `X = T₁ ∪ T₂` is a closed cover, `T₁` is charted onto the
capped half-space `{p : H | p.1 ≤ 1}` and `T₂` onto the full half-space, and the charts agree on
the overlap and map it exactly onto the capped region, then `X ≃ₜ H` (the target regions cover
`H` and meet exactly in the collar).  This is the relative tube-extension pattern.  The
underlying **local-to-local gluing tool** is `homeomorph_of_closed_cover_exact_overlap`
— if `X = T₁ ∪ T₂` and `Y = R₁ ∪ R₂` are closed covers, `f : T₁ ≃ₜ R₁`, `g : T₂ ≃ₜ R₂` agree on
`C = T₁ ∩ T₂`, and map `C` **exactly onto** `R₁ ∩ R₂`, then the pasted map `X → Y` is a
homeomorphism.  The exact-overlap condition is necessary: the naive "agree on the intersection"
version is false (two half-lines charted onto `[0, ∞)` agreeing at `0` paste to `|x|`).  The
proof uses closed-cover pasting for continuity, an injectivity argument through the overlap,
and the closed-map characterization of homeomorphisms.  This is the tool the finite
tube-extension will use; the remaining geometric content is the relative finite
tube-extension lemma, stated without assuming the final ray theorem:

```lean
-- In the half-space model (or in an ambient chart), for a proper embedded ray segment
-- γ : [0, N] → H^k that is locally the axis, and prescribed open neighborhoods W of
-- γ ([0, N]), there is a closed tube T with γ ([0, N]) ⊆ T ⊆ W and a coordinate
-- T ≃ₜ ↥(HalfSpace k) agreeing with the local charts on overlaps.
```

The countable assembly then glues the finite extensions along the ray, using properness
(the ray leaves every compact set) to keep the tube closed in `M` and the family locally
finite; the disjointness comes from the corridor step (b). This is the "controlled
gluing/exhaustion" argument Codex's check 2 asks for: a single precompact chart cannot contain
a closed noncompact half-space tube.

## 3. Honest status and next steps

* Compiled in this scope: the anchored structure, `center_mem_tube`, `center_mem_D`,
  `center_mem_interior_D` (so the original centers are interior points of the derived discs,
  Codex's check 1 satisfied at the disc level), `toChartFamilyData`, and the exact-overlap
  closed-cover gluing lemma `homeomorph_of_closed_cover_exact_overlap`, its tube
  instantiation `exists_homeomorph_of_cap_cover` (with `capRegion`), and the locally finite
  assembly `homeomorph_of_locallyFinite_cover_glue`.
* Not proved here: the relative finite tube-extension lemma; the countable compatible
  assembly; the actual 4-manifold inhabitant.
* The imported snapshot is author-checked pending independent review; this scope's new
  declarations are author-checked only until a peer checks them.
* No claim of integration acceptance, of the global tube producer, or of the original
  theorem.

## 4. Verification

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```

The environment adds the frozen `TubeAssembly.olean` from receipt `20261018T115428Z` to
`LEAN_PATH` (recorded in `coord/handoffs/DS-001-normal-tube-environment.json` with its scope
note). Official Lean 4.35.0, all owned declarations standard-three axioms, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`.
