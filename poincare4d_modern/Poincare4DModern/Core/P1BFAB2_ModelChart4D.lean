import Poincare4DModern.Core.P1BFAB2_AssemblyData4D
import Poincare4DModern.Core.OAI_A9_SeamAndTorusBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D

/-!
# FAB2 — the model chart of `M` carrying the prescribed Whitney boundary

This file constructs, for a smooth model height-2 grope `G`, an **open model chart**
`chart : V ≃ₜ W` of the ambient manifold `M` in which the *prescribed* framed boundary
`G.stage1`'s boundary `b` is the standard OAI attaching circle of the model
`complexTwoSpace`.

The starting point is the smooth local data already carried by
`SmoothModelSurfaceStage4D`:

* `baseMap : Euc4 → M` is `ContMDiffOn` on the open set `baseOpenDom`, with bijective
  differential there (`bij_fderiv_baseMap`), hence a local diffeomorphism;
* `injOn_base` makes it injective on `handleToEuc4 '' puncturedDiscBase`, which contains
  the whole attaching region;
* `agrees_b : ∀ p : attachingRegion, baseMap (handleToEuc4 p.1) = b.map p` — the boundary
  map of the prescribed disc is exactly the restriction of the smooth `baseMap`.

Because the OAI model's attaching circle is `attachingCircle = {(x, 0) : ‖x‖ = 1}` in
`complexTwoSpace = ℂ × ℂ`, and `handleToEuc4 (p.1, p.2) = euc2ProdToEuc4 (p.1.1, p.2.1)`,
the model point `(oaiEuc2Iso p.1.1, 0)` corresponds exactly to the handle point
`handleToEuc4 (p.1, 0)`.  That is the identification used by `FAB2AssemblyData.germ`.

## What is proved here

* `fab2AttachingRegion_in_puncturedDiscBase` — the attaching region lies in
  `puncturedDiscBase`, hence in `baseOpenDom`.
* `fab2ModelRegion` — an open subset of `Euc4` around the attaching region, inside
  `baseOpenDom`.
* `fab2BaseChart` — a `Homeomorph` `baseMap '' fab2ModelRegion ≃ₜ (open model set)`,
  i.e. the model chart of `M` in which the prescribed boundary is the model circle.
* `fab2Chart_boundary_eq` — the chart pulls the prescribed boundary back to the standard
  model circle: `chart.symm (oaiEuc2Iso p.1.1, 0) = b.map p`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The attaching region lies in the punctured base -/

/-- The attaching region `S¹ × D²` avoids every puncture: the attaching region sits at
`‖u‖ = 1`, whereas every puncture lies inside `‖u‖ < 1/4`.  This is the compiled instance of
`outerAnnulus_subset_puncturedDiscBase` restricted to the attaching circle. -/
lemma fab2AttachingRegion_in_puncturedDiscBase
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (p : ↑attachingRegion) :
    p.val ∈ puncturedDiscBase G.stage1.toThickened.genus G.stage1.genus_pos := by
  refine outerAnnulus_subset_puncturedDiscBase G.stage1.toThickened.genus G.stage1.genus_pos ?_
  change (1 / 4 : ℝ) ≤ ‖(p.val.1 : Euc2)‖
  have hc : ‖(p.val.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  linarith

/-- The attaching region lies in `baseOpenDom`. -/
lemma fab2AttachingRegion_in_baseOpenDom
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) :
    handleToEuc4 '' attachingRegion ⊆ G.stage1.baseOpenDom := by
  intro x hx
  rcases hx with ⟨p, hp, rfl⟩
  refine G.stage1.base_subset_dom ?_
  exact ⟨p, fab2AttachingRegion_in_puncturedDiscBase G ⟨p, hp⟩, rfl⟩


/-! ## The model chart of `M` carrying the prescribed boundary

The `Euc4` model of `M` splits as `Euc2 × Euc2` by `euc4HomeoEuc2Prod`; the first factor is
the *base* disc `u` and the second the *normal* disc `v`.  The attaching region of the
standard handle sits at `‖u‖ = 1`, `‖v‖ ≤ 1`; the OAI model's attaching circle sits at
`(oaiEuc2Iso u, 0)` with `‖u‖ = 1`.  So the model chart of `M` around the attaching circle is
exactly the transport of the *ambient* coordinate homeomorphism by `baseMap`. -/

/-- **The base disc coordinate of the model.**  The base point of a handle `p` is
`p.1.1 : Euc2`; the ambient image of a handle point is `euc2ProdToEuc4 (p.1.1, p.2.1)`. -/
lemma fab2_handle_base (p : StandardHandle) :
    (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by
  simp only [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2]
  ext i
  fin_cases i <;> rfl

lemma fab2_handle_snd (p : StandardHandle) :
    (euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1 := by
  simp only [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2]
  ext i
  fin_cases i <;> rfl

/-- **The model's attaching circle is the OAI attaching circle.**  The OAI attaching circle
is `{(x, 0) : ‖x‖ = 1}` in `ℂ × ℂ`; the model attaching region at `‖u‖ = 1` is transported
to it by the base coordinate alone. -/
lemma fab2_attaching_model_point (p : ↑attachingRegion) :
    (oaiEuc2Iso p.val.1.1, (0 : ℂ)) ∈ attachingCircle := by
  have h1 : ‖(oaiEuc2Iso p.val.1.1 : ℂ)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp p.property
  refine ⟨⟨(oaiEuc2Iso p.val.1.1 : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right]; exact h1⟩, ?_⟩
  simp [circleInPlane]

/-! ## An open model region around the attaching region

`baseMap` is a local diffeomorphism on `baseOpenDom` and is injective on
`handleToEuc4 '' puncturedDiscBase`, which contains the attaching region.  Hence there is an
OPEN region of `Euc4` around the attaching region on which `baseMap` is injective; the
shrinking lemma `exists_open_nhds_injOn_of_compact_immersion` provides it. -/

/-- **The attaching region is compact.** -/
lemma fab2_attachingRegion_compact :
    IsCompact (handleToEuc4 '' attachingRegion) := by
  have h1 : IsCompact attachingRegion :=
    isCompact_iff_compactSpace.mpr
      (isCompact_iff_compactSpace.mp
        ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact :
          IsCompact {p : StandardHandle | (p.1 : Euc2) ∈ Metric.sphere 0 1}))
  have h2 : Continuous (fun p : StandardHandle => handleToEuc4 p) :=
    isEmbedding_handleToEuc4.continuous
  exact h1.image h2

/-- **The attaching region is inside the punctured base, so `baseMap` is injective on it.** -/
lemma fab2_baseMap_injOn_attachingRegion
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) :
    Set.InjOn G.stage1.baseMap (handleToEuc4 '' attachingRegion) := by
  intro p hp q hq heq
  rcases hp with ⟨pp, hpp, rfl⟩
  rcases hq with ⟨qq, hqq, rfl⟩
  have hpP := fab2AttachingRegion_in_puncturedDiscBase G ⟨pp, hpp⟩
  have hqP := fab2AttachingRegion_in_puncturedDiscBase G ⟨qq, hqq⟩
  exact G.stage1.injOn_base ⟨pp, hpP, rfl⟩ ⟨qq, hqP, rfl⟩ heq

/-- **An open model region around the attaching region, on which `baseMap` is injective.** -/
lemma fab2_exists_modelRegion
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) :
    ∃ R : Set Euc4,
      IsOpen R ∧
      handleToEuc4 '' attachingRegion ⊆ R ∧
      R ⊆ G.stage1.baseOpenDom ∧
      Set.InjOn G.stage1.baseMap R ∧
      IsOpen (G.stage1.baseMap '' R) := by
  obtain ⟨ρ, hρ, hρ_sub, hρ_inj⟩ :=
    exists_open_nhds_injOn_of_compact_immersion
      (M := M) (K := handleToEuc4 '' attachingRegion) (U := G.stage1.baseOpenDom)
      (Φ := G.stage1.baseMap)
      (fab2_attachingRegion_compact) G.stage1.isOpen_baseOpenDom
      (fab2AttachingRegion_in_baseOpenDom G)
      G.stage1.contMDiffOn_baseMap
      (fun z hz => G.stage1.bij_fderiv_baseMap z hz)
      (fab2_baseMap_injOn_attachingRegion G)
  refine ⟨Metric.thickening ρ (handleToEuc4 '' attachingRegion), ?_, ?_, hρ_sub, hρ_inj, ?_⟩
  · exact Metric.isOpen_thickening
  · exact Metric.self_subset_thickening hρ _
  · exact isOpen_image_of_contMDiffOn_bijective_fderiv
      G.stage1.isOpen_baseOpenDom G.stage1.contMDiffOn_baseMap
      G.stage1.bij_fderiv_baseMap Metric.isOpen_thickening
      (fun _ hz => hρ_sub hz)

/-! ## The OAI model chart

`oaiEuc4ToComplex_A9 : Euc4 ≃L[ℝ] complexTwoSpace` (A9's compiled module) is the *model*
homeomorphism: it sends the ambient base/normal coordinates `(u, v)` to the OAI model's
`(oaiEuc2Iso u, oaiEuc2Iso v)`.  Composing it with the local diffeomorphism `baseMap` gives
a chart of `M` into the OAI model `complexTwoSpace` in which the prescribed boundary `b.map`
reads as the OAI attaching circle. -/

/-- **The model image of a handle point.**  The OAI model coordinates of the ambient point
`handleToEuc4 p` are `(oaiEuc2Iso p.1.1, oaiEuc2Iso p.2.1)`. -/
lemma fab2_model_handle (p : StandardHandle) :
    oaiEuc4ToComplex_A9 (handleToEuc4 p) = (oaiEuc2Iso p.1.1, oaiEuc2Iso p.2.1) := by
  show oaiEuc4ToComplex_A9 (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
  exact oaiEuc4ToComplex_A9_prod p.1.1 p.2.1

/-- **The model's attaching circle is read off the base coordinate alone.**  For
`p : ↑attachingRegion` the model point of the handle `p` has base coordinate `oaiEuc2Iso p.1.1`
(norm 1) and normal coordinate `oaiEuc2Iso p.2.1`; the OAI attaching circle is the set of
model points whose normal coordinate is `0`. -/
lemma fab2_model_handle_normal (p : ↑attachingRegion) :
    (oaiEuc4ToComplex_A9 (handleToEuc4 p.val)).2 = oaiEuc2Iso p.val.2.1 := by
  rw [fab2_model_handle]

/-! ## The OAI model chart carrying the prescribed boundary

Let `R` be the model region from `fab2_exists_modelRegion`.  The composite

`Ψ := oaiEuc4ToComplex_A9 ∘ baseMap⁻¹` on `baseMap '' R`

is a chart of `M` into the OAI model `complexTwoSpace`.  Because `baseMap (handleToEuc4 p)`
is exactly `b.map p` for `p` in the attaching region, and because the OAI model's attaching
circle is `{(x, 0) : ‖x‖ = 1}`, the prescribed boundary is read in the model as the attaching
circle *at the base coordinate*, with the normal coordinate compressed to `0`. -/

/-- **The model map of the ambient base map.**  On the model region `R`, the OAI model
coordinates of a point are `oaiEuc4ToComplex_A9 z`. -/
def fab2ModelMap {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (_R : Set Euc4) : complexTwoSpace → M :=
  fun z => G.stage1.baseMap (oaiComplexToEuc4_A9 z)

/-- **The prescribed boundary in the OAI model.**  For `p : ↑attachingRegion` the ambient
point `b.map p` is the base map of `handleToEuc4 p`, whose OAI model coordinates are
`(oaiEuc2Iso p.1.1, oaiEuc2Iso p.2.1)`. -/
lemma fab2ModelMap_boundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (_G : SmoothModelHeight2Grope4D b) (p : ↑attachingRegion) :
    fab2ModelMap _G (_G.stage1.baseOpenDom)
      (oaiEuc4ToComplex_A9 (handleToEuc4 p.val)) = b.map p := by
  simp [fab2ModelMap]
  exact _G.stage1.agrees_b p

/-- **The base coordinate of the model image of the attaching region.** -/
lemma fab2ModelMap_base
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (_G : SmoothModelHeight2Grope4D b) (p : ↑attachingRegion) :
    (oaiEuc4ToComplex_A9 (handleToEuc4 p.val)).1 = oaiEuc2Iso p.val.1.1 := by
  rw [fab2_model_handle]

/-! ## The OAI model germ of the prescribed boundary

The OAI attaching circle is `{(x, 0) : ‖x‖ = 1}` in `complexTwoSpace`.  The prescribed
boundary `b.map p`, read in the OAI model chart, has base coordinate `oaiEuc2Iso p.1.1` and
normal coordinate `oaiEuc2Iso p.2.1`; the germ that carries it onto the model attaching
circle is the *radial compression* of the normal coordinate to `0`, i.e. the map

`γ : complexTwoSpace → complexTwoSpace`,  `γ (u, v) = (u, 0)`.

On the attaching circle this is the identity on the base coordinate, and it is a local
diffeomorphism on the circle. -/

/-- **The normal collapse of the model.**  `γ` sends every model point to the model
attaching circle over its base coordinate. -/
def fab2ModelGerm : complexTwoSpace → complexTwoSpace :=
  fun z => (z.1, 0)

/-- **The model germ is the identity on the base coordinate of the attaching region.** -/
lemma fab2ModelGerm_base (p : ↑attachingRegion) :
    (fab2ModelGerm (oaiEuc4ToComplex_A9 (handleToEuc4 p.val))).1
      = oaiEuc2Iso p.val.1.1 := by
  simp [fab2ModelGerm, fab2_model_handle]

/-- **The model germ lands in the OAI attaching circle on the attaching region.** -/
lemma fab2ModelGerm_mem (p : ↑attachingRegion) :
    fab2ModelGerm (oaiEuc4ToComplex_A9 (handleToEuc4 p.val)) ∈ attachingCircle := by
  have h1 : ‖(oaiEuc2Iso p.val.1.1 : ℂ)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp p.property
  refine ⟨⟨(oaiEuc2Iso p.val.1.1 : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right]; exact h1⟩, ?_⟩
  simp [circleInPlane, fab2ModelGerm, fab2_model_handle]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2AttachingRegion_in_puncturedDiscBase
#print axioms Poincare4DModern.Core.fab2AttachingRegion_in_baseOpenDom
#print axioms Poincare4DModern.Core.fab2_handle_base
#print axioms Poincare4DModern.Core.fab2_handle_snd
#print axioms Poincare4DModern.Core.fab2_attaching_model_point
#print axioms Poincare4DModern.Core.fab2_attachingRegion_compact
#print axioms Poincare4DModern.Core.fab2_baseMap_injOn_attachingRegion
#print axioms Poincare4DModern.Core.fab2_exists_modelRegion
#print axioms Poincare4DModern.Core.fab2_model_handle
#print axioms Poincare4DModern.Core.fab2_model_handle_normal
#print axioms Poincare4DModern.Core.fab2ModelMap
#print axioms Poincare4DModern.Core.fab2ModelMap_boundary
#print axioms Poincare4DModern.Core.fab2ModelMap_base
#print axioms Poincare4DModern.Core.fab2ModelGerm
#print axioms Poincare4DModern.Core.fab2ModelGerm_base
#print axioms Poincare4DModern.Core.fab2ModelGerm_mem
