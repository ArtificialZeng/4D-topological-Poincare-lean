import Poincare4D.FlatCellPreimage
import Poincare4D.CellBoundaryExtension

/-!
Construct the actual inverse-image-cell map used in local replacement.
The source cell is recognized by the proved flat-boundary Schoenflies theorem;
the target cell comes from regularity of its whole base cell. The prescribed
boundary map is lifted from the actual stretching map and then extended by
the proved radial Alexander extension. No cell-map existence is assumed.
-/

noncomputable section

namespace Poincare4D.FlatReplacementCellMap

open Set Metric Topology
open DifferentialGeometry.Topology CellBoundaryExtension FlatCellPreimage

/-- A specified closed embedding onto a set gives its actual parameterization. -/
def closedCellCoordinates {X : Type*} [TopologicalSpace X]
    (e : Disk 4 → X) (he : IsClosedEmbedding e) {D : Set X} (hD : range e = D) :
    Disk 4 ≃ₜ D :=
  he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hD)

@[simp] theorem closedCellCoordinates_apply {X : Type*} [TopologicalSpace X]
    (e : Disk 4 → X) (he : IsClosedEmbedding e) {D : Set X} (hD : range e = D)
    (v : Disk 4) : (closedCellCoordinates e he hD v : X) = e v := rfl

/-- The coordinate sphere is precisely the specified inverse-image boundary,
when the actual parameterization has that boundary image. -/
theorem coordinateBoundary_iff_of_image
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (r : X → Z) {B C : Set Z} (e : Disk 4 ≃ₜ {x : X // r x ∈ B})
    (hboundary : (fun v => (e v).1) '' diskSphere 4 = r ⁻¹' C)
    (x : {x : X // r x ∈ B}) :
    x ∈ coordinateBoundary e ↔ r x.1 ∈ C := by
  constructor
  · intro hx
    change x.1 ∈ r ⁻¹' C
    rw [← hboundary]
    refine ⟨e.symm x, ?_, ?_⟩
    · exact mem_diskSphere.mpr hx
    · exact congrArg Subtype.val (e.apply_symm_apply x)
  · intro hx
    have hx' : x.1 ∈ (fun v => (e v).1) '' diskSphere 4 := hboundary ▸ hx
    obtain ⟨v, hv, heq⟩ := hx'
    have heqx : e v = x := Subtype.ext heq
    change ‖(e.symm x : EuclideanSpace ℝ (Fin 4))‖ = 1
    rw [← heqx, e.symm_apply_apply]
    exact mem_diskSphere.mp hv

/-- Flatten the actual coordinate boundary to the base-boundary preimage. -/
def coordinateBoundaryPreimage
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (r : X → Z) {B C : Set Z} (hCB : C ⊆ B)
    (e : Disk 4 ≃ₜ {x : X // r x ∈ B})
    (hboundary : ∀ x, x ∈ coordinateBoundary e ↔ r x.1 ∈ C) :
    coordinateBoundary e ≃ₜ {x : X // r x ∈ C} where
  toFun x := ⟨x.1.1, (hboundary x.1).mp x.2⟩
  invFun x := ⟨⟨x.1, hCB x.2⟩, (hboundary _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The stretching map restricts to an actual inverse homeomorphism of the
two parameterized boundary spheres. -/
def inverseImageBoundary {Z : Type*} [TopologicalSpace Z] (i : Z ≃ₜ Z)
    (C : Set Z) : (i '' C) ≃ₜ C := (i.image C).symm

/-- The complete cell map and the exact inverse boundary identity needed in
`LocalReplacement`. Its only geometric inputs are an actual flat base chart,
an actual stretching homeomorphism, and the displayed regularity conditions. -/
theorem exists_localReplacement_map_of_flat_geometry
    {X Y Z : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (r : X → Z) (s : Y → Z) (hr : Continuous r) (hs : Continuous s)
    (hrsurj : Function.Surjective r) (hssurj : Function.Surjective s)
    {φ : EuclideanSpace ℝ (Fin 4) → Z} (hφ : IsOpenEmbedding φ)
    (i : Z ≃ₜ Z)
    (hsregular : Disjoint (φ '' closedBall 0 1) (SingularValues s))
    (hrboundary : Disjoint (i '' (φ '' sphere 0 1)) (closure (SingularValues r))) :
    ∃ j : {x : X // r x ∈ i '' (φ '' closedBall 0 1)} ≃ₜ
        {y : Y // s y ∈ φ '' closedBall 0 1},
      ∀ y : {y : Y // s y ∈ φ '' closedBall 0 1},
        s y.1 ∉ interior (φ '' closedBall 0 1) → r (j.symm y).1 = i (s y.1) := by
  let B : Set Z := φ '' closedBall 0 1
  let C : Set Z := φ '' sphere 0 1
  let B' : Set Z := i '' B
  let C' : Set Z := i '' C
  have hCB : C ⊆ B := image_mono sphere_subset_closedBall
  have hC'B' : C' ⊆ B' := image_mono hCB
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have hC : IsClosed C := ((isCompact_sphere _ _).image hφ.continuous).isClosed
  have hC' : IsClosed C' := i.isClosedMap _ hC
  let φ' : EuclideanSpace ℝ (Fin 4) → Z := i ∘ φ
  have hφ' : IsOpenEmbedding φ' := i.isOpenEmbedding.comp hφ
  have hφ'ball : φ' '' closedBall 0 1 = B' := (image_image i φ _).symm
  have hφ'sphere : φ' '' sphere 0 1 = C' := (image_image i φ _).symm
  have hrboundary' : Disjoint (φ' '' sphere 0 1) (closure (SingularValues r)) := by
    rw [hφ'sphere]
    exact hrboundary
  obtain ⟨ec, hec, hecrange, hecboundary⟩ :=
    exists_four_disk_preimage_of_regular_flat_boundary eX r hr hrsurj hφ' hrboundary'
  rw [hφ'ball] at hecrange
  rw [hφ'sphere] at hecboundary
  let eC : Disk 4 ≃ₜ {x : X // r x ∈ B'} := closedCellCoordinates ec hec hecrange
  have hsourceboundary : ∀ x, x ∈ coordinateBoundary eC ↔ r x.1 ∈ C' := by
    apply coordinateBoundary_iff_of_image
    exact hecboundary
  obtain ⟨es, hes⟩ :=
    exists_homeomorph_preimage_of_regular_closed_set hs hssurj hB hsregular
  let eB : Disk 4 ≃ₜ B := hφ.isEmbedding.homeomorphImage (closedBall 0 1)
  let eD : Disk 4 ≃ₜ {y : Y // s y ∈ B} := eB.trans es.symm
  have heD (v : Disk 4) : s (eD v).1 = φ v := by
    change s (es.symm (eB v)).1 = (eB v).1
    have h := hes (es.symm (eB v))
    simpa only [Homeomorph.apply_symm_apply] using h.symm
  have htargetboundary : ∀ y, y ∈ coordinateBoundary eD ↔ s y.1 ∈ C := by
    intro y
    have hvalue : s y.1 = φ (eD.symm y) := by
      simpa only [eD.apply_symm_apply] using heD (eD.symm y)
    constructor
    · intro hy
      exact ⟨eD.symm y, mem_sphere_zero_iff_norm.mpr hy, hvalue.symm⟩
    · rintro ⟨v, hv, hvs⟩
      have heq : (eD.symm y : EuclideanSpace ℝ (Fin 4)) = v :=
        hφ.injective (hvalue.symm.trans hvs.symm)
      change ‖(eD.symm y : EuclideanSpace ℝ (Fin 4))‖ = 1
      rw [heq]
      exact mem_sphere_zero_iff_norm.mp hv
  have hCr : Disjoint C' (SingularValues r) := hrboundary.mono_right subset_closure
  have hCs : Disjoint C (SingularValues s) := hsregular.mono_left hCB
  obtain ⟨g0, -, hg0⟩ := exists_homeomorph_between_regular_preimages
    hr hs hrsurj hssurj hC' hC hCr hCs (inverseImageBoundary i C)
  let fc := coordinateBoundaryPreimage r hC'B' eC hsourceboundary
  let fd := coordinateBoundaryPreimage s hCB eD htargetboundary
  let g : coordinateBoundary eC ≃ₜ coordinateBoundary eD := (fc.trans g0).trans fd.symm
  have hgedge : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      y ∈ coordinateBoundary eD := by
    intro y hy
    apply (htargetboundary y).mpr
    obtain ⟨v, hv, hvs⟩ := y.2
    have hvnot : v ∉ ball 0 1 := by
      intro hvball
      apply hy
      have hball : φ '' ball 0 1 ⊆ interior B :=
        interior_maximal (image_mono ball_subset_closedBall) (hφ.isOpenMap _ isOpen_ball)
      exact hball ⟨v, hvball, hvs⟩
    have hvnorm : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv)
      (not_lt.mp (fun h => hvnot (mem_ball_zero_iff.mpr h)))
    exact ⟨v, mem_sphere_zero_iff_norm.mpr hvnorm, hvs⟩
  have hgbase : ∀ y : coordinateBoundary eD, r (g.symm y).1.1 = i (s y.1.1) := by
    intro y
    have h := hg0 (fd y)
    change r (g0.symm (fd y)).1 = _
    change r (g0.symm (fd y)).1 = i (s (fd y).1) at h
    exact h
  obtain ⟨j, -, hj⟩ := exists_localReplacement_cell_homeomorph
    r s B B' i eC eD g hgedge hgbase
  exact ⟨j, hj⟩

end Poincare4D.FlatReplacementCellMap
