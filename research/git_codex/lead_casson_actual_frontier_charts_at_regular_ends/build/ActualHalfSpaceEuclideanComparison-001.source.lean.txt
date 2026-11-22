import ActualOffLimitIntrinsicBoundary
import Poincare4D.HalfSpaceBoundaryRestriction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology TopologicalSpace Function
open scoped Manifold
open HalfSpaceCollar (H4)
open StandardKirbyReference (E4 realCoordinates)

private def positiveHalfSpace : Set H4 := {u | 0 < u.val 0}

private theorem open_positiveHalfSpace : IsOpen positiveHalfSpace :=
  isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val)

private def positiveAmbient (u : positiveHalfSpace) : E4 := u.val.val

private theorem positiveAmbient_openEmbedding : IsOpenEmbedding positiveAmbient := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  have hr : range positiveAmbient = {x : E4 | 0 < x 0} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro hx
      exact ⟨⟨⟨x,(show 0 < x 0 from hx).le⟩,hx⟩,rfl⟩
  rw [hr]
  exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous

/-- The Euclidean part of any actual open half-space chart consists
exactly of its strictly positive normal coordinates. -/
theorem euclideanChart_iff_positive {Y : Type*} [TopologicalSpace Y]
    (c : OpenPartialHomeomorph H4 Y) {y : Y} (hy : y ∈ c.target) :
    (∃ d : OpenPartialHomeomorph (ℂ × ℂ) Y, y ∈ d.target) ↔ 0 < (c.symm y).val 0 := by
  constructor
  · rintro ⟨d,hd⟩
    let X := {u : d.target | u.val ∈ c.target}
    let k : X → d.target := Subtype.val
    have hk : IsOpenEmbedding k :=
      (c.open_target.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    let f : X → ℂ × ℂ := Subtype.val ∘ d.symm.toHomeomorphSourceTarget ∘ k
    have hf : IsOpenEmbedding f :=
      (d.open_source.isOpenEmbedding_subtypeVal.comp d.symm.toHomeomorphSourceTarget.isOpenEmbedding).comp hk
    let l : X → c.target := fun z => ⟨z.val.val,z.property⟩
    have hl : IsEmbedding l := by
      apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      change IsEmbedding ((Subtype.val : d.target → Y) ∘ k)
      exact IsEmbedding.subtypeVal.comp hk.isEmbedding
    let v : X → E4 := Subtype.val ∘ (Subtype.val : c.source → H4) ∘
      c.symm.toHomeomorphSourceTarget ∘ l
    have hv : IsEmbedding v :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp
        (c.symm.toHomeomorphSourceTarget.isEmbedding.comp hl)
    let z : X := ⟨⟨y,hd⟩,hy⟩
    let g : X → ℂ × ℂ := realCoordinates.symm ∘ v
    have hg : IsEmbedding g := realCoordinates.symm.isEmbedding.comp hv
    have hi : g z ∈ interior (range g) :=
      ActualSignedRamifiedDesignBridge.mem_interior_range_transfer hf.isEmbedding hg
        (hf.isOpen_range.interior_eq.symm ▸ mem_range_self z)
    change realCoordinates.symm (v z) ∈ interior (range (realCoordinates.symm ∘ v)) at hi
    rw [range_comp, ← realCoordinates.symm.image_interior] at hi
    have hi' := realCoordinates.symm.injective.mem_set_image.mp hi
    have hsub : range v ⊆ range (𝓡∂ 4) := by
      rintro _ ⟨w,rfl⟩
      exact ⟨(c.symm.toHomeomorphSourceTarget (l w)).val,rfl⟩
    have h := interior_mono hsub hi'
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  · intro hp
    let u : positiveHalfSpace := ⟨c.symm y,hp⟩
    let : Nonempty positiveHalfSpace := ⟨u⟩
    let f : positiveHalfSpace → ℂ × ℂ := realCoordinates.symm ∘ positiveAmbient
    have hf : IsOpenEmbedding f := realCoordinates.symm.isOpenEmbedding.comp positiveAmbient_openEmbedding
    let g : positiveHalfSpace → H4 := Subtype.val
    have hg : IsOpenEmbedding g := open_positiveHalfSpace.isOpenEmbedding_subtypeVal
    let p := (hf.toOpenPartialHomeomorph f).symm.trans (hg.toOpenPartialHomeomorph g)
    have hs : f u ∈ p.source := by
      simp [p, IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    have he : (hf.toOpenPartialHomeomorph f).symm (f u) = u :=
      (hf.toOpenPartialHomeomorph f).left_inv (by simp [IsOpenEmbedding.toOpenPartialHomeomorph_source])
    have hpu : p (f u) = c.symm y := by
      change g ((hf.toOpenPartialHomeomorph f).symm (f u)) = c.symm y
      rw [he]
    have hc : f u ∈ (p.trans c).source := by
      refine ⟨hs, ?_⟩
      change p (f u) ∈ c.source
      rw [hpu]
      exact c.map_target hy
    have ht := (p.trans c).map_source hc
    change c (p (f u)) ∈ (p.trans c).target at ht
    rw [hpu,c.right_inv hy] at ht
    exact ⟨p.trans c,ht⟩

end Poincare4D.ActualFrontier
