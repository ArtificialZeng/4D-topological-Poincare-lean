import GPLCompressionSource

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34

def capDisk : Set ℂ := ball 0 1

def capHeight (b : Bool) : unitInterval := if b then 1 else 0

def capPoint (b : Bool) (z : capDisk) : CylinderSphere :=
  ⟨(⟨z.val, ball_subset_closedBall z.property⟩,capHeight b),
    Or.inr (by cases b <;> simp [capHeight])⟩

private theorem capPoint_embedding (b : Bool) : IsEmbedding (capPoint b) := by
  let h : UnitDisk × unitInterval → ℂ × unitInterval :=
    Prod.map Subtype.val id
  have he : IsEmbedding h := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hf : Continuous (capPoint b) :=
    ((continuous_subtype_val.subtype_mk _).prodMk continuous_const).subtype_mk _
  exact IsEmbedding.of_comp hf (he.continuous.comp continuous_subtype_val)
    ((isEmbedding_prodMkLeft (capHeight b)).comp IsEmbedding.subtypeVal)

private theorem capPoint_open (b : Bool) : IsOpen (range (capPoint b)) := by
  let R : CylinderSphere → ℝ := fun p => ‖(p.val.1 : ℂ)‖
  let H : CylinderSphere → ℝ := fun p => (p.val.2 : ℝ)
  let J : Set ℝ := if b then Ioi 0 else Iio 1
  have hR : Continuous R := (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
  have hH : Continuous H := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hJ : IsOpen J := by
    cases b
    · exact isOpen_Iio
    · exact isOpen_Ioi
  suffices range (capPoint b) = R ⁻¹' Iio 1 ∩ H ⁻¹' J by
    rw [this]
    exact (isOpen_Iio.preimage hR).inter (hJ.preimage hH)
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨mem_ball_zero_iff.mp z.property,?_⟩
    change (capHeight b : ℝ) ∈ J
    cases b <;> norm_num [capHeight,J]
  · rintro ⟨hr,hh⟩
    have hr' : ‖(p.val.1 : ℂ)‖ < 1 := hr
    have hp := p.property.resolve_left hr'.ne
    have hz : (p.val.1 : ℂ) ∈ capDisk := mem_ball_zero_iff.mpr hr'
    refine ⟨⟨_,hz⟩,Subtype.ext (Prod.ext (Subtype.ext rfl) ?_)⟩
    change capHeight b = p.val.2
    change (p.val.2 : ℝ) ∈ J at hh
    cases b
    · rcases hp with hp | hp
      · exact hp.symm
      · simp [J,hp] at hh
    · rcases hp with hp | hp
      · simp [J,hp] at hh
      · exact hp.symm

private def diskOrigin : capDisk := ⟨0,mem_ball_self one_pos⟩

def capCartesian (b : Bool) : OpenPartialHomeomorph ℂ CylinderSphere := by
  let U : TopologicalSpace.Opens ℂ := ⟨capDisk,isOpen_ball⟩
  letI : Nonempty U := ⟨diskOrigin⟩
  let em : IsOpenEmbedding (capPoint b) := ⟨capPoint_embedding b,capPoint_open b⟩
  exact (U.openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
    (em.toOpenPartialHomeomorph (capPoint b))

theorem capCartesian_source (b : Bool) : (capCartesian b).source = capDisk := by
  ext z
  simp [capCartesian]
  rfl

theorem capCartesian_apply (b : Bool) (z : capDisk) : capCartesian b z.val = capPoint b z := by
  let U : TopologicalSpace.Opens ℂ := ⟨capDisk,isOpen_ball⟩
  have hleft := (U.openPartialHomeomorphSubtypeCoe ⟨diskOrigin⟩).left_inv
    (show (z : U) ∈ (U.openPartialHomeomorphSubtypeCoe ⟨diskOrigin⟩).source by simp)
  change (U.openPartialHomeomorphSubtypeCoe ⟨diskOrigin⟩).symm z.val = z at hleft
  change capPoint b ((U.openPartialHomeomorphSubtypeCoe ⟨diskOrigin⟩).symm z.val) = _
  rw [hleft]

end Poincare4D.A9X
