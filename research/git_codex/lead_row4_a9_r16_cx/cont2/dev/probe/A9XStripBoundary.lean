import A9XRepairContract
import GPLRow3OutwardTube

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def stripDepth : Set ℝ := Ico 0 1

def stripSecond : Set ℂ := {z | ‖z‖ ≤ 4 / 3 ∧ z ≠ 0}

abbrev StripBoundaryModel := S1 × stripDepth × stripSecond

private def stripPoint (p : StripBoundaryModel) : row3InwardStrip := by
  have hr : 0 < 1 - (p.2.1 : ℝ) := sub_pos.mpr p.2.1.property.2
  have hv : ‖(1 - (p.2.1 : ℝ)) • (p.1 : ℂ)‖ = 1 - (p.2.1 : ℝ) := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
  exact ⟨((1 - (p.2.1 : ℝ)) • (p.1 : ℂ),p.2.2.val),by
    refine ⟨?_,p.2.2.property.1,norm_pos_iff.mp (hv.symm ▸ hr),p.2.2.property.2⟩
    rw [hv]
    linarith [p.2.1.property.1]⟩

private def stripRead (p : row3InwardStrip) : StripBoundaryModel := by
  have hr : 0 < ‖p.val.1‖ := norm_pos_iff.mpr p.property.2.2.1
  exact
    (⟨‖p.val.1‖⁻¹ • p.val.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne'])⟩,
     ⟨1 - ‖p.val.1‖,sub_nonneg.mpr p.property.1,by linarith⟩,
     ⟨p.val.2,p.property.2.1,p.property.2.2.2⟩)

/-- Closed inward depth is an actual coordinate for the relative strip.
Depth zero records the original boundary, with no outward extension. -/
def stripBoundaryHomeomorph : StripBoundaryModel ≃ₜ row3InwardStrip where
  toFun := stripPoint
  invFun := stripRead
  left_inv p := by
    have hr : 0 < 1 - (p.2.1 : ℝ) := sub_pos.mpr p.2.1.property.2
    have hnorm : ‖(1 - (p.2.1 : ℝ)) • (p.1 : ℂ)‖ = 1 - (p.2.1 : ℝ) := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) rfl)
    · change ‖(1 - (p.2.1 : ℝ)) • (p.1 : ℂ)‖⁻¹ •
        ((1 - (p.2.1 : ℝ)) • (p.1 : ℂ)) = (p.1 : ℂ)
      rw [hnorm,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    · change 1 - ‖(1 - (p.2.1 : ℝ)) • (p.1 : ℂ)‖ = (p.2.1 : ℝ)
      rw [hnorm]
      ring
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change (1 - (1 - ‖p.val.1‖)) • (‖p.val.1‖⁻¹ • p.val.1) = p.val.1
      rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.property.2.2.1),one_smul]
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul
        (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  continuous_invFun := by
    have h₁ : Continuous (fun p : row3InwardStrip => p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous (fun p : row3InwardStrip => p.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (((h₁.norm.inv₀ fun p => norm_ne_zero_iff.mpr p.property.2.2.1).smul h₁).subtype_mk _).prodMk
      (((continuous_const.sub h₁.norm).subtype_mk _).prodMk (h₂.subtype_mk _))

def residentDepthSource (Q : LevelTree) (a : PortIndex Q 1) : Set StripBoundaryModel :=
  {p | row3InwardStripMap Q a (stripBoundaryHomeomorph p) ∈
    interior (range (row3InwardStripMap Q a))}

theorem residentDepthSource_open (Q : LevelTree) (a : PortIndex Q 1) :
    IsOpen (residentDepthSource Q a) :=
  isOpen_interior.preimage ((row3InwardStripMap Q a).continuous.comp stripBoundaryHomeomorph.continuous)

/-- A relative chart in the actual complement at the resident part of the
original strip. Its first radial coordinate has the boundary value zero. -/
def residentDepthChart (Q : LevelTree) (a : PortIndex Q 1) :
    residentDepthSource Q a ≃ₜ (interior (range (row3InwardStripMap Q a)) : Set (Complement Q)) :=
  (stripBoundaryHomeomorph.subtype (fun _ => Iff.rfl)).trans (row3ResidentChart Q a)

def markedDepthPoint (u w : S1) : StripBoundaryModel :=
  (u,⟨0,by norm_num [stripDepth]⟩,
    ⟨(w : ℂ),by rw [mem_sphere_zero_iff_norm.mp w.property]; norm_num,
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.property]; exact one_ne_zero)⟩)

theorem residentDepthChart_exists_at_mark (Q : LevelTree) (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1, markedDepthPoint u w ∈ residentDepthSource Q a := by
  obtain ⟨u,hu⟩ := row3Rim_exists_resident Q a w
  refine ⟨u,?_⟩
  have he : stripBoundaryHomeomorph (markedDepthPoint u w) = row3StripTorusPoint u w := by
    apply Subtype.ext
    change (((1 - (0 : ℝ)) • (u : ℂ)),(w : ℂ)) = ((u : ℂ),(w : ℂ))
    simp
  change row3InwardStripMap Q a (stripBoundaryHomeomorph (markedDepthPoint u w)) ∈
    interior (range (row3InwardStripMap Q a))
  rwa [he]

end Poincare4D.A9X
