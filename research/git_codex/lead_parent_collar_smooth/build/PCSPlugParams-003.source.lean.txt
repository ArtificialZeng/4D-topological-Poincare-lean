import RevPCPlugR2
import PCSSmooth

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.ParentCollarLead
open SmoothStageLead (H4 parentPiece phaseWindow seamModel)

 def parentQ (u : H4) : ℂ × ℂ := (⟨u.val 1,-u.val 0⟩,⟨u.val 2,u.val 3⟩)
 def parentTarget (δ ε τ : ℝ) : Set H4 :=
  {u | u.val 0 < ε ∧ ‖(parentQ u).2‖ < δ + ε ∧
    (0 < u.val 0 ∨ δ < ‖(parentQ u).2‖) ∧ |u.val 1 - τ| < 1 / 4}

 theorem continuous_parentQ : Continuous parentQ := by
  have h0 : Continuous (fun u : H4 => u.val 0) := by fun_prop
  have h1 : Continuous (fun u : H4 => u.val 1) := by fun_prop
  have h2 : Continuous (fun u : H4 => u.val 2) := by fun_prop
  have h3 : Continuous (fun u : H4 => u.val 3) := by fun_prop
  exact (continuous_mk.comp (h1.prodMk h0.neg)).prodMk (continuous_mk.comp (h2.prodMk h3))

 theorem parentTarget_open (δ ε τ : ℝ) : IsOpen (parentTarget δ ε τ) := by
  have h0 : Continuous (fun u : H4 => u.val 0) := by fun_prop
  have h1 : Continuous (fun u : H4 => |u.val 1 - τ|) := by fun_prop
  have hn : Continuous (fun u : H4 => ‖(parentQ u).2‖) :=
    continuous_norm.comp (continuous_snd.comp continuous_parentQ)
  exact (isOpen_lt h0 continuous_const).inter ((isOpen_lt hn continuous_const).inter
    (((isOpen_lt continuous_const h0).union (isOpen_lt continuous_const hn)).inter
      (isOpen_lt h1 continuous_const)))

 theorem parentQ_mem (δ ε τ : ℝ) (u : H4) :
    parentQ u ∈ parentPiece δ ε ∩ phaseWindow τ ↔ u ∈ parentTarget δ ε τ := by
  have h0 : 0 ≤ u.val 0 := u.property
  simp only [parentPiece,seamModel,phaseWindow,parentTarget,mem_inter_iff,mem_setOf_eq,
    parentQ,neg_nonpos.mpr h0,true_or,and_true,
    abs_neg,abs_of_nonneg h0,neg_lt_zero]
  tauto

 def parentParams (δ ε τ : ℝ) :
    (parentPiece δ ε ∩ phaseWindow τ : Set (ℂ × ℂ)) ≃ₜ parentTarget δ ε τ where
  toFun q := ⟨⟨!₂[-q.val.1.im,q.val.1.re,q.val.2.re,q.val.2.im],
    neg_nonneg.mpr (RevPC.parentPiece_im q.property.1)⟩,by
      apply (parentQ_mem δ ε τ _).mp
      have he : parentQ ⟨!₂[-q.val.1.im,q.val.1.re,q.val.2.re,q.val.2.im],
          neg_nonneg.mpr (RevPC.parentPiece_im q.property.1)⟩ = q.val := by
        apply Prod.ext <;> apply Complex.ext <;> simp [parentQ]
      rw [he]; exact q.property⟩
  invFun u := ⟨parentQ u.val,(parentQ_mem δ ε τ u.val).mpr u.property⟩
  left_inv q := by apply Subtype.ext; apply Prod.ext <;> apply Complex.ext <;> simp [parentQ]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [parentQ]
  continuous_toFun := by fun_prop
  continuous_invFun := by exact continuous_parentQ.comp continuous_subtype_val |>.subtype_mk _

 theorem parentTarget_nonempty {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (τ : ℝ) :
    Nonempty (parentTarget δ ε τ) := by
  refine ⟨⟨⟨!₂[ε/2,τ,0,0],(half_pos hε).le⟩,?_⟩⟩
  change ε/2 < ε ∧ ‖(⟨0,0⟩ : ℂ)‖ < δ+ε ∧ (0 < ε/2 ∨ δ < ‖(⟨0,0⟩ : ℂ)‖) ∧ |τ-τ| < 1/4
  have hz : (⟨0,0⟩ : ℂ) = 0 := rfl
  rw [hz,norm_zero,sub_self,abs_zero]
  exact ⟨by linarith,by linarith,Or.inl (half_pos hε),by norm_num⟩

end Poincare4D.ParentCollarLead
