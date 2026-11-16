import PCA2MainS4
import SBaseBlockChartsFamily
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCE
open SmoothStageLead
abbrev Half3 := (ℝ × ℝ × ℝ) × Ici (0 : ℝ)
def halfCoordinates : H4 ≃ₜ Half3 where
  toFun u := ((u.val 1, u.val 2, u.val 3), ⟨u.val 0, u.property⟩)
  invFun p := ⟨!₂[p.2.val, p.1.1, p.1.2.1, p.1.2.2], by change 0 ≤ p.2.val; exact p.2.property⟩
  left_inv u := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a,b,c⟩,⟨d,hd⟩⟩
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev ParentHalf := {q : ℂ × ℂ | q.1.im ≤ 0}
def parentHalfCoordinates : ParentHalf ≃ₜ Half3 where
  toFun q := (((q.val.1.re, q.val.2.re, q.val.2.im)), ⟨-q.val.1.im, by change 0 ≤ -q.val.1.im; exact neg_nonneg.mpr (show q.val.1.im ≤ 0 from q.property)⟩)
  invFun p := ⟨(⟨p.1.1, -p.2.val⟩, ⟨p.1.2.1, p.1.2.2⟩), by change -p.2.val ≤ 0; exact neg_nonpos.mpr (show 0 ≤ p.2.val from p.2.property)⟩
  left_inv q := by
    apply Subtype.ext
    ext <;> simp
  right_inv p := by
    rcases p with ⟨⟨a,b,c⟩,⟨d,hd⟩⟩
    simp
  continuous_toFun := by
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_mk.comp (continuous_fst.fst.prodMk
        (continuous_subtype_val.comp continuous_snd).neg)
    · exact continuous_mk.comp (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd)
end Poincare4D.ParentCollarLead.PCE
