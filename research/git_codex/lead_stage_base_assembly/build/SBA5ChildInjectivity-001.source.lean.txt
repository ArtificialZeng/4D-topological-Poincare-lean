import SBA5Gluing
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead
open FiniteKinkPorts (outerRadius)

theorem eArg_norm (t : ℝ) : ‖eArg t‖ = 1 := Circle.norm_coe _

theorem childCoord_inj_mod (n : ℕ) (tw : ℤ) {δ : ℝ} (hδ : 0 < δ) {q q' : Ambient}
    (hR : q.1.im < outerRadius n) (hR' : q'.1.im < outerRadius n)
    (he : childCoord n tw δ q = childCoord n tw δ q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  have hbase := congrArg Prod.fst he
  have hnorm := congrArg norm hbase
  change ‖(outerRadius n - q.1.im) • eArg q.1.re‖ =
    ‖(outerRadius n - q'.1.im) • eArg q'.1.re‖ at hnorm
  rw [norm_smul,norm_smul,eArg_norm,eArg_norm,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hR),
    abs_of_pos (sub_pos.mpr hR')] at hnorm
  have him : q'.1.im = q.1.im := by linarith
  have hphase : eArg q.1.re = eArg q'.1.re := by
    change (outerRadius n - q.1.im) • eArg q.1.re =
      (outerRadius n - q'.1.im) • eArg q'.1.re at hbase
    rw [him] at hbase
    simp only [Complex.real_smul] at hbase
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (sub_pos.mpr hR))) hbase
  have hnormal := congrArg Prod.snd he
  change eArg q.1.re ^ tw * ((normalRadius / δ) • q.2) =
    eArg q'.1.re ^ tw * ((normalRadius / δ) • q'.2) at hnormal
  rw [← hphase] at hnormal
  have harg : eArg q.1.re ≠ 0 := by
    intro h
    have hn := eArg_norm q.1.re
    rw [h,norm_zero] at hn
    norm_num at hn
  have hscale : normalRadius / δ ≠ 0 := div_ne_zero (by norm_num [normalRadius]) hδ.ne'
  have hsmul := mul_left_cancel₀ (zpow_ne_zero tw harg) hnormal
  simp only [Complex.real_smul] at hsmul
  have hz := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hscale) hsmul
  refine ⟨hz.symm,him,?_⟩
  have hc : Circle.exp (2 * Real.pi * q'.1.re) = Circle.exp (2 * Real.pi * q.1.re) :=
    Subtype.ext hphase.symm
  obtain ⟨z,hz⟩ := Circle.exp_eq_exp.mp hc
  refine ⟨z,?_⟩
  nlinarith [Real.pi_pos]

theorem child_inj_mod {n : ℕ} (sign : Fin n → Bool) {δ : ℝ} (hδ : 0 < δ)
    (C : ChildHalf sign δ) {q q' : Ambient}
    (hq : q ∈ SBase.childClosed δ C.ε) (hq' : q' ∈ SBase.childClosed δ C.ε)
    (he : C.G q = C.G q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  obtain ⟨o,ho,hG⟩ := C.coordinates.1 q hq
  obtain ⟨o',ho',hG'⟩ := C.coordinates.1 q' hq'
  have hoo : o = o' := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective
    (hG.symm.trans (he.trans hG'))
  apply childCoord_inj_mod n (FiniteCorrectedOuterMark.correction sign) hδ
    (SBase.child_R_bound C.ε_small hq) (SBase.child_R_bound C.ε_small hq')
  exact ho.symm.trans ((congrArg (fun a : FiniteKinkPorts.Outside n => ((a.1 : ℂ),(a.2 : ℂ))) hoo).trans ho')

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (blockIn)

theorem glued_inj_child {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (hδ : 0 < s.delta)
    (P : Parent s) (C : Child s) {q q' : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hq' : q' ∈ seamModel s.delta (width s P C))
    (hi : 0 < q.1.im) (hi' : 0 < q'.1.im) (he : glued s P C q = glued s P C q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  apply child_inj_mod _ hδ C (model_child s P C hq hi) (model_child s P C hq' hi')
  apply blockIn_injective T m (s.d+1) s.hd s.w
  simpa [glued,not_le_of_gt hi,not_le_of_gt hi'] using he
end Poincare4D.SBA5
