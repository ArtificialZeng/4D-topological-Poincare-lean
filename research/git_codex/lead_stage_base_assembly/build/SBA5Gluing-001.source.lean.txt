import SBA5Transport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead ParentCollarLead

theorem eArg_add_one (t : ℝ) : eArg (t+1) = eArg t := by
  simp only [eArg, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

theorem childCoord_add_one (n : ℕ) (tw : ℤ) (δ : ℝ) (q : Ambient) :
    childCoord n tw δ (q.1+1,q.2) = childCoord n tw δ q := by
  simp [childCoord, Complex.add_re, Complex.add_im, eArg_add_one]

theorem outsideRep_unique {n : ℕ} (sign : Fin n → Bool) {y : Ambient}
    {x x' : SBase.Block sign} (h : SBase.OutsideRep sign y x) (h' : SBase.OutsideRep sign y x') : x = x' := by
  obtain ⟨o,ho,rfl⟩ := h
  obtain ⟨o',ho',rfl⟩ := h'
  have he : o = o' := Prod.ext (Subtype.ext (congrArg Prod.fst (ho.trans ho'.symm)))
    (Subtype.ext (congrArg Prod.snd (ho.trans ho'.symm)))
  rw [he]

theorem child_periodic {n : ℕ} (sign : Fin n → Bool) {δ : ℝ} (C : ChildHalf sign δ)
    {q : Ambient} (hq : q ∈ SBase.childClosed δ C.ε) : C.G (q.1+1,q.2) = C.G q := by
  have hq' : (q.1+1,q.2) ∈ SBase.childClosed δ C.ε := by simpa [SBase.childClosed] using hq
  apply outsideRep_unique sign (y := childCoord n (FiniteCorrectedOuterMark.correction sign) δ q)
  · simpa only [childCoord_add_one] using C.coordinates.1 _ hq'
  · exact C.coordinates.1 _ hq

variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m)

theorem glued_periodic (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) : glued s P C (q.1+1,q.2) = glued s P C q := by
  by_cases hi : q.1.im ≤ 0
  · have hp := P.periodic q (model_parent s P C hq hi)
    simpa [glued, hi] using congrArg (blockIn T m s.d (le_of_lt s.hd) s.parent) hp
  · have hc := child_periodic _ C (model_child s P C hq (lt_of_not_ge hi))
    simpa [glued, hi] using congrArg (blockIn T m (s.d+1) s.hd s.w) hc

theorem glued_inj_parent (P : Parent s) (C : Child s) {q q' : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hq' : q' ∈ seamModel s.delta (width s P C))
    (hi : q.1.im ≤ 0) (hi' : q'.1.im ≤ 0) (he : glued s P C q = glued s P C q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  apply P.inj q (model_parent s P C hq hi) q' (model_parent s P C hq' hi')
  apply blockIn_injective T m s.d (le_of_lt s.hd) s.parent
  simpa [glued,hi,hi'] using he

end Poincare4D.SBA5
