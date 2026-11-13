import SBA5ChildInjectivity
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (blockIn)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected

theorem child_ne_mark {n : ℕ} (sign : Fin n → Bool) {δ : ℝ} (C : ChildHalf sign δ)
    {q : Ambient} (hq : q ∈ SBase.childClosed δ C.ε) (hi : 0 < q.1.im)
    (a : FiniteKinkPorts.OuterTorus n) : C.G q ≠ FiniteCorrectedOuterMark.correctedMark sign a := by
  intro he
  obtain ⟨o,ho,hG⟩ := C.coordinates.1 q hq
  have hh : o = FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a) :=
    (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hG.symm.trans he)
  have hn : ‖(o.1 : ℂ)‖ = FiniteKinkPorts.outerRadius n := by
    rw [hh]
    exact mem_sphere_zero_iff_norm.mp (FiniteCorrectedOuterMark.markingTwist sign a).1.property
  have hfirst : (o.1 : ℂ) = (childCoord n (FiniteCorrectedOuterMark.correction sign) δ q).1 := congrArg Prod.fst ho
  rw [hfirst] at hn
  change ‖(FiniteKinkPorts.outerRadius n - q.1.im) • eArg q.1.re‖ = _ at hn
  rw [norm_smul,eArg_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (SBase.child_R_bound C.ε_small hq))] at hn
  linarith

theorem cross_ne {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (P : Parent s) (C : Child s)
    {q q' : Ambient} (hq' : q' ∈ seamModel s.delta (width s P C))
    (hi : q.1.im ≤ 0) (hi' : 0 < q'.1.im) : glued s P C q ≠ glued s P C q' := by
  intro he
  have hh := congrArg Subtype.val he
  simp only [glued,ite_eq_left hi,ite_eq_right (not_le_of_gt hi')] at hh
  obtain ⟨a,_,hC⟩ := (adjacent_block_equal_iff T s.d s.w (P.G q) (C.G q')).mp hh
  exact child_ne_mark _ C (model_child s P C hq' hi') hi' a hC

theorem glued_inj {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (P : Parent s) (C : Child s)
    {q q' : Ambient} (hq : q ∈ seamModel s.delta (width s P C))
    (hq' : q' ∈ seamModel s.delta (width s P C)) (he : glued s P C q = glued s P C q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  by_cases hi : q.1.im ≤ 0
  · by_cases hi' : q'.1.im ≤ 0
    · exact glued_inj_parent s P C hq hq' hi hi' he
    · exact False.elim (cross_ne s P C hq' hi (lt_of_not_ge hi') he)
  · by_cases hi' : q'.1.im ≤ 0
    · exact False.elim (cross_ne s P C hq hi' (lt_of_not_ge hi) he.symm)
    · exact glued_inj_child s (ExplicitFiniteGeneratorTubes.radius_pos _ _) P C
        hq hq' (lt_of_not_ge hi) (lt_of_not_ge hi') he
end Poincare4D.SBA5
