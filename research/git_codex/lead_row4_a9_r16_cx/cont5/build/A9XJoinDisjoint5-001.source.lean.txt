import A9XOrdinaryMarks5

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.A9X
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
open GlobalSelfPlumbing (normalRadius portRadius)

theorem ordinaryJoinPhase_eq (j : Bool) (s : ℝ) :
    ordinaryJoinPhase j s = ((if j then (1/2 : ℝ)+s else -s : ℝ) : loopCircle) := by
  cases j <;> rfl

private theorem left_bend_phase_bounds (s : LeftBendParameter) :
    joinBandWidth true < (leftBendTime s).val/2 ∧
      (leftBendTime s).val/2 < 1/2-joinBandWidth true := by
  have hw : 0 < joinGeneratorWidth true := joinGeneratorWidth_pos true
  have hb := joinBandWidth_bounds true
  have hs₁ := s.property.1
  have hs₂ := s.property.2
  have hA : (leftBendTime s).val/2 = (s.val+gap)/(2*joinGeneratorWidth true) := by
    change (Real.pi/2+s.val-leftParameter true)/(rightParameter true-leftParameter true)/2 = _
    rw [div_div]
    have hn : Real.pi/2+s.val-leftParameter true = s.val+gap := by
      rw [show leftParameter true = Real.pi/2-gap from rfl]
      ring
    have hd : (rightParameter true-leftParameter true)*2 = 2*joinGeneratorWidth true := by
      unfold joinGeneratorWidth
      ring
    rw [hn,hd]
  have hlo : joinBandWidth true * (2*joinGeneratorWidth true) < s.val+gap := by
    norm_num [gap,normalRadius,portRadius] at *
    nlinarith [hb.2.2]
  have hhi : (s.val+gap)/(2*joinGeneratorWidth true) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*joinGeneratorWidth true)).mpr
    have h : joinGeneratorWidth true = Real.pi+2*gap := by
      unfold joinGeneratorWidth
      change (3*Real.pi/2+gap)-(Real.pi/2-gap) = _
      ring
    rw [h]
    linarith [hs₂,Real.two_le_pi]
  rw [hA]
  exact ⟨(lt_div_iff₀ (mul_pos (by norm_num) hw)).mpr hlo, hhi.trans_lt (by linarith [hb.2.1])⟩

private theorem bend_phase_bounds (j : Bool) (s : LeftBendParameter) :
    let t := if j then rightBendTime s else leftBendTime s
    joinBandWidth true < t.val/2 ∧ t.val/2 < 1/2-joinBandWidth true := by
  have h := left_bend_phase_bounds s
  cases j
  · exact h
  · change joinBandWidth true < (rightBendTime s).val/2 ∧
      (rightBendTime s).val/2 < 1/2-joinBandWidth true
    rw [rightBendTime_read]
    exact ⟨by linarith [h.2],by linarith [h.1]⟩

/-- Neither ordinary join band overlaps either negative-bend band. -/
theorem ordinaryMark_disjoint_bends {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (j : Bool) :
    Disjoint (ordinaryClosedMark a j) (leftBendClosedMark a ∪ rightBendClosedMark a) := by
  apply Set.disjoint_left.mpr
  intro z h hz
  obtain ⟨s,hs⟩ := h
  rw [rightBendClosedMark_eq_range] at hz
  have hh : ∃ (t : LeftBendParameter) (k : Bool),
      (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
        (generatorLocalPhase (if k then rightBendTime t else leftBendTime t)) = z := by
    rcases hz with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨t,false,(leftBendMark_read a t).symm.trans ht⟩
    · exact ⟨t,true,(rightBendMark_read a t).symm.trans ht⟩
  obtain ⟨t,k,ht⟩ := hh
  let u := if k then rightBendTime t else leftBendTime t
  have he := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective (hs.trans ht.symm)
  change ordinaryJoinPhase j s.val = generatorLocalPhase u at he
  rw [ordinaryJoinPhase_eq] at he
  have h₁ : |s.val| ≤ joinBandWidth true := hb ▸ ordinaryParameter_bound s
  have hW := joinBandWidth_bounds true
  have hu : joinBandWidth true < u.val/2 ∧ u.val/2 < 1/2-joinBandWidth true :=
    bend_phase_bounds k t
  have huI : u.val/2 ∈ Ico (-(1/8) : ℝ) (-(1/8)+1) :=
    ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  have hsI : (if j then (1/2 : ℝ)+s.val else -s.val) ∈ Ico (-(1/8) : ℝ) (-(1/8)+1) := by
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;>
      linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,hW.2.1]
  have hsU := (AddCircle.coe_eq_coe_iff_of_mem_Ico hsI huI).mp he
  cases j
  · change -s.val = u.val/2 at hsU
    linarith [(abs_le.mp h₁).1,hu.1]
  · change 1/2+s.val = u.val/2 at hsU
    linarith [(abs_le.mp h₁).1,hu.2]

end Poincare4D.A9X
