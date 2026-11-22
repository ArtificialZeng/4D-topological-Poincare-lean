import A9XPositiveCenterRead6
import A9XJoinNeighborhood5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

theorem positiveCenter_zero_small : |(0 : ℝ)| < 1/64 := by norm_num

private theorem centerMark_phase {Q : LevelTree} (a : PortIndex Q 1) :
    (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a))
      (positiveCenterMark a 0 positiveCenter_zero_small) = ((1/4 : ℝ) : loopCircle) := by
  unfold positiveCenterMark
  rw [Homeomorph.apply_symm_apply]
  change (((generatorTimeAt false 0 (positiveCenterLong_mem 0 positiveCenter_zero_small)).val / 2 :
    ℝ) : loopCircle) = ((1/4 : ℝ) : loopCircle)
  congr 1
  norm_num [generatorTimeAt,leftParameter,rightParameter,gap,normalRadius,portRadius]

private theorem centerMark_not_ordinary {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    positiveCenterMark a 0 positiveCenter_zero_small ∉ ordinaryClosedMark a j := by
  rintro ⟨s,he⟩
  let C := FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)
  have he' := congrArg C he
  have hp : C (ordinaryJoinMark a j s) = ordinaryJoinPhase j s.val := by
    change C (C.symm (ordinaryJoinPhase j s.val)) = _
    exact C.apply_symm_apply _
  rw [hp,centerMark_phase a,ordinaryJoinPhase_eq] at he'
  let q : ℝ := if j then 1/2+s.val else -s.val
  have hq : (q : loopCircle) = ((1/4 : ℝ) : loopCircle) := he'
  have hwidth := (joinBandWidth_bounds (Q.sign 1 a.1 a.2)).2.1
  have hs := (ordinaryParameter_bound s).trans hwidth
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  have hk : q ∈ Ico (-(1/8) : ℝ) (-(1/8)+1) := by
    cases j <;> change (-(1/8) : ℝ) ≤ _ ∧ _ < -(1/8)+1 <;>
      simp only [q,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith
  have hquarter : (1/4 : ℝ) ∈ Ico (-(1/8) : ℝ) (-(1/8)+1) := by norm_num
  have he'' : q = 1/4 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hk hquarter).mp hq
  cases j <;> simp only [q,Bool.false_eq_true,ite_false,ite_true] at he'' <;> linarith

theorem positiveCenter_off_joinSupport {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = false) :
    positiveCenterSource a 0 ∉ joinSupport a := by
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  let hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  let m := positiveCenterMark a 0 positiveCenter_zero_small
  let v : coreExterior r :=
    ⟨bendSourcePoint m positiveCenterU,bendSourcePoint_mem_exterior m positiveCenterU positiveCenterU_pos⟩
  rintro ⟨w,hw,he⟩
  have he' : w.val = v.val := he.trans (positiveCenterSource_read a hs 0 positiveCenter_zero_small)
  change supportRadialMark hr w ∈ joinSupportMarks a at hw
  have hR : supportRadialMark hr w = (coreExteriorCoordinates hr v).1 := by
    apply Subtype.ext
    change (r/‖w.val‖) • w.val = (r/‖v.val‖) • v.val
    rw [he']
  have hV : coreExteriorCoordinates hr v = (m,positiveCenterU) :=
    bendSourcePoint_coordinates m positiveCenterU positiveCenterU_pos
  rw [hR,hV] at hw
  change m ∈ joinSupportMarks a at hw
  simp only [joinSupportMarks,hs,Bool.false_eq_true,ite_false,union_empty] at hw
  rcases hw with h | h
  · exact centerMark_not_ordinary a false h
  · exact centerMark_not_ordinary a true h

theorem positiveCenter_near_off_joinSupport {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = false) :
    ∀ᶠ l in 𝓝 (0 : ℝ), positiveCenterSource a l ∉ joinSupport a := by
  exact (positiveCenterSource_smoothAt_zero a).continuousAt.preimage_mem_nhds
    ((joinSupport_closed a).isOpen_compl.mem_nhds (positiveCenter_off_joinSupport a hs))

end Poincare4D.A9X
