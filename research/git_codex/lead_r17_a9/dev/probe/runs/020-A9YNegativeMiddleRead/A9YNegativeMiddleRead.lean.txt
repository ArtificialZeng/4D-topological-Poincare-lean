import A9YSeamRead
import A9XJoinSupport5
import A9XNegativeJoinObstruction4
import SSRimCharts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap longitudinal)
open DifferentialGeometry.Topology (loopCircle)
open ThreeStageSmoothAtlas (smoothMax smoothGraph collarReal)
open A9X

private theorem sqrt_sub_self_eq {x D : ℝ} (hx : 0 < x) :
    Real.sqrt (x ^ 2 + D ^ 2) - x = D ^ 2 / (Real.sqrt (x ^ 2 + D ^ 2) + x) := by
  have hpos : 0 < Real.sqrt (x ^ 2 + D ^ 2) + x := by positivity
  rw [eq_div_iff hpos.ne']
  have hsq : Real.sqrt (x ^ 2 + D ^ 2) ^ 2 = x ^ 2 + D ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

theorem smoothGraph_middle_diff_eq (D ℓ : ℝ) :
    ℓ - smoothGraph D ℓ =
      (Real.sqrt ((3 * Real.pi / 2 - ℓ) ^ 2 + D ^ 2) - (3 * Real.pi / 2 - ℓ)) -
      (Real.sqrt ((ℓ - Real.pi / 2) ^ 2 + D ^ 2) - (ℓ - Real.pi / 2)) := by
  unfold smoothGraph smoothMax
  have hsq : (ℓ - 3 * Real.pi / 2) ^ 2 = (3 * Real.pi / 2 - ℓ) ^ 2 := by ring
  rw [hsq]; ring

theorem smoothGraph_middle_diff_bounds {D ℓ : ℝ}
    (hℓ : ℓ ∈ Icc (2 * Real.pi / 3) (5 * Real.pi / 6))
    (hD0 : 0 < D) (hD1 : D ≤ Real.pi / 6) :
    -(3 / 2 : ℝ) * D ^ 2 ≤ ℓ - smoothGraph D ℓ ∧
      ℓ - smoothGraph D ℓ ≤ -(1 / 10 : ℝ) * D ^ 2 := by
  have hπ2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
  have hπp : 0 < Real.pi := Real.pi_pos
  set a := ℓ - Real.pi / 2
  set b := 3 * Real.pi / 2 - ℓ
  have ha1 : Real.pi / 6 ≤ a := by dsimp [a]; linarith [hℓ.1]
  have ha2 : a ≤ Real.pi / 3 := by dsimp [a]; linarith [hℓ.2]
  have hb1 : 2 * Real.pi / 3 ≤ b := by dsimp [b]; linarith [hℓ.2]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  rw [smoothGraph_middle_diff_eq, sqrt_sub_self_eq hb_pos, sqrt_sub_self_eq ha_pos]
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD0
  have hsb : b ≤ Real.sqrt (b ^ 2 + D ^ 2) :=
    (Real.sqrt_sq hb_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hdb : 4 * Real.pi / 3 ≤ Real.sqrt (b ^ 2 + D ^ 2) + b := by linarith
  have hb_hi : D ^ 2 / (Real.sqrt (b ^ 2 + D ^ 2) + b) ≤ D ^ 2 / (4 * Real.pi / 3) :=
    div_le_div_of_nonneg_left hD2.le (by positivity) hdb
  have hb_lo : 0 ≤ D ^ 2 / (Real.sqrt (b ^ 2 + D ^ 2) + b) := by positivity
  have hsa_lo : a ≤ Real.sqrt (a ^ 2 + D ^ 2) :=
    (Real.sqrt_sq ha_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hda_lo : (2 / 3 : ℝ) ≤ Real.sqrt (a ^ 2 + D ^ 2) + a := by linarith
  have ha_hi : D ^ 2 / (Real.sqrt (a ^ 2 + D ^ 2) + a) ≤ (3 / 2 : ℝ) * D ^ 2 := by
    have h1 := div_le_div_of_nonneg_left hD2.le (by norm_num : (0 : ℝ) < 2 / 3) hda_lo
    linarith
  have hsa_hi : Real.sqrt (a ^ 2 + D ^ 2) ≤ Real.pi / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have h1 : a ^ 2 ≤ (Real.pi / 3) ^ 2 := by nlinarith
    have h2 : D ^ 2 ≤ (Real.pi / 6) ^ 2 := by nlinarith
    nlinarith
  have hda_hi : Real.sqrt (a ^ 2 + D ^ 2) + a ≤ 5 * Real.pi / 6 := by linarith
  have hda_pos : 0 < Real.sqrt (a ^ 2 + D ^ 2) + a := by positivity
  have ha_lo : D ^ 2 / (5 * Real.pi / 6) ≤ D ^ 2 / (Real.sqrt (a ^ 2 + D ^ 2) + a) :=
    div_le_div_of_nonneg_left hD2.le hda_pos hda_hi
  have hdiff_eq : D ^ 2 / (4 * Real.pi / 3) - D ^ 2 / (5 * Real.pi / 6) = -(9 / (20 * Real.pi)) * D ^ 2 := by
    field_simp [hπp.ne']; ring
  have hcoef : (1 / 10 : ℝ) ≤ 9 / (20 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  constructor
  · linarith
  · have h1 : D ^ 2 / (4 * Real.pi / 3) - D ^ 2 / (5 * Real.pi / 6) ≤ -(1 / 10 : ℝ) * D ^ 2 := by
      rw [hdiff_eq]; nlinarith
    linarith

def negativeMiddleLong : ℝ := 3 * Real.pi / 4

theorem negativeMiddleLong_mem :
    negativeMiddleLong ∈ Icc (leftParameter true) (rightParameter true) := by
  change Real.pi / 2 - gap ≤ 3 * Real.pi / 4 ∧ 3 * Real.pi / 4 ≤ 3 * Real.pi / 2 + gap
  have hg := BoundaryPeriodicLocal.gap_pos
  have hπ := Real.pi_pos
  constructor <;> linarith

def negativeMiddleTime : unitInterval :=
  generatorTimeAt true negativeMiddleLong negativeMiddleLong_mem

def negativeMiddlePhase : ℝ := negativeMiddleTime.val / 2

theorem negativeMiddlePhase_bounds :
    (1 / 16 : ℝ) < negativeMiddlePhase ∧ negativeMiddlePhase < 1 / 4 := by
  have hπ := Real.pi_pos
  have hw : 0 < rightParameter true - leftParameter true :=
    sub_pos.mpr (generatorParameter_width true)
  have hval : negativeMiddlePhase = (Real.pi / 4 + 1 / 8) / (2 * (Real.pi + 1 / 4)) := by
    have hnum : negativeMiddleLong - leftParameter true = Real.pi / 4 + 1 / 8 := by
      unfold negativeMiddleLong; simp only [leftParameter, ite_true]; norm_num [gap, normalRadius, portRadius]; ring
    have hden : rightParameter true - leftParameter true = Real.pi + 1 / 4 := by
      simp only [leftParameter, rightParameter, ite_true]; norm_num [gap, normalRadius, portRadius]; ring
    change ((negativeMiddleLong - leftParameter true) / (rightParameter true - leftParameter true)) / 2 = _
    rw [hnum, hden, div_div, mul_comm (Real.pi + 1 / 4) 2]
  rw [hval]
  have hd : 0 < 2 * (Real.pi + 1 / 4) := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

def negativeMiddleMark {Q : LevelTree} (a : PortIndex Q 1) : BendMarkSphere a :=
  (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (negativeMiddlePhase : loopCircle)

def negativeMiddleAttachingSource {Q : LevelTree} (a : PortIndex Q 1) : Plane :=
  (negativeMiddleMark a).val

theorem negativeMiddleAttachingSource_norm {Q : LevelTree} (a : PortIndex Q 1) :
    ‖negativeMiddleAttachingSource a‖ = FiniteKinkPorts.outerRadius (childCount Q 1 a) :=
  mem_sphere_zero_iff_norm.mp (negativeMiddleMark a).property

private theorem middlePhase_mem_Ico : negativeMiddlePhase ∈ Ico (-(1 / 8) : ℝ) (-(1 / 8) + 1) := by
  obtain ⟨h1, h2⟩ := negativeMiddlePhase_bounds
  exact ⟨by linarith, by linarith⟩

theorem negativeMiddleAttachingSource_off_joinSupport {Q : LevelTree} (a : PortIndex Q 1) :
    negativeMiddleAttachingSource a ∉ joinSupport a := by
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  let hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  rintro ⟨w, hw, he⟩
  have hR : supportRadialMark hr w = negativeMiddleMark a := by
    apply Subtype.ext
    change (r / ‖w.val‖) • w.val = (negativeMiddleMark a).val
    rw [he, negativeMiddleAttachingSource_norm a, div_self hr.ne', one_smul]
    rfl
  change supportRadialMark hr w ∈ joinSupportMarks a at hw
  rw [hR] at hw
  let C := FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)
  have hC : C (negativeMiddleMark a) = (negativeMiddlePhase : loopCircle) := C.apply_symm_apply _
  obtain ⟨h1, h2⟩ := negativeMiddlePhase_bounds
  rcases hw with (h | h) | h
  · -- Not in ordinaryClosedMark a false
    obtain ⟨s, hs⟩ := h
    have heq := (congrArg C hs).trans hC
    rw [show C (ordinaryJoinMark a false s) = ((-s.val : ℝ) : loopCircle) from C.apply_symm_apply _] at heq
    have hb := (ordinaryParameter_bound s).trans (joinBandWidth_bounds (Q.sign 1 a.1 a.2)).2.1
    obtain ⟨hs1, hs2⟩ := abs_le.mp hb
    have hI : -s.val ∈ Ico (-(1 / 8) : ℝ) (-(1 / 8) + 1) := ⟨by linarith, by linarith⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hI middlePhase_mem_Ico).mp heq
    linarith
  · -- Not in ordinaryClosedMark a true
    obtain ⟨s, hs⟩ := h
    have heq := (congrArg C hs).trans hC
    rw [show C (ordinaryJoinMark a true s) = ((1 / 2 + s.val : ℝ) : loopCircle) from C.apply_symm_apply _] at heq
    have hb := (ordinaryParameter_bound s).trans (joinBandWidth_bounds (Q.sign 1 a.1 a.2)).2.1
    obtain ⟨hs1, hs2⟩ := abs_le.mp hb
    have hI : 1 / 2 + s.val ∈ Ico (-(1 / 8) : ℝ) (-(1 / 8) + 1) := ⟨by linarith, by linarith⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hI middlePhase_mem_Ico).mp heq
    linarith
  · by_cases hsign : Q.sign 1 a.1 a.2 = true
    · rw [ite_eq_left hsign] at h
      rcases h with hL | hR'
      · obtain ⟨s, hs⟩ := hL
        rw [leftBendMark_read] at hs
        have heq := (congrArg C hs).trans hC
        rw [C.apply_symm_apply] at heq
        have hI : (leftBendTime s).val / 2 ∈ Ico (-(1 / 8) : ℝ) (-(1 / 8) + 1) :=
          ⟨by linarith [(leftBendTime s).property.1], by linarith [(leftBendTime s).property.2]⟩
        have hτ := (AddCircle.coe_eq_coe_iff_of_mem_Ico hI middlePhase_mem_Ico).mp heq
        have ht : leftBendTime s = negativeMiddleTime := Subtype.ext (by unfold negativeMiddlePhase at hτ; linarith)
        have hlong := congrArg (longitudinal true) ht
        rw [show longitudinal true (leftBendTime s) = Real.pi / 2 + s.val from
          generatorTimeAt_read true _ _] at hlong
        unfold negativeMiddleTime at hlong
        rw [generatorTimeAt_read] at hlong
        have hπ2 := Real.two_le_pi
        have hs2 : s.val ≤ 1 / 64 := s.property.2
        unfold negativeMiddleLong at hlong
        linarith
      · rw [rightBendClosedMark_eq_range] at hR'
        obtain ⟨s, hs⟩ := hR'
        rw [rightBendMark_read] at hs
        have heq := (congrArg C hs).trans hC
        rw [C.apply_symm_apply] at heq
        have hI : (rightBendTime s).val / 2 ∈ Ico (-(1 / 8) : ℝ) (-(1 / 8) + 1) :=
          ⟨by linarith [(rightBendTime s).property.1], by linarith [(rightBendTime s).property.2]⟩
        have hτ := (AddCircle.coe_eq_coe_iff_of_mem_Ico hI middlePhase_mem_Ico).mp heq
        have ht : rightBendTime s = negativeMiddleTime := Subtype.ext (by unfold negativeMiddlePhase at hτ; linarith)
        have hlong := congrArg (longitudinal true) ht
        unfold negativeMiddleTime at hlong
        rw [generatorTimeAt_read, longitudinal, AffineMap.lineMap_apply_ring', rightBendTime_read] at hlong
        have hleft := generatorTimeAt_read true (Real.pi / 2 + s.val)
          (by change Real.pi / 2 - gap ≤ _ ∧ _ ≤ 3 * Real.pi / 2 + gap
              have hg : (1 / 64 : ℝ) < gap := by norm_num [gap, normalRadius, portRadius]
              have hs1 : -(1 / 64 : ℝ) ≤ s.val := s.property.1
              have hs2 : s.val ≤ 1 / 64 := s.property.2
              exact ⟨by linarith, by linarith [Real.pi_pos]⟩)
        change longitudinal true (leftBendTime s) = Real.pi / 2 + s.val at hleft
        rw [longitudinal, AffineMap.lineMap_apply_ring'] at hleft
        have hsum : leftParameter true + rightParameter true = 2 * Real.pi := by
          simp [leftParameter, rightParameter]; ring
        have hπ2 := Real.two_le_pi
        have hs2 : s.val ≤ 1 / 64 := s.property.2
        unfold negativeMiddleLong at hlong
        linarith
    · rw [ite_eq_right hsign] at h
      exact notMem_empty _ h

theorem negativeMiddle_collar_eq (ℓ u : ℝ) (hu : u < 1) :
    let D := 2 * (1 - u) * normalRadius
    let uζ := ℓ - smoothGraph D ℓ
    let ℓ' := (ℓ + smoothGraph D ℓ) / 2
    let τ' := (ℓ' - leftParameter true) / (rightParameter true - leftParameter true) / 2
    collarReal true ((τ', ⟨uζ, 0⟩), D) =
      ((u * normalRadius) • (Circle.exp ℓ : ℂ), (u * normalRadius) • (Circle.exp ℓ : ℂ)) := by
  intro D uζ ℓ' τ'
  have hD : 0 < D := by dsimp [D, normalRadius]; linarith
  have hw : rightParameter true - leftParameter true ≠ 0 :=
    (sub_pos.mpr (generatorParameter_width true)).ne'
  have hline : AffineMap.lineMap (leftParameter true) (rightParameter true) (2 * τ') = ℓ' := by
    rw [AffineMap.lineMap_apply_ring']; dsimp [τ']; field_simp [hw]; ring
  have hsum : ℓ' + uζ / 2 = ℓ := by dsimp [ℓ', uζ]; ring
  have hsg : (smoothGraph D ℓ - ℓ' + uζ / 2) / 2 = 0 := by dsimp [ℓ', uζ]; ring
  have hphi : (smoothGraph D ℓ + ℓ' + 3 * uζ / 2) / 2 = ℓ := by dsimp [ℓ', uζ]; ring
  have hrad : ThreeStageSmoothAtlas.collarRadius1 D 0 = u * normalRadius := by
    unfold ThreeStageSmoothAtlas.collarRadius1
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hD.le]
    dsimp [D, normalRadius]; ring
  have hrad2 : ThreeStageSmoothAtlas.collarRadius2 D 0 = u * normalRadius := by
    unfold ThreeStageSmoothAtlas.collarRadius2
    simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hD.le]
    dsimp [D, normalRadius]; ring
  unfold collarReal ThreeStageSmoothAtlas.collarBase ThreeStageSmoothAtlas.collarAngle
  simp only [ite_true, hline, hsum, hsg, hphi, BoundaryPeriodicLocal.epsilon,
    BoundaryPeriodicLocal.phaseConstant, mul_zero, add_zero, neg_neg, one_mul, hrad, hrad2]

end Poincare4D.A9Y
