import SBaseStatements

/-! A4 closed normal disk: literal coordinates, interior membership, corrected
mark at zero depth, and the exact normal-sheet boundary criterion.
This module does not supply the open embedding or angular sheet charts of A4. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (childCoord eArg)
open FiniteKinkPorts (outerRadius)
variable {n : ℕ}

theorem child_normal_norm (tw : ℤ) {δ : ℝ} (hδ : 0 < δ) (q : Ambient) :
    ‖(childCoord n tw δ q).2‖ = (normalRadius / δ) * ‖q.2‖ := by
  change ‖eArg q.1.re ^ tw * ((normalRadius / δ) • q.2)‖ = _
  rw [norm_mul, norm_zpow, show ‖eArg q.1.re‖ = 1 from Circle.norm_coe _,
    one_zpow, one_mul, norm_smul,
    Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]

def childOutside (tw : ℤ) {δ ε : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 16)
    (q : Ambient) (hq : q ∈ childClosed δ ε) : FiniteKinkPorts.Outside n :=
  (⟨(childCoord n tw δ q).1,
    (ThreeStageSmoothAtlas.child_base_mem n (re := q.1.re) hq.1 (hq.2.1.trans hε)).1⟩,
   ⟨(childCoord n tw δ q).2, by
     rw [mem_closedBall_zero_iff, child_normal_norm tw hδ]
     calc normalRadius / δ * ‖q.2‖ ≤ normalRadius / δ * δ :=
            mul_le_mul_of_nonneg_left hq.2.2 (div_pos (by norm_num [normalRadius]) hδ).le
          _ = normalRadius := div_mul_cancel₀ _ hδ.ne'⟩)

def childMap (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1 / 16)
    (q : Ambient) : Block sign := by
  classical
  exact if h : q ∈ childClosed δ ε then
    FiniteKinkPlumbing.outsideInclusion sign (childOutside (FiniteCorrectedOuterMark.correction sign) hδ hε q h)
  else FiniteKinkPlumbing.outsideInclusion sign
    (childOutside (FiniteCorrectedOuterMark.correction sign) hδ hε 0
      (by exact ⟨le_refl _, hε0, by simpa using hδ.le⟩))

theorem childMap_eq (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1 / 16)
    (q : Ambient) (hq : q ∈ childClosed δ ε) :
    childMap sign hδ hε0 hε q = FiniteKinkPlumbing.outsideInclusion sign
      (childOutside (FiniteCorrectedOuterMark.correction sign) hδ hε q hq) := by
  simp only [childMap, dite_eq_left hq]

theorem childMap_coordinates (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1 / 16) :
    ChildCoordinates sign δ ε (childMap sign hδ hε0 hε) := by
  constructor
  · intro q hq
    exact ⟨childOutside _ hδ hε q hq, rfl, childMap_eq sign hδ hε0 hε q hq⟩
  · intro q hq him hz
    have hbase := (ThreeStageSmoothAtlas.child_base_mem n (re := q.1.re) hq.1 (hq.2.1.trans hε)).2 him
    have hn : ‖(childCoord n (FiniteCorrectedOuterMark.correction sign) δ q).2‖ < normalRadius := by
      rw [child_normal_norm _ hδ]
      calc normalRadius / δ * ‖q.2‖ < normalRadius / δ * δ :=
              mul_lt_mul_of_pos_left hz (div_pos (by norm_num [normalRadius]) hδ)
           _ = normalRadius := div_mul_cancel₀ _ hδ.ne'
    have h : childCoord n (FiniteCorrectedOuterMark.correction sign) δ q ∈
        ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label n)) := ⟨hbase, hn⟩
    refine ⟨h, ?_⟩
    rw [childMap_eq sign hδ hε0 hε q hq]
    rfl

theorem childMap_boundary (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1 / 16) :
    ChildBoundary sign δ ε (childMap sign hδ hε0 hε) := by
  intro q hq him
  rw [childMap_eq sign hδ hε0 hε q hq,
    FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hb := ((ThreeStageSmoothAtlas.child_base_mem n (re := q.1.re) hq.1 (hq.2.1.trans hε)).2 him).1
  change ‖(childCoord n (FiniteCorrectedOuterMark.correction sign) δ q).1‖ = outerRadius n ∨
    ‖(childCoord n (FiniteCorrectedOuterMark.correction sign) δ q).2‖ = normalRadius ↔ ‖q.2‖ = δ
  change ‖(childCoord n (FiniteCorrectedOuterMark.correction sign) δ q).1‖ < outerRadius n at hb
  rw [or_iff_right (ne_of_lt hb), child_normal_norm _ hδ]
  have he : normalRadius / δ * δ = normalRadius := div_mul_cancel₀ _ hδ.ne'
  constructor
  · intro h
    exact mul_left_cancel₀ (div_pos (by norm_num [normalRadius]) hδ).ne' (h.trans he.symm)
  · intro h
    rw [h, he]

def childSeamPoint {δ : ℝ} (hδ : 0 < δ) (q : Ambient) (hq : ‖q.2‖ ≤ δ) :
    FiniteKinkPorts.OuterTorus n :=
  ((FiniteOuterCoordinates.circleCoordinate n).symm ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle),
    ⟨(normalRadius / δ) • q.2, by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]
      calc normalRadius / δ * ‖q.2‖ ≤ normalRadius / δ * δ :=
              mul_le_mul_of_nonneg_left hq (div_pos (by norm_num [normalRadius]) hδ).le
           _ = normalRadius := div_mul_cancel₀ _ hδ.ne'⟩)

theorem childMap_trace (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1 / 16) :
    ChildTrace sign δ ε (childMap sign hδ hε0 hε) := by
  intro q hq him
  refine ⟨childSeamPoint hδ q hq.2.2, rfl, rfl, ?_⟩
  rw [childMap_eq sign hδ hε0 hε q hq]
  symm
  change FiniteKinkPlumbing.outsideInclusion sign
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign (childSeamPoint hδ q hq.2.2))) = _
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((FiniteCorrectedOuterMark.markingTwist sign (childSeamPoint hδ q hq.2.2)).1 : ℂ) =
      (outerRadius n - q.1.im) • eArg q.1.re
    rw [FiniteCorrectedOuterMark.markingTwist_base]
    change ((FiniteOuterCoordinates.circleCoordinate n).symm
      ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) : ℂ) = _
    rw [him, sub_zero, FiniteOuterCoordinates.circleCoordinate_symm_coe, ThreeStageSmoothAtlas.phase_eq_eArg]
    rfl
  · change ((FiniteCorrectedOuterMark.markingTwist sign (childSeamPoint hδ q hq.2.2)).2 : ℂ) =
      eArg q.1.re ^ FiniteCorrectedOuterMark.correction sign * ((normalRadius / δ) • q.2)
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    change ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n
      ((FiniteOuterCoordinates.circleCoordinate n).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle))) ^ _ : Circle) : ℂ) * _ = _
    rw [Homeomorph.apply_symm_apply, Circle.coe_zpow]
    congr 2
    exact ThreeStageSmoothAtlas.phase_eq_eArg q.1.re

theorem a4_closed_geometry : A4ClosedGeometry := by
  intro n sign δ hδ
  let ε := min (δ / 2) (1 / 32)
  have hp : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hd : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have he : ε < 1 / 16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact ⟨ε, hp, hd, he, childMap sign hδ hp he,
    childMap_coordinates sign hδ hp he, childMap_trace sign hδ hp he,
    childMap_boundary sign hδ hp he⟩

theorem a4_closed_coordinates : A4ClosedCoordinates := by
  intro n sign δ hδ
  obtain ⟨ε, hp, hd, he, Γ, hc, _, _⟩ := a4_closed_geometry n sign δ hδ
  exact ⟨ε, hp, hd, he, Γ, hc⟩
end Poincare4D.SBase
