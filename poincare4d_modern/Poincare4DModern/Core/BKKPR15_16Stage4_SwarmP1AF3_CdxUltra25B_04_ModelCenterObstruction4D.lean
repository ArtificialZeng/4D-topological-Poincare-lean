import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D

/-! The entire normal fibre over the raw model B-meridian center is in
the Stage-3 sheet. Thus no direct normal graph over the full raw model
disk can provide an inner replacement, even with arbitrary choice of
normal offsets. This concerns the raw model, not the tubed cap. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25B_diskCenter : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩

/-- Every normal parameter over the raw B center maps to the first plane
inside the unit ball, not merely the zero-normal core. -/
theorem cdxUltra25B_model_center_fibre_planeA (w : ClosedD2) :
    swarmModelMeridianB.framing (cdxUltra25B_diskCenter,w) ∈
      PlaneA ∩ Metric.closedBall (0 : Euc4) 1 := by
  let p : StandardHandle := (cdxUltra25B_diskCenter,w)
  have hP := (swarmModelMeridianB_framing_mem_planes_iff p).mpr (by rfl)
  have hA : swarmModelMeridianB.framing p ∈ PlaneA := hP.resolve_right fun hB => by
    linarith [(swarmModelMeridianB_framing_pos p).1, hB.1]
  refine ⟨hA, mem_closedBall_zero_iff.mpr ?_⟩
  let z := swarmModelMeridianB.framing p
  have h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
    change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖ ≤ _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
        (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    let t := (p.2 : Euc 2) 1 / 8
    have hs := abs_le.mp (Real.abs_sin_le_abs.trans hw1)
    have hc := Real.one_sub_sq_div_two_le_cos (x := t)
    have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hw1, abs_nonneg t]
    have hsum : 0 < Real.cos t + Real.sin t := by
      dsimp [t] at hc ht2 ⊢
      linarith [hs.1]
    have hpos : 0 ≤ 1 - (Real.cos t + Real.sin t) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).2]
    have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]
      simp [torusBaseE0, EuclideanSpace.norm_eq]
    rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg hpos]
    linarith
  have h2 : (euc4ToEuc2Prod z).2 = 0 := by
    ext i; fin_cases i; exact hA.1; exact hA.2
  have hsquare : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  rw [h2, norm_zero] at hsquare
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}

/-- Actual corner-chart obstruction, at every normal offset. -/
theorem cdxUltra25B_model_center_fibre_hits_sheet (m : Qv.Q.S.κ) (w : ClosedD2) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmModelMeridianB.framing (cdxUltra25B_diskCenter,w)) ∈
      Set.range (Qv.Q.S.F' (Qv.Q.S.whitneyPair m).firstDisc).core :=
  (Qv.Q.cornerChart m).planeA_subset ⟨_,cdxUltra25B_model_center_fibre_planeA w,rfl⟩

/-- A cap in the literal obstacle complement cannot retain any point of
the entire raw B central normal fibre. -/
theorem cdxUltra25B_cap_core_avoids_raw_center_fibre
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) (u : ClosedD2) (m : Qv.Q.S.κ) (w : ClosedD2) :
    C.disc.core u ≠ (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmModelMeridianB.framing (cdxUltra25B_diskCenter,w)) := by
  intro he
  have hSheet := cdxUltra25B_model_center_fibre_hits_sheet (Qv := Qv) m w
  have hObs : C.disc.core u ∈ stage3WhitneyObstacle P Qv.Q.S.F' := by
    rw [he]
    exact Or.inr (mem_iUnion.mpr ⟨(Qv.Q.S.whitneyPair m).firstDisc,hSheet⟩)
  exact Set.disjoint_left.mp C.disc.disjoint_K (C.disc.range_core_subset ⟨u,rfl⟩) hObs

#print axioms cdxUltra25B_diskCenter
#print axioms cdxUltra25B_model_center_fibre_planeA
#print axioms cdxUltra25B_model_center_fibre_hits_sheet
#print axioms cdxUltra25B_cap_core_avoids_raw_center_fibre
end Poincare4DModern.Core
