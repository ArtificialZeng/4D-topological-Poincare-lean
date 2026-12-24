import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_31_PostPass1ExactBridge4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

def cdx24P2QuarterModel (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0]

def cdx24P2ConvexQuarterGuard : Set (Euc 2) :=
  {u | ‖u‖ ^ 2 ≤ (25 / 128 : ℝ) ∧
    0 ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ (5 / 64 : ℝ)}

theorem cdx24P2_quarterModel_norms {u : Euc 2} (hu : ‖u‖ < 2) :
    ‖euc4FstCLM (cdx24P2QuarterModel u)‖ = 1 + (1 / 20 : ℝ) * u 0 ∧
    ‖euc4SndCLM (cdx24P2QuarterModel u)‖ = 1 + (1 / 20 : ℝ) * u 1 := by
  have hu0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu
  have hu1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu
  have hF : euc4FstCLM (cdx24P2QuarterModel u) =
      (1 + (1 / 20 : ℝ) * u 0) • torusBaseE0 := by
    ext i
    fin_cases i <;> simp [cdx24P2QuarterModel,euc4FstCLM,euc4ToEuc2Prod,torusBaseE0]
  have hS : euc4SndCLM (cdx24P2QuarterModel u) =
      (1 + (1 / 20 : ℝ) * u 1) • torusBaseE0 := by
    ext i
    fin_cases i <;> simp [cdx24P2QuarterModel,euc4SndCLM,euc4ToEuc2Prod,torusBaseE0]
  constructor
  · rw [hF,norm_smul,Real.norm_of_nonneg (by linarith [(abs_lt.mp hu0).1]),
      norm_torusBaseE0,mul_one]
  · rw [hS,norm_smul,Real.norm_of_nonneg (by linarith [(abs_lt.mp hu1).1]),
      norm_torusBaseE0,mul_one]

theorem cdx24P2_quarterModel_mem_closedBall4 {u : Euc 2} (hu : ‖u‖ < 2) :
    cdx24P2QuarterModel u ∈ Metric.closedBall (0 : Euc4) 4 := by
  have h0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu
  have h1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu
  obtain ⟨hF,hS⟩ := cdx24P2_quarterModel_norms hu
  let z := cdx24P2QuarterModel u
  have hdecomp : euc2ProdToEuc4 (euc4FstCLM z,euc4SndCLM z) = z :=
    euc2ProdToEuc4_euc4ToEuc2Prod z
  have hdist := s24c_euc2Prod_dist_le (euc4FstCLM z) (euc4SndCLM z) 0 0
  rw [hdecomp,show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 by
    ext i; fin_cases i <;> rfl,dist_zero_right,dist_zero_right,dist_zero_right] at hdist
  change ‖z‖ ≤ ‖euc4FstCLM (cdx24P2QuarterModel u)‖ + ‖euc4SndCLM (cdx24P2QuarterModel u)‖ at hdist
  rw [hF,hS] at hdist
  rw [mem_closedBall_zero_iff]
  change ‖z‖ ≤ 4
  linarith [(abs_lt.mp h0).2,(abs_lt.mp h1).2]

/-- On the exact affine Whitney-quarter chart, a narrow-shell contact
projects into a compact convex half-disc strip, not the whole body disc. -/
theorem cdx24P2_narrowShell_quarterModel_mem_convexGuard {u : Euc 2} (hu : ‖u‖ < 2)
    (h : cdx24P2QuarterModel u ∈ sub24ModelNarrowClosedShell) :
    u ∈ cdx24P2ConvexQuarterGuard := by
  obtain ⟨hF,hS⟩ := cdx24P2_quarterModel_norms hu
  have hr : cliffRhoSq (cdx24P2QuarterModel u) ≤ cliffR0 ^ 2 := h.1.1
  rw [cliffRhoSq,hF,hS,cliffR0_sq] at hr
  have hle := h.1.2.1
  rw [hF,hS] at hle
  have hd := h.2
  rw [hF,hS] at hd
  refine ⟨?_,by linarith,by linarith⟩
  rw [euc2_norm_sq_expand]
  nlinarith

theorem cdx24P2_convexQuarterGuard_compact : IsCompact cdx24P2ConvexQuarterGuard := by
  have hcl : IsClosed cdx24P2ConvexQuarterGuard := by
    unfold cdx24P2ConvexQuarterGuard
    exact (isClosed_le (continuous_norm.pow 2) continuous_const).inter
      ((isClosed_le continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).inter
       (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const))
  refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl ?_
  intro u hu
  rw [mem_closedBall_zero_iff]
  nlinarith [hu.1,norm_nonneg u]

theorem cdx24P2_convexQuarterGuard_convex : Convex ℝ cdx24P2ConvexQuarterGuard := by
  intro x hx y hy a b ha hb hab
  change ‖a • x + b • y‖ ^ 2 ≤ (25 / 128 : ℝ) ∧
    0 ≤ (a • x + b • y) 0 - (a • x + b • y) 1 ∧
    (a • x + b • y) 0 - (a • x + b • y) 1 ≤ (5 / 64 : ℝ)
  let c : ℝ := Real.sqrt (25 / 128)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = (25 / 128 : ℝ) := Real.sq_sqrt (by norm_num)
  have hx' : ‖x‖ ≤ c := by nlinarith [hx.1,norm_nonneg x]
  have hy' : ‖y‖ ≤ c := by nlinarith [hy.1,norm_nonneg y]
  have hn : ‖a • x + b • y‖ ≤ c := by
    have hh := norm_add_le (a • x) (b • y)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at hh
    have hle := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    rw [← add_mul,hab,one_mul] at hle
    exact hh.trans hle
  refine ⟨by nlinarith [norm_nonneg (a • x + b • y)],?_,?_⟩
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [mul_nonneg ha hx.2.1,mul_nonneg hb hy.2.1]
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,
      mul_le_mul_of_nonneg_left hy.2.2 hb]

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A genuine narrow-shell Whitney contact belongs to the corresponding
convex chart image. This is formulated with explicit exact quarter-chart data,
so it does not depend on any later strengthening of the Stage-3 export. -/
theorem cdx24P2_narrowShell_core_contact_in_convexGuard
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (D : EmbeddedDisc2D)
    (hCover : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
      x.1 ∈ D.openImg)
    (hChart : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      discCoreMap4D (Qv.Q.S.whitney l) (D.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u))
    (x : ClosedD2) (hx : (Qv.Q.S.whitney l).core x ∈ sub24NarrowClosedShellUnion Qv) :
    x.1 ∈ D.φ '' cdx24P2ConvexQuarterGuard := by
  obtain ⟨m,z,hz,he⟩ := Set.mem_iUnion.mp hx
  have hzcar : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier m :=
    s24cParTorusShell_sub_carrier Qv hLift m ⟨z,hz.1,he⟩
  by_cases hm : m = l
  · subst m
    obtain ⟨u,hu,huEq⟩ := D.maps_to.symm ▸ hCover x hzcar
    have hc := hChart u hu
    rw [huEq,discCoreMap4D_eq_core _ x] at hc
    have hEq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart l).scale_four.le
      (cdx24P2_quarterModel_mem_closedBall4 (mem_ball_zero_iff.mp hu))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelParTorusShell_subset_ball2 hz.1))) (hc.symm.trans he.symm)
    exact ⟨u,cdx24P2_narrowShell_quarterModel_mem_convexGuard (mem_ball_zero_iff.mp hu)
      (hEq.symm ▸ hz),huEq⟩
  · exact False.elim (Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hm)
      hzcar ⟨x,rfl⟩)

end
#print axioms cdx24P2_quarterModel_norms
#print axioms cdx24P2_quarterModel_mem_closedBall4
#print axioms cdx24P2_narrowShell_quarterModel_mem_convexGuard
#print axioms cdx24P2_convexQuarterGuard_compact
#print axioms cdx24P2_convexQuarterGuard_convex
#print axioms cdx24P2_narrowShell_core_contact_in_convexGuard
end Poincare4DModern.Core
