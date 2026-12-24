import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Literal radius-four corner-chart lift of the low-radius sweep

The full two-circle sweep, not just the exceptional meridian, lies inside
the actual chart and obeys both control budgets. All fixed lifted model
obstacles at every corner are avoided. No clearance of arbitrary modified
cap cores or independently supplied Stage-1 carriers is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Parameter domain of the full two-circle sweep. -/
def cdxUltra25_lowSweepDomain : Set (Euc2 × Euc2) :=
  sphere (0 : Euc2) 1 ×ˢ sphere (0 : Euc2) 1

/-- Complete sweep with the free first longitude. -/
def cdxUltra25_lowSweepSet (α : ℝ) : Set Euc4 :=
  cdxUltra25_lowSweep α '' cdxUltra25_lowSweepDomain

theorem cdxUltra25_lowSweepSet_sub_ball4 (α : ℝ) :
    cdxUltra25_lowSweepSet α ⊆ ball (0 : Euc4) 4 := by
  rintro _ ⟨u, hu, rfl⟩
  exact cdxUltra25_lowSweep_ball4 α u (mem_sphere_zero_iff_norm.mp hu.1)
    (mem_sphere_zero_iff_norm.mp hu.2)

section Lift
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)

/-- Radius-four version of the fixed-model disjoint-image transfer.
The source need not fit inside the smaller radius-two ball. -/
theorem cdxUltra25_corner_lift4_disjoint
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m n : Qv.Q.S.κ) {S Z : Set Euc4}
    (hS : S ⊆ closedBall (0 : Euc4) 4)
    (hZ : Z ⊆ closedBall (0 : Euc4) 4)
    (hDisj : Disjoint S Z) :
    Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' S)
      ((Qv.Q.cornerChart n).chart.scaledEmbed '' Z) := by
  rw [Set.disjoint_left]
  rintro x ⟨z,hz,he⟩ ⟨w,hw,he'⟩
  by_cases hmn : m = n
  · subst n
    have heq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart m).scale_four.le (hS hz) (hZ hw) (he.trans he'.symm)
    exact Set.disjoint_left.mp hDisj (heq ▸ hz) hw
  · exact Set.disjoint_left.mp (hCorner_pw hmn)
      ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart m).scale_four.le ⟨z,hS hz,he⟩)
      ((Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart n).scale_four.le ⟨w,hZ hw,he'⟩)

theorem cdxUltra25_lowSweep_lift_injOn (m : Qv.Q.S.κ) (α : ℝ) :
    InjOn ((Qv.Q.cornerChart m).chart.scaledEmbed ∘ cdxUltra25_lowSweep α)
      cdxUltra25_lowSweepDomain := by
  intro p hp q hq h
  exact cdxUltra25_lowSweep_injOn α hp hq
    ((Qv.Q.cornerChart m).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart m).scale_four.le
      (Metric.ball_subset_closedBall (cdxUltra25_lowSweepSet_sub_ball4 α ⟨p,hp,rfl⟩))
      (Metric.ball_subset_closedBall (cdxUltra25_lowSweepSet_sub_ball4 α ⟨q,hq,rfl⟩)) h)

/-- The actual lifted two-circle parametrization is continuous on its
compact domain and injective there. -/
theorem cdxUltra25_lowSweep_lift_embedding (m : Qv.Q.S.κ) (α : ℝ) :
    IsEmbedding (fun p : cdxUltra25_lowSweepDomain =>
      (Qv.Q.cornerChart m).chart.scaledEmbed (cdxUltra25_lowSweep α p.1)) := by
  have hDom : IsCompact cdxUltra25_lowSweepDomain :=
    (isCompact_sphere (0 : Euc2) 1).prod (isCompact_sphere (0 : Euc2) 1)
  let : CompactSpace cdxUltra25_lowSweepDomain := isCompact_iff_compactSpace.mp hDom
  have hCo : Continuous (fun p : cdxUltra25_lowSweepDomain => cdxUltra25_lowSweep α p.1) :=
    (cdxUltra25_lowSweep_contDiff α).continuous.comp continuous_subtype_val
  have hCo' : Continuous (fun p : cdxUltra25_lowSweepDomain =>
      (Qv.Q.cornerChart m).chart.scaledEmbed (cdxUltra25_lowSweep α p.1)) :=
    ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn
      (Qv.Q.cornerChart m).scale_four.le).comp_continuous hCo
      (fun p => Metric.ball_subset_closedBall
        (cdxUltra25_lowSweepSet_sub_ball4 α ⟨p.1,p.2,rfl⟩))
  exact (hCo'.isClosedEmbedding (fun p q hpq => Subtype.ext
    (cdxUltra25_lowSweep_lift_injOn Qv m α p.2 q.2 hpq))).isEmbedding

/-- Actual full sweep: both strict budgets, all original body thickenings,
full prepared A/B attaching regions, all lifted canonical parallel tori,
exact fixed neck/slab, lifted crescents and raw model A framings. This is
a statement only about the indicated fixed geometry; not pushed cap data. -/
theorem cdxUltra25_lowSweep_lift_clear_fixed
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (α : ℝ) :
    let A := (Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α
    A ⊆ (Qv.Q.cornerChart m).chart.imgBall ∧
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A ∧
    (∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capAIdx Qv n)).map)) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    (∀ n (sgn : Bool) {a ρ : ℝ} (ha : |a| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32),
        Disjoint A ((SwarmV5.swarmLiftParTorus Qv hLift n sgn ha hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
    (∀ n, Disjoint A (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n)) ∧
    (∀ n, Disjoint A ((Qv.Q.cornerChart n).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
    (∀ n, Disjoint A ((Qv.Q.cornerChart n).chart.scaledEmbed '' Set.range swarmModelMeridianA.framing)) := by
  intro A
  let S := cdxUltra25_lowSweepSet α
  have hS : S ⊆ closedBall (0 : Euc4) 4 :=
    (cdxUltra25_lowSweepSet_sub_ball4 α).trans Metric.ball_subset_closedBall
  have hA_sub : A ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rintro _ ⟨z,hz,rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart m).scale_four.le ⟨z,hS hz,rfl⟩
  have hDisj (Z : Set Euc4) (hZ : Z ⊆ ball (0 : Euc4) 2)
      (hClear : Disjoint S Z) (n : Qv.Q.S.κ) :
      Disjoint A ((Qv.Q.cornerChart n).chart.scaledEmbed '' Z) :=
    cdxUltra25_corner_lift4_disjoint Qv hCorner_pw m n hS
      (hZ.trans ((Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall)) hClear
  have hFix {z : Euc4} (hz : z ∈ S) (sgn : Bool) {a ρ : ℝ}
      (ha : |a| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
      z ∉ swarmModelStage.toThickened.thickening ∧
      z ∉ swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D ∧
      z ∉ Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map ∧
      z ∉ v0ModelNeckAndSlab ∧ z ∉ v0ModelArchedCrescent ∧
      z ∉ Set.range swarmModelMeridianA.framing ∧ z ∉ PlaneA ∧ z ∉ PlaneB ∧
      z ∉ ModelWhitneyQuarter := by
    obtain ⟨p,hp,rfl⟩ := hz
    exact cdxUltra25_lowSweep_clear_fixedModel α p
      (mem_sphere_zero_iff_norm.mp hp.1) (mem_sphere_zero_iff_norm.mp hp.2) sgn ha hρ0 hρ
  have hFixDefault {z : Euc4} (hz : z ∈ S) :=
    hFix hz false (a := 0) (ρ := 1/32) (by norm_num) (by norm_num) le_rfl
  have hBody : ∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening := by
    intro n
    rw [hLift.body_thickening_eq n]
    exact hDisj _ swarmModelStage_thickening_subset_ball2
      (Set.disjoint_left.mpr fun _ hz => (hFixDefault hz).1) n
  have hBud := cdx25p1_corner_chart_budget_v4 Qv m hA_sub
  refine ⟨hA_sub,hBud.1,hBud.2,hBody,
    fun n => (hBody n).mono_right ((Qv.Q.transverseSurface n).body.basisA_subset _),
    fun n => (hBody n).mono_right ((Qv.Q.transverseSurface n).body.basisB_subset _), ?_, ?_, ?_, ?_⟩
  · intro n sgn a ρ ha hρ0 hρ
    have hSub : (SwarmV5.swarmLiftParTorus Qv hLift n sgn ha hρ0 hρ).torusMap '' swarmFullThickTorus4D ⊆
        (Qv.Q.cornerChart n).chart.scaledEmbed '' (swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hParBall : swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D ⊆ ball (0 : Euc4) 2 := by
      rintro _ ⟨z,hz,rfl⟩
      exact swarmParTorusMap_mem_ball2 sgn ha hρ0 hρ hz
    have hParDisj : Disjoint S (swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D) :=
      Set.disjoint_left.mpr fun _ hz => (hFix hz sgn ha hρ0 hρ).2.1
    exact (hDisj _ hParBall hParDisj n).mono_right hSub
  · intro n
    have hSub : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n ⊆
        (Qv.Q.cornerChart n).chart.scaledEmbed '' v0ModelNeckAndSlab := by
      rintro _ (⟨u,hu,rfl⟩ | ⟨w,hw,rfl⟩)
      · exact ⟨_,Or.inl ⟨u,hu,rfl⟩,rfl⟩
      · exact ⟨w,Or.inr hw,rfl⟩
    exact (hDisj v0ModelNeckAndSlab (fun _ hz => v0ModelNeckAndSlab_subset_ball2 hz)
      (Set.disjoint_left.mpr fun _ hz => (hFixDefault hz).2.2.2.1) n).mono_right hSub
  · intro n
    exact hDisj v0ModelArchedCrescent (fun _ hz => (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1)
      (Set.disjoint_left.mpr fun _ hz => (hFixDefault hz).2.2.2.2.1) n
  · intro n
    exact hDisj (Set.range swarmModelMeridianA.framing) swarmModelMeridianA_framing_subset_ball2
      (Set.disjoint_left.mpr fun _ hz => (hFixDefault hz).2.2.2.2.2.1) n

end Lift

#print axioms cdxUltra25_lowSweepSet_sub_ball4
#print axioms cdxUltra25_corner_lift4_disjoint
#print axioms cdxUltra25_lowSweep_lift_injOn
#print axioms cdxUltra25_lowSweep_lift_embedding
#print axioms cdxUltra25_lowSweep_lift_clear_fixed

end Poincare4DModern.Core
