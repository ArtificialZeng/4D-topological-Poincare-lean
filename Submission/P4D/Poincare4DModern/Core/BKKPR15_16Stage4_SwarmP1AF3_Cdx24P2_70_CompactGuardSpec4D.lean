import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_69_ActualCompactGuardRooms4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Actual pre-Stage-1 compact annular clearing envelope. -/
structure Cdx24P2CompactGuardSpec (Qv : P1APreparedStage3Output_v5 η P)
    (Z_bdry : Set M) (l : Qv.Q.S.κ) where
  e : ℝ
  T : Set (Euc4 × ℝ × ℝ)
  V : Set M
  he : 0 < e
  he16 : cliffR0+2*e ≤ 1/16
  heR : e ≤ cliffR0/2
  hT : IsClosed T
  hV : IsOpen V
  hContact : Set.range (Qv.Q.S.whitney l).core ∩ sub24NarrowClosedShellUnion Qv ⊆ V
  hCover : V ⊆ Qv.swarmClosedTorusCarrier l ∪
    (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+e) T
  hOutStatic : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+4*e) T)
    (sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry)
  hOutImg : (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+4*e) T ⊆
    (Qv.Q.cornerChart l).chart.imgBall

namespace Cdx24P2CompactGuardSpec
variable {Z_bdry : Set M} {l : Qv.Q.S.κ} (G : Cdx24P2CompactGuardSpec Qv Z_bdry l)

def B_box : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+G.e) G.T

def B_out : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+4*G.e) G.T

lemma B_box_sub_B_out : G.B_box ⊆ G.B_out := by
  apply Set.image_mono
  intro z hz
  exact ⟨hz.1,hz.2.1.trans (by nlinarith [G.he,cliffR0_pos]),hz.2.2⟩

lemma B_box_sub_imgBall : G.B_box ⊆ (Qv.Q.cornerChart l).chart.imgBall :=
  G.B_box_sub_B_out.trans G.hOutImg

lemma B_box_isClosed : IsClosed G.B_box := by
  have h0 : 0 ≤ cliffR0+G.e := by linarith [G.he,cliffR0_pos]
  have h12 : cliffR0+G.e ≤ 1/12 := by linarith [G.he,G.he16]
  refine ((cdx24P2_radialSetPatch_compact h0 h12 G.hT).image_of_continuousOn
    (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono ?_)).isClosed
  intro z hz
  exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
    (cliffRhoSq_lt_bounds h0 (by linarith) hz.2.1).2.2.2.2)


lemma B_out_isClosed : IsClosed G.B_out := by
  have h0 : 0 ≤ cliffR0+4*G.e := by linarith [G.he,cliffR0_pos]
  have hR : 3*cliffR0 ≤ 1/12 := by
    have hsq : (3*cliffR0)^2 ≤ (1/12:ℝ)^2 := by rw [mul_pow,cliffR0_sq]; norm_num
    nlinarith [cliffR0_pos]
  have h12 : cliffR0+4*G.e ≤ 1/12 := by linarith [G.heR]
  refine ((cdx24P2_radialSetPatch_compact h0 h12 G.hT).image_of_continuousOn
    (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono ?_)).isClosed
  intro z hz
  exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
    (cliffRhoSq_lt_bounds h0 (by linarith) hz.2.1).2.2.2.2)

end Cdx24P2CompactGuardSpec

lemma cdx24P2_guardUnion_isClosed
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {Z_bdry : Set M} (G : ∀ l : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry l) :
    IsClosed (⋃ l, (G l).B_box) :=
  (hFull.cornerChart_lf.subset fun l => (G l).B_box_sub_imgBall).isClosed_iUnion fun l => (G l).B_box_isClosed

end
#print axioms Cdx24P2CompactGuardSpec.B_box_isClosed
#print axioms cdx24P2_guardUnion_isClosed
end Poincare4DModern.Core
