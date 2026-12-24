import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_59_LocalRadialClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_52_ActualLocalBallClassification4D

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

/-- An arbitrary ambient open neighborhood of an actual carrier-frontier
point contains the entire swept exterior radial patch, and a smaller
open room whose noncarrier part belongs to the inner patch. -/
theorem cdx24P2_exists_frontier_radialRoom
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) {y : M}
    (hy : y ∈ frontier (Qv.swarmClosedTorusCarrier k))
    (O : Set M) (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ (z : Euc4) (e d : ℝ) (V : Set M),
      0 < e ∧ 0 < d ∧ cliffR0 + 2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧
      IsOpen V ∧ y ∈ V ∧ V ⊆ O ∧
      V ⊆ Qv.swarmClosedTorusCarrier k ∪
        (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+e) d ∧
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d ⊆ O := by
  let C := (Qv.Q.cornerChart k).chart
  have hR := (Qv.Q.cornerChart k).scale_four
  have hcar := sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift k
  rw [frontier, (Qv.swarm_closed_torus_carrier_compact k).isClosed.closure_eq] at hy
  have hyCar := hy.1
  rw [hcar] at hyCar
  obtain ⟨z,hz,rfl⟩ := hyCar
  have hz4 : z ∈ Metric.ball (0:Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2
  have hEq : cliffRhoSq z = cliffR0^2 := by
    refine le_antisymm hz (le_of_not_gt fun hlt => ?_)
    let G : Set Euc4 := {w | cliffRhoSq w < cliffR0^2} ∩ Metric.ball 0 4
    have hG : IsOpen G := (isOpen_lt continuous_cliffRhoSq continuous_const).inter Metric.isOpen_ball
    have hGim : IsOpen (C.scaledEmbed '' G) := isOpen_scaledEmbed_image hR hG inter_subset_right
    have hGsub : C.scaledEmbed '' G ⊆ Qv.swarmClosedTorusCarrier k := by
      rw [hcar]
      exact Set.image_mono (fun w (hw : w ∈ G) => (show cliffRhoSq w < cliffR0^2 from hw.1).le)
    exact hy.2 ((interior_maximal hGsub hGim) ⟨z,⟨hlt,hz4⟩,rfl⟩)
  let U : Set Euc4 := Metric.ball 0 4 ∩ C.scaledEmbed ⁻¹' O
  have hU : IsOpen U :=
    ((C.scaledEmbed_continuousOn hR.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball hO
  obtain ⟨e,d,he,hd,he16,heR,hPatch,V,hV,hzV,hInner⟩ :=
    cdx24P2_exists_local_radialPatch z hEq U hU ⟨hz4,hyO⟩
  let W := C.scaledEmbed '' (V ∩ U)
  have hW : IsOpen W := isOpen_scaledEmbed_image hR (hV.inter hU)
    (inter_subset_right.trans inter_subset_left)
  refine ⟨z,e,d,W,he,hd,he16,heR,hW,⟨z,⟨hzV,hz4,hyO⟩,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hw.2.2
  · rintro _ ⟨w,hw,rfl⟩
    by_cases h : cliffRhoSq w ≤ cliffR0^2
    · left; rw [hcar]; exact ⟨w,h,rfl⟩
    · right; exact ⟨w,hInner w hw.1 (le_of_lt (lt_of_not_ge h)),rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (hPatch hw).2

end
#print axioms cdx24P2_exists_frontier_radialRoom
end Poincare4DModern.Core
