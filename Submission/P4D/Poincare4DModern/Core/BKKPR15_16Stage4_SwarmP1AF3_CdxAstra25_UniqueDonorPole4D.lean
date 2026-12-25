import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RetainedTransverseHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Intersection parameters of the entire unpunctured donor torus core
with the Whitney sheets before and after excision. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function SwarmV5
open scoped Manifold ContDiff Classical
open Poincare4DModern.DiffTop

open private s1_torusChordMap_zero from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Every contact with any Whitney sheet projects to one angular point,
on the donor's own label. This holds on the full normal disk. -/
theorem cdxAstra25_full_donor_hit_angles
    {k m : Qv.Q.S.κ} {α ρ : ℝ} {ha : |α| ≤ 1/16} {hr : 0 < ρ} {hr' : ρ ≤ 1/32}
    {sgn : Bool} (T : SwarmV5.SwarmLiftedParallelTorus Qv k sgn α ρ ha hr hr')
    (θ φ : BoundaryS1) (v : ClosedD2) (z : ClosedD2)
    (hh : (Qv.Q.S.whitney m).core z = T.torusMap (torusThickMap θ.1 φ.1 v.1)) :
    m = k ∧ θ.1 = torusBaseE0 ∧ φ.1 = torusBaseE0 := by
  -- `u` is a plain variable here, so that comparisons never unfold the torus map.
  obtain ⟨u,hud⟩ : ∃ u, u = torusThickMap θ.1 φ.1 v.1 := ⟨_,rfl⟩
  rw [← hud] at hh
  have hθ := mem_sphere_zero_iff_norm.mp θ.2
  have hφ := mem_sphere_zero_iff_norm.mp φ.2
  have hv := mem_closedBall_zero_iff.mp v.2
  have hu : u ∈ swarmFullThickTorus4D := by rw [hud]; exact ⟨_,_,_,hθ,hφ,hv,rfl⟩
  have hw : T.torusMap u ∈ Set.range (Qv.Q.S.whitney m).core := ⟨z,hh⟩
  have hmk : m = k := by
    by_contra hn
    exact disjoint_left.mp (T.disjoint_foreign_whitney m hn) ⟨u,hu,rfl⟩ hw
  subst m
  obtain ⟨w,⟨hwQ,hw4⟩,he⟩ := Qv.body_own_whitney_model k
    ⟨hw,T.subset_body_union_puncture ⟨u,hu,rfl⟩⟩
  rw [T.torusMap_eq] at he
  have he' := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hw4
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (swarmParTorusMap_mem_ball2 sgn ha hr hr' hu))) he
  rw [he',hud] at hwQ
  exact ⟨rfl,(swarmParTorusMap_mem_whitneyQuarter_iff sgn ha hr hr' hθ hφ hv).mp hwQ⟩

/-- For sufficiently small positive offsets the complete donor zero sheet
has exactly one ordered intersection with the Whitney family. Its actual
retained parameter and its transversality work at all allowed widths. -/
theorem cdxAstra25_unique_transverse_retained_pole
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    ∃ d > (0 : ℝ), ∀ α ∈ Ioc (0 : ℝ) d, ∃ z : ClosedD2,
      (∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖z.1 - (S1.C k).u j‖) ∧
      ∀ (ρ : ℝ) (hr : 0 < ρ) (hr' : ρ ≤ 1/32) (ha : |α| ≤ 1/16)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv k false α ρ ha hr hr'),
        (Qv.Q.S.whitney k).core z = T.torusMap (torusChordMap 0) ∧
        IsManifoldTransverseAt 4
          (fun q : Euc 2 => T.torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
          (discCoreMap4D (Qv.Q.S.whitney k)) 0 z.1 ∧
        ∀ (m : Qv.Q.S.κ) (u : ClosedD2) (θ φ : BoundaryS1),
          (Qv.Q.S.whitney m).core u = T.torusMap (torusThickMap θ.1 φ.1 0) ↔
            m = k ∧ u = z ∧ θ.1 = torusBaseE0 ∧ φ.1 = torusBaseE0 := by
  obtain ⟨a,ha,h⟩ := cdxAstra25_retained_transverse_donor_cutoff S1 k
  obtain ⟨b,hb,hcut⟩ := cdxAstra25_donor_hits_avoid_closed_excision S1 k
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro α hα
  obtain ⟨z,hg,hz⟩ := h α ⟨hα.1,hα.2.trans (min_le_left ..)⟩
  refine ⟨z,hg,?_⟩
  intro ρ hr hr' ha' T
  let T₀ := SwarmV5.swarmLiftParTorus Qv hLift k false ha' hr hr'
  have ht : T₀.torusMap = T.torusMap := funext fun u => (T₀.torusMap_eq u).trans (T.torusMap_eq u).symm
  obtain ⟨he,_,htr⟩ := hz ρ hr hr' ha'
  change _ = T₀.torusMap (torusChordMap 0) at he
  change IsManifoldTransverseAt 4 (fun q : Euc 2 => T₀.torusMap _) _ _ _ at htr
  rw [ht] at he htr
  refine ⟨he,htr,?_⟩
  intro m u θ φ
  constructor
  · intro hh
    obtain ⟨rfl,hθ,hφ⟩ := cdxAstra25_full_donor_hit_angles T θ φ
      ⟨0,mem_closedBall_self zero_le_one⟩ u hh
    rw [hθ,hφ,← s1_torusChordMap_zero] at hh
    have hu := hcut false ha' hr hr' T ((abs_of_pos hα.1).trans_le (hα.2.trans (min_le_right ..))) u hh
    let p (x : ClosedD2) : StandardHandle := (x,⟨0,mem_closedBall_self zero_le_one⟩)
    have hp := ((S1.B.base _).chartOK (S1.ρ _)).2.2.2.2.1
      ⟨p u,fun j => (hu j).le,rfl⟩ ⟨p z,fun j => (hg j).le,rfl⟩
      ((S1.B.swarmF_core_eq S1.ρ _ u).trans ((hh.trans he.symm).trans (S1.B.swarmF_core_eq S1.ρ _ z).symm))
    exact ⟨rfl,congrArg Prod.fst (isEmbedding_handleToEuc4.injective hp),hθ,hφ⟩
  · rintro ⟨rfl,rfl,hθ,hφ⟩
    rwa [hθ,hφ,← s1_torusChordMap_zero]

#print axioms cdxAstra25_full_donor_hit_angles
#print axioms cdxAstra25_unique_transverse_retained_pole
end Poincare4DModern.Core
