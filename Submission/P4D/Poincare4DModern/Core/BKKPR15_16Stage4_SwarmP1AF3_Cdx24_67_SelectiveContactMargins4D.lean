import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_66_SelectiveAnchorClearance4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

def cdx24WhitneyGuardContacts
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) : Set (Euc 2) :=
  parabLens2D ∩ (D.W i).wCore ⁻¹' cdx24ExactClosedParGuardUnion Qv

def cdx24WhitneyBHitParams
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) : Set (Euc 2) :=
  {p | ∃ k v, p ∈ parabLensInt2D ∧
    (D.W i).wCore p = (oc.toF3S2.clean.capB k).disc.core v}

theorem cdx24_whitneyBHitParams_finite
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) : (cdx24WhitneyBHitParams D i).Finite := by
  have hA_fin : {α : Sub24BaseCapIdx Qv | (Set.range (sub24_baseCap0 oc α).disc.core ∩
      (D.W i).wCore '' parabLens2D).Nonempty}.Finite :=
    (C0.hM0_lf.subset fun α => (sub24_baseCap0 oc α).disc.range_core_subset).finite_nonempty_inter_compact
      (v6attack_wCore_isCompact (D.W i))
  have hImg_fin := hA_fin.biUnion fun α _ => (D.hFin_M0 i α).image Prod.fst
  refine hImg_fin.subset ?_
  rintro p ⟨k,v,hp,he⟩
  refine Set.mem_biUnion (show (k,true) ∈ {α : Sub24BaseCapIdx Qv |
      (Set.range (sub24_baseCap0 oc α).disc.core ∩ (D.W i).wCore '' parabLens2D).Nonempty}
    from ⟨(D.W i).wCore p, ⟨v,he.symm⟩, ⟨p,⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩,rfl⟩⟩) ?_
  exact ⟨(p,v),⟨hp,he⟩,rfl⟩

/-- Actual offending domains are compactly supported in the strict interior,
separated from every B-hit parameter and the entire fixed boundary. -/
theorem cdx24_whitneyGuardContacts_compact_interior
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) :
    IsCompact (cdx24WhitneyGuardContacts D i) ∧
    cdx24WhitneyGuardContacts D i ⊆ parabLensInt2D ∩ (cdx24WhitneyBHitParams D i)ᶜ := by
  have hc : IsClosed (cdx24WhitneyGuardContacts D i) :=
    (v6attack_wCore_continuousOn (D.W i)).preimage_isClosed_of_isClosed
      isCompact_parabLens2D.isClosed (cdx24_exactClosedParGuardUnion_isClosed hFull)
  refine ⟨isCompact_parabLens2D.of_isClosed_subset hc Set.inter_subset_left,?_⟩
  rintro p ⟨hp,hG⟩
  refine ⟨?_,?_⟩
  · have hb : p ∉ parabLensBdry2D := fun hb =>
      Set.disjoint_left.mp (cdx24_innerWhitney_bdry_clear_exactGuard D i) ⟨p,hb,rfl⟩ hG
    refine ⟨lt_of_le_of_ne hp.1 (fun h => hb ⟨hp.1,Or.inl ?_⟩),?_,?_⟩
    · have hs : (p 0)^2 = 1 := by rw [← sq_abs,h]; norm_num
      linarith [hp.2.1,hp.2.2]
    · exact lt_of_le_of_ne hp.2.1 (fun he => hb ⟨hp.1,Or.inl he.symm⟩)
    · exact lt_of_le_of_ne hp.2.2 (fun he => hb ⟨hp.1,Or.inr he⟩)
  · rintro ⟨k,v,hp',he⟩
    exact cdx24_innerWhitney_hit_clear_exactGuard D
      ⟨(i,(k,true),p,v),hp',he⟩ hG

/-- A single positive domain margin works for ALL offending points on each
actual Whitney disc, simultaneously from both its boundary and its finitely
many B-interior hit parameters. It provides local room for further repair,
not a proof that those points can be removed. -/
theorem cdx24_whitneyGuardContacts_positive_margin
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) :
    ∃ a : ℝ, 0 < a ∧
      Metric.thickening a (cdx24WhitneyGuardContacts D i) ⊆
        parabLensInt2D ∩ (cdx24WhitneyBHitParams D i)ᶜ := by
  obtain ⟨hc,hsub⟩ := cdx24_whitneyGuardContacts_compact_interior hFull D i
  exact hc.exists_thickening_subset_open
    (isOpen_parabLensInt2D.sdiff (cdx24_whitneyBHitParams_finite D i).isClosed) hsub

end
#print axioms cdx24_whitneyBHitParams_finite
#print axioms cdx24_whitneyGuardContacts_compact_interior
#print axioms cdx24_whitneyGuardContacts_positive_margin
end Poincare4DModern.Core
