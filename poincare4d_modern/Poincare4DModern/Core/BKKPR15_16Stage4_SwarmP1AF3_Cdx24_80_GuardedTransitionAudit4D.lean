import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_79_GuardedStepExactLeaf4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

/-- The old whole-tube condition really implies the new transition interface.
For A hits the old transition is usable without any protection premise. -/
theorem cdx24_guardedBhitStep_of_tubes
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hK : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hTube : ∀ h : Sub24E2PHitIdx D, h.1.2.1.2 = true →
      Disjoint ((D.W h.1.1).Ψ_W '' Metric.thickening (D.W h.1.1).r_W parabLens4D)
        (cdx24FullParUnion Qv)) :
    Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  intro δ_s hδs_pos hδs_str hδs_rtop hF e n St h he
  obtain ⟨St',hM,hKF⟩ := sub24_e2p_push_step_at Qv hLift hFull oc S1 Z_slab C0 B
    hK D δ_s hδs_pos hδs_str hδs_rtop hF e n St h he
  refine ⟨St',hM,hKF,fun hb => ?_⟩
  exact (hTube h hb).mono_left (Set.subset_union_left.trans
    (St'.hKF_sub_W h (by omega)))

/-- On actual Step E.1 data the shadow is compact and every hit outside it
has the exact vertical guard clearance needed by the local arc engine. -/
theorem cdx24_actualHit_verticalGuard_of_shadow_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) :
    IsCompact (cdx24VerticalShadow (cdx24WhitneyGuardContacts D i)) ∧
      ∀ p ∈ parabLensInt2D, p ∉ cdx24VerticalShadow (cdx24WhitneyGuardContacts D i) →
        ∀ τ ∈ Icc (0 : ℝ) 1,
          (D.W i).wCore (parabGuidingArcDiffeo (p 0) (p 1) 0
            (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ cdx24ExactClosedParGuardUnion Qv := by
  have hG := (cdx24_whitneyGuardContacts_compact_interior hFull D i).1
  refine ⟨cdx24_verticalShadow_compact hG,?_⟩
  intro p hp hs τ ht hg
  let q := parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ),τ])
  have hq : q ∈ parabLens2D := by
    have hL : 0 ≤ p 1 - (p 0 ^ 2 - 1) := sub_nonneg.mpr hp.2.1.le
    have h0 : q 0 = p 0 := by simp [q,parabGuidingArcDiffeo]
    have h1 : q 1 = p 0 ^ 2 - 1 + τ * (p 1 - (p 0 ^ 2 - 1)) := by
      simp [q,parabGuidingArcDiffeo]
    refine ⟨by rw [h0]; exact hp.1.le,?_,?_⟩
    · rw [h0,h1]
      linarith [mul_nonneg ht.1 hL]
    · rw [h0,h1]
      linarith [mul_nonneg (sub_nonneg.mpr ht.2) hL,hp.2.2]
  exact ((cdx24_vertical_guiding_clear_iff Set.inter_subset_left hp).2 hs) τ ht ⟨hq,hg⟩

end
#print axioms cdx24_guardedBhitStep_of_tubes
#print axioms cdx24_actualHit_verticalGuard_of_shadow_clear
end Poincare4DModern.Core
