import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_84_ActualShadowTransition4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_88_CompactSlopeShadow4D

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

/-- The exact geometric test for an actual B hit is a proper compact
slope shadow. Either an interior or a limiting corner route suffices.
This criterion is on the actual E.1 family, not on arbitrary output caps. -/
theorem cdx24_actualBhit_reference_iff_proper_shadow
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (h : Sub24E2PHitIdx D) :
    (∃ c : ℝ, |h.1.2.2.1 0+c| < 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        (D.W h.1.1).wCore (parabGuidingArcDiffeo
          (h.1.2.2.1 0) (h.1.2.2.1 1) c
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) ↔
    ¬ {c : ℝ | |h.1.2.2.1 0+c| ≤ 1} ⊆
      cdx24BlockedGuidingSlopes h.1.2.2.1 (cdx24WhitneyGuardContacts D h.1.1) := by
  let p := h.1.2.2.1
  let G := cdx24WhitneyGuardContacts D h.1.1
  have hGc : IsClosed G := (cdx24_whitneyGuardContacts_compact_interior hFull D h.1.1).1.isClosed
  constructor
  · rintro ⟨c,hc,href⟩ hsub
    obtain ⟨_,t,ht,hg⟩ := hsub (show c ∈ {c : ℝ | |p 0+c| ≤ 1} from hc.le)
    exact href t ht hg.2
  · intro hNot
    obtain ⟨c₀,hc₀,hcn⟩ := Set.not_subset.mp hNot
    obtain ⟨c,hc,hcG⟩ := cdx24_exists_strictSlope_of_corner_clear p hGc c₀ hc₀
      (fun t ht hg => hcn ⟨hc₀,t,ht,hg⟩)
    refine ⟨c,hc,fun t ht hg => hcG t ht ?_⟩
    exact ⟨(cdx24_guidingSlope_geometry h.2.1 hc).1 t ht,hg⟩

/-- Actual Step-E.2 construction from the exact compact slope-shadow
test at each B hit. The existing driver 77 and exact Step F need no
changes once this local condition is delivered by E.1. -/
theorem cdx24_guardedBhitStep_of_proper_slope_shadow
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hK : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hShadow : ∀ h : Sub24E2PHitIdx D, h.1.2.1.2 = true →
      ¬ {c : ℝ | |h.1.2.2.1 0+c| ≤ 1} ⊆
        cdx24BlockedGuidingSlopes h.1.2.2.1 (cdx24WhitneyGuardContacts D h.1.1)) :
    Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  apply cdx24_guardedBhitStep_of_reference_clear hFull hK D
  intro h hb
  exact (cdx24_actualBhit_reference_iff_proper_shadow hFull D h).2 (hShadow h hb)

end
#print axioms cdx24_actualBhit_reference_iff_proper_shadow
#print axioms cdx24_guardedBhitStep_of_proper_slope_shadow
end Poincare4DModern.Core
