import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_83_GuardedVerticalTransition4D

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

/-- Any admissible reference guiding arc for each actual B hit now
supplies the full native E.2 transition, not merely a local disc move. -/
theorem cdx24_guardedBhitStep_of_reference_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hK : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hRef : ∀ h : Sub24E2PHitIdx D, h.1.2.1.2 = true →
      ∃ c : ℝ, |h.1.2.2.1 0+c| < 1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          (D.W h.1.1).wCore (parabGuidingArcDiffeo
            (h.1.2.2.1 0) (h.1.2.2.1 1) c
            (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  intro δ_s hp hs hr hF e n St h he
  exact cdx24_e2p_push_step_at_reference_guard Qv hLift hFull oc S1 Z_slab C0 B
    hK D δ_s hp hs hr hF e n St h he (hRef h)

/-- The selected vertical route condition actually supplies the native
E.2 transition on all legal states, even when the entire Whitney tube
is not protected. No restriction is imposed on A-hit guiding arcs. -/
theorem cdx24_guardedBhitStep_of_vertical_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hK : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hVert : ∀ h : Sub24E2PHitIdx D, h.1.2.1.2 = true →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        (D.W h.1.1).wCore (parabGuidingArcDiffeo
          (h.1.2.2.1 0) (h.1.2.2.1 1) 0
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  apply cdx24_guardedBhitStep_of_reference_clear hFull hK D
  intro h hb
  exact ⟨0,by simpa using h.2.1.1,hVert h hb⟩

/-- This is the actual E.1 parameter-space condition remaining after the
local transition replay: each B-hit parameter must avoid the compact
vertical shadow for its own Whitney disc. -/
theorem cdx24_guardedBhitStep_of_shadow_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hK : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hShadow : ∀ i, Disjoint (cdx24WhitneyBHitParams D i)
      (cdx24VerticalShadow (cdx24WhitneyGuardContacts D i))) :
    Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  apply cdx24_guardedBhitStep_of_vertical_clear hFull hK D
  intro h hb
  apply (cdx24_actualHit_verticalGuard_of_shadow_clear hFull D h.1.1).2
    h.1.2.2.1 h.2.1
  apply Set.disjoint_left.mp (hShadow h.1.1)
  rcases h with ⟨⟨i,⟨k,b⟩,p,v⟩,hp,he⟩
  change b = true at hb
  subst b
  exact ⟨k,v,hp,he⟩

end
#print axioms cdx24_guardedBhitStep_of_reference_clear
#print axioms cdx24_guardedBhitStep_of_vertical_clear
#print axioms cdx24_guardedBhitStep_of_shadow_clear
end Poincare4DModern.Core
