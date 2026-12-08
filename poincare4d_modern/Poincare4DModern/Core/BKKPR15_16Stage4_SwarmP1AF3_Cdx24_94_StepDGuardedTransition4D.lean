import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_89_ActualSlopeTransition4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_93_E1GuardInvariantFamily4D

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

/-- The actual E.1 selection and all E.2 state transitions are executable
from the guard-clear reference-arc condition on Step D alone. The
annulus pull-in does not change either the contact set or the B hits. -/
theorem cdx24_exists_E1_guarded_transition_of_stepD_reference
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hK : IsClosed K_par) (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SD : S24CStepDFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hRef : ∀ i k p (v : ClosedD2), p ∈ parabLensInt2D →
      (SD.W i).wCore p = (sub24_baseCap0 oc (k,true)).disc.core v →
      ∃ c : ℝ, |p 0+c| < 1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          (SD.W i).wCore (parabGuidingArcDiffeo (p 0) (p 1) c
            (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    ∃ D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par,
      Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  obtain ⟨D,hGuard,hB⟩ := cdx24_pullIn_outerAnnulus_hits_guard_invariant
    Qv hLift hFull oc S1 hClear C0 B hK hKsub SD
  let D' := sub24_innerHits_to_s24c D
  refine ⟨D',cdx24_guardedBhitStep_of_reference_clear hFull hK D' ?_⟩
  intro h hb
  rcases h with ⟨⟨i,⟨k,b⟩,p,v⟩,hp,he⟩
  change b=true at hb
  subst b
  obtain ⟨c,hc,hcG⟩ := hRef i k p v hp ((hB i k p v).1 he)
  exact ⟨c,hc,fun t ht hg => hcG t ht ((hGuard i _).1 hg)⟩

end
#print axioms cdx24_exists_E1_guarded_transition_of_stepD_reference
end Poincare4DModern.Core
