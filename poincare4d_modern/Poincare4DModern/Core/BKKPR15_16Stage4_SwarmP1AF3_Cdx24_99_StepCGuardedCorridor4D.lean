import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_98_GuardedStepDCorridorSweep4D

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

/-- Route selection now takes place on the continuous Step-C filling,
before any finite transverse Whitney-core intersections are chosen. -/
theorem cdx24_exists_E1_guarded_of_stepC_vertical
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hK : IsClosed K_par) (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SC : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hVert : ∀ i p, p ∈ parabLens2D →
      SC.f_core i p ∈ (⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 oc (k,true)).disc.core) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        SC.f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    ∃ D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par,
      Cdx24GuardedBhitStep Qv hLift oc S1 Z_slab C0 B D := by
  obtain ⟨SD,hRoute⟩ := cdx24_stepD_finWhitney_corridor_sweep
    Qv hLift hFull oc S1 C0 B hK SC (cdx24ExactClosedParGuardUnion Qv)
      (cdx24_exactClosedParGuardUnion_isClosed hFull) hVert
  exact cdx24_exists_E1_guarded_transition_of_stepD_reference hFull hClear hK hKsub SD hRoute

/-- Continuous route criterion suffices to select the exact frozen separated
caps, including the all-parameter B-core clearance. No arbitrary E.1
family is passed to a restoration procedure. -/
theorem cdx24_exact_sep_of_stepC_vertical
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hK : IsClosed K_par) (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SC : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hVert : ∀ i p, p ∈ parabLens2D →
      SC.f_core i p ∈ (⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 oc (k,true)).disc.core) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        SC.f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨D,hD⟩ := cdx24_exists_E1_guarded_of_stepC_vertical hFull hClear hK hKsub SC hVert
  obtain ⟨E2,hE2⟩ := cdx24_stepE2_of_guardedBhitStep Qv hLift oc S1 Z_slab
    hZsl_cl hZsl_disj C0 B D hD
  apply cdx24_stepF_exact_of_MB_clear Qv hLift hFull oc S1 hClear C0 B hK D E2
  intro k l sgn a ρ ha0 ha hρ0 hρ
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ hy
  rcases hE2 k u with he | hm
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn ha0 ha hρ0 hρ)
      ⟨u,he.symm⟩ hy
  · apply hm
    obtain ⟨z,hz,heq⟩ := hy
    rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le ha0 ha) hρ0 (extra05_rho_le_32_of_le ha hρ)).torusMap_eq] at heq
    exact Set.mem_iUnion.mpr ⟨l,_,⟨sgn,a,ρ,ha0,ha,hρ0,hρ,z,hz,rfl⟩,heq⟩

end
#print axioms cdx24_exists_E1_guarded_of_stepC_vertical
#print axioms cdx24_exact_sep_of_stepC_vertical
end Poincare4DModern.Core
