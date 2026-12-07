import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_05_AuditFrozenFactory4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_03B_Prop181Step0Close4D

/-!
# Prepared-input characterization of the frozen Piece 1 obstruction

The earlier obstruction uses an admissible Prop. 18.1 Step-0 instance.
The compiled height-five, six-level, shrink, Stage-0 and Step-0 constructors
eliminate all these additional witness requirements. The literal Piece 1
proposition is equivalent to emptiness of the outer index for every prepared
input, independently of its hypothetical surgery output.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Even a prepared input, before height raising, suffices to derive the
empty-index consequence of literal Piece 1. All intervening witnesses
are provided by compiled unconditional constructors. -/
theorem cdxS1_piece1V2_index_isEmpty_of_prepared
    (hP1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) : IsEmpty OG.κ := by
  obtain ⟨H5⟩ := swarm_p1b_step1_uncond ε P OG D
  obtain ⟨C1⟩ := p1bStep2V2_step2_uncond ε P OG D H5
  obtain ⟨C1', hCol, _⟩ := p1bStep3_shrink_C1_collarAndL C1
  obtain ⟨S0⟩ := p1bStep3_build_stage0 C1'
  obtain ⟨P0⟩ := p1bStep3_uniDrv_prop181_step0_uncond ε P OG D H5 C1' hCol S0
  obtain ⟨P1⟩ := hP1 ε P OG D H5 C1' hCol S0 P0
  exact cdxS1_piece1V2_index_isEmpty P1

/-- Exact equivalence at the universal-proposition level, with no need for
an externally supplied Step-0 witness on the right-hand side. -/
theorem cdxS1_piece1V2_iff_all_prepared_indices_empty :
    P1BStep3Step1Piece1V2_MinusR6AndDuals ↔
      ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
        (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
        (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
        (_D : P1BDirectPreparedData ε P OG), IsEmpty OG.κ := by
  constructor
  · intro h ε M _ _ _ _ r δ_geom K ι P OG D
    exact cdxS1_piece1V2_index_isEmpty_of_prepared h ε P OG D
  · intro h ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 _hCol S0 P0
    exact (cdxS1_piece1V2_data_iff_isEmpty P0).mpr (h ε P OG D)

/-- A single tower in any prepared input is sufficient to refute the
frozen universal Piece 1 statement. No concrete global prepared input
is asserted by this theorem. -/
theorem cdxS1_piece1V2_refuted_on_nonempty_prepared
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (k : OG.κ) :
    ¬ P1BStep3Step1Piece1V2_MinusR6AndDuals := by
  intro h
  exact (cdxS1_piece1V2_index_isEmpty_of_prepared h ε P OG D).false k

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_piece1V2_index_isEmpty_of_prepared
#print axioms Poincare4DModern.Core.cdxS1_piece1V2_iff_all_prepared_indices_empty
#print axioms Poincare4DModern.Core.cdxS1_piece1V2_refuted_on_nonempty_prepared
