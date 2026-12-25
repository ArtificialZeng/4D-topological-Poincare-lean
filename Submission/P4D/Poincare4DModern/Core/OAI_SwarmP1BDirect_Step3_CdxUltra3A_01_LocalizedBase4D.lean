import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The literal Step-1 base output requires containment of minus terminal
boundaries, not a strict change of the stage-six support. Step 0 already
contains the entire minus subtree in its clean room. Retaining the original
tower therefore satisfies every field of the base package and preserves the
original embedded charts, caps, and dual patches exactly.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private s2p1_term_sub_h2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-- The minus terminals are already within the clean Step-0 rooms. -/
theorem cdxUltra3A_minus_term_localized
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (t : {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = false}) :
    (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t.1).support ⊆
      ⋃ i₁, P0.U_clean k i₁ := by
  let s := (S0.dec k).terminalToSigma t.1
  have hm : (S0.dec k).isPlus2 s.1.2.1 = false := t.2
  exact (image_mono (s2p1_term_sub_h2 (S0.dec k) (C1.T6 k).admissible t.1)).trans
    ((P0.U_clean_contains_minus k s.1.1 s.1.2.1 hm).trans (subset_iUnion _ s.1.1))

/-- The unchanged base is a valid witness of the literal grafted-base interface. -/
def cdxUltra3A_localized_base
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    CdxS1GraftedBase P0 k where
  T6 := C1.T6 k
  dec := S0.dec k
  hL_img_sub := Subset.rfl
  hΦ_eqOn_r1r2 := fun _ _ => rfl
  hSR_in_W := fun i₁ => union_subset (union_subset (P0.S_raw k i₁).F_range_sub
    (subset_union_left.trans (P0.S_raw k i₁).M_clV_sub_W))
    (subset_union_right.trans (P0.S_raw k i₁).M_clV_sub_W)
  hCol_eq := rfl
  hr1_eq := rfl
  hr2_eq := fun _ => rfl
  h1_sub := fun _ => subset_union_left
  hbase_sub := subset_union_left
  hminus_term_sub := cdxUltra3A_minus_term_localized P0 k
  hPlus_h2_img_eq := fun _ _ _ => rfl
  ePlusTerm := Equiv.refl _
  cap7_pos := fun t => S0.cap7_gp k t.1
  hcap7_pos_core := fun _ _ => rfl
  hcap7_pos_fr := fun _ => rfl

theorem cdxUltra3A_localized_base_nonempty
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    Nonempty (CdxS1GraftedBase P0 k) :=
  ⟨cdxUltra3A_localized_base P0 k⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_minus_term_localized
#print axioms Poincare4DModern.Core.cdxUltra3A_localized_base
#print axioms Poincare4DModern.Core.cdxUltra3A_localized_base_nonempty
