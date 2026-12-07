import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_81_DirectLocalGeometry4D

/-!
# Direct route with the original six-level tower, without a graft

The original tower already satisfies the geometric base obligations of
Step 1, including every negative terminal's containment in a clean
inessential room. Thus the remaining geometry can alternatively be stated
as the actual positive family on the original base, avoiding the actual
raw Stage-2 spheres. This route is independent of any replacement-stage
chart compatibility or exterior-handle interface.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section IdentityBase

/-- Every terminal belongs to its own Stage-2 child, with its actual
dependent index extracted by the canonical terminal equivalence. -/
theorem cdxUltra3A_terminal_in_stage2_child {T : Tower}
    (dec : SixLevelTowerDecomp T) (t : T.Terminal) :
    let j := (dec.terminalToSigma t).1
    (T.terminalBoundary t).support ⊆ (dec.h₂ j.1 j.2.1).support := by
  have h (s : Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet) :
      (T.terminalBoundary (dec.terminalToSigma.symm s)).support ⊆
        (dec.h₂ s.1.1 s.1.2.1).support := by
    rcases s with ⟨⟨i₁,i₂,i₃,i₄,i₅⟩,i₆⟩
    rw [dec.terminalBoundary_symm]
    exact ((dec.h₆ i₁ i₂ i₃ i₄ i₅ i₆).inlet_subset.trans
      (congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.child_subset _ i₆)).trans
      ((congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ i₅).trans
        ((congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄).trans
          (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃)))
  dsimp only
  simpa only [dec.terminalToSigma.symm_apply_apply] using h (dec.terminalToSigma t)

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- The original Stage-6 family gives an actual base packet, without
assuming or constructing any exterior dual. -/
def cdxUltra3A_identity_base (P0 : P1BStep3Prop181Step0Data C1 S0)
    (k : OG.κ) : CdxS1GraftedBase P0 k where
  T6 := C1.T6 k
  dec := S0.dec k
  hL_img_sub := Subset.rfl
  hΦ_eqOn_r1r2 := fun _ _ => rfl
  hSR_in_W := fun i => by
    rw [union_assoc]
    exact union_subset (P0.S_raw k i).F_range_sub (P0.S_raw k i).M_clV_sub_W
  hCol_eq := rfl
  hr1_eq := rfl
  hr2_eq := fun _ => rfl
  h1_sub := fun _ => subset_union_left
  hbase_sub := subset_union_left
  hminus_term_sub := fun t =>
    let j := ((S0.dec k).terminalToSigma t.1).1
    (image_mono (cdxUltra3A_terminal_in_stage2_child (S0.dec k) t.1)).trans
      ((P0.U_clean_contains_minus k j.1 j.2.1 t.2).trans (subset_iUnion _ j.1))
  hPlus_h2_img_eq := fun _ _ _ => rfl
  ePlusTerm := Equiv.refl _
  cap7_pos := fun t => S0.cap7_gp k t.1
  hcap7_pos_core := fun _ _ => rfl
  hcap7_pos_fr := fun _ => rfl

set_option maxHeartbeats 1600000 in
/-- An actual positive height-four family off the original raw spheres is
already sufficient for all of literal Step 1, with no negative graft
obligation. This is a direct local implication, not a claim that the
positive family exists for every original unmodified tower. -/
theorem cdxUltra3A_step1_of_identity_base_height4
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (b_pos : ∀ k (_ : {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true}),
      FramedDiskBoundary M OG.obstacleWExt)
    (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4)
    (hColG : ∀ k t, ((C1.T6 k).Φ ∘ ((C1.T6 k).tower.terminalBoundary t.1).chart)
      =ᶠ[𝓝ˢ attachingCircle] ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (hPw : Pairwise fun a₁ a₂ : Σ k, {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true} =>
      Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier)
    (hOwn : ∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (C1.T6 k).baseCarrier)
    (hFor : ∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (C1.T6 l).baseCarrier)
    (hS : ∀ k t l j₁, Disjoint (G4_pos k t).carrier (P0.S_raw l j₁).closedCarrier)
    (hMix : ∀ k t, ∀ x ∈ (G4_pos k t).carrier,
      P1BStep3MixedChain r ε 3 10 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    Nonempty (P1BStep3Prop181Step1Data D H5) :=
  cdxUltra3A_step1_of_local_geometry hCol (cdxUltra3A_identity_base P0) P0.S_raw
    (fun k i x hx => p1bStep3_mixedChain_mono (by omega) (by omega) (P0.S_raw_mixed k i x hx))
    b_pos G4_pos hColG hPw hOwn hFor hS hMix P0.S_raw_foreign_base

end IdentityBase
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_terminal_in_stage2_child
#print axioms Poincare4DModern.Core.cdxUltra3A_identity_base
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_identity_base_height4
