import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_13_RichProtectedCaps4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}


set_option maxHeartbeats 1000000 in
/-- Step 1 P2: straighten all retagged plus caps into embedded,
pairwise framing-disjoint caps with their exact rescaled outer annuli,
preserving avoidance of the complete clean-sphere family. -/
theorem cdxUltra3A_rich_embedded_caps_protected
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hScap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ (b' : A → FramedDiskBoundary M OG.obstacleWExt) (C' : ∀ a, SmoothCap4D (b' a))
      (scale rs : A → ℝ),
      (∀ a, 0 < scale a ∧ scale a ≤ 1 / 32) ∧
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) ∧
      (∀ a, Injective (C' a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (C' a).disc.framing) (range (C' c).disc.framing)) ∧
      LocallyFinite (fun a => range (C' a).disc.framing) ∧
      (∀ a l i₁, Disjoint (range (C' a).disc.framing) (S_clean l i₁).closedCarrier) ∧
      (∀ a h, Disjoint (range (C' a).disc.framing) (closure (P1.U_A1 h))) ∧
      (∀ a h, Disjoint (range (C' a).disc.framing) (range (P1.D_pos3 h).disc.core)) ∧
      (∀ a l, a.1 ≠ l → Disjoint (range (b' a).map) (P1.T6₁ l).baseCarrier) ∧
      (∀ a x, x ∈ range (C' a).disc.framing →
        P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ a (h0 : 0 < scale a) (h32 : scale a ≤ 1 / 32),
        b' a = (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) h0 h32) ∧
      (∀ a (p : StandardHandle), rs a ≤ ‖(p.1 : Euc2)‖ →
        (C' a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, scale a • p.2.1))) := by
  intro A
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let Z : Set M := ⋃ h : H, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core
  obtain ⟨hZcl, hCapZ⟩ := cdxS2P2_rich_protection P1
  obtain ⟨b', C', scale, rs, hs, hRs, hInj, hPw, hLf, hZ, hS, hBdy, hMix, hEq, hAnn⟩ :=
    cdxS2P2_rich_embedded_caps_avoid P1 S_clean hScap hSmix Z hZcl hCapZ
  refine ⟨b', C', scale, rs, hs, hRs, hInj, hPw, hLf, hS, ?_, ?_, hBdy, hMix, hEq, hAnn⟩
  · intro a h
    exact (hZ a).mono_right (subset_union_left.trans (subset_iUnion (fun h : H => closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core) h))
  · intro a h
    exact (hZ a).mono_right (subset_union_right.trans (subset_iUnion (fun h : H => closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core) h))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rich_embedded_caps_protected
