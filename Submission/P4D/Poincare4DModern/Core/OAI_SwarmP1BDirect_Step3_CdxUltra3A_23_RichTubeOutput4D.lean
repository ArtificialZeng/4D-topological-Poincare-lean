import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_22_RichEmbeddedCaps4D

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

/-- Assemble the literal Step 1 P2 record directly from the geometric
output of a patch-tubing construction. Only the outer attaching-region
image may meet the original six-level tower; all other carrier points
must avoid every base and clean sphere. Boundary avoidance is transported
from the protected prepared caps. -/
theorem cdxUltra3A_rich_tube_output
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∀ (b_pre b_ex : A → FramedDiskBoundary M OG.obstacleWExt) (G : ∀ a, SmoothModelGrope4D (b_ex a) 4),
      (∀ a, ((G a).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((P1.cap7_pos a.1 a.2).disc.disc.extMap ∘ complexTwoToEuc4CLE_A8)) →
      (∀ a, range (b_ex a).map ⊆ range (b_pre a).map) →
      (∀ a l, a.1 ≠ l → Disjoint (range (b_pre a).map) (P1.T6₁ l).baseCarrier) →
      (∀ a l j₁, Disjoint (range (b_pre a).map) (S_clean l j₁).closedCarrier) →
      Pairwise (fun a c => Disjoint (G a).carrier (G c).carrier) →
      (∀ a x, x ∈ (G a).carrier →
        P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      (∀ a l, Disjoint ((G a).carrier \ range (b_ex a).map) (P1.T6₁ l).baseCarrier) →
      (∀ a l j₁, Disjoint ((G a).carrier \ range (b_ex a).map) (S_clean l j₁).closedCarrier) →
      ∃ (b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
          FramedDiskBoundary M OG.obstacleWExt)
        (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4),
        (∀ k t,
          ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
            ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Pairwise (fun a₁ a₂ : A =>
          Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier) ∧
        (∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier) ∧
        (∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (P1.T6₁ l).baseCarrier) ∧
        (∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier) ∧
        (∀ k t, ∀ x ∈ (G4_pos k t).carrier,
          P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  intro A b_pre b_ex G hGerm hBdy hBdy_for hBdy_S hPw hMix hGBase hGS
  refine ⟨(fun k t => b_ex ⟨k,t⟩), (fun k t => G ⟨k,t⟩),
    (fun k t => (P1.cap7_pos k t).collar.trans (hGerm ⟨k,t⟩).symm),
    hPw, (fun k t => hGBase ⟨k,t⟩ k), ?_, ?_, (fun k t => hMix ⟨k,t⟩)⟩
  · intro k t l hne
    rw [disjoint_left]
    intro x hx hxl
    by_cases hB : x ∈ range (b_ex ⟨k,t⟩).map
    · exact disjoint_left.mp (hBdy_for ⟨k,t⟩ l hne) (hBdy _ hB) hxl
    · exact disjoint_left.mp (hGBase ⟨k,t⟩ l) ⟨hx,hB⟩ hxl
  · intro k t l j₁
    rw [disjoint_left]
    intro x hx hxl
    by_cases hB : x ∈ range (b_ex ⟨k,t⟩).map
    · exact disjoint_left.mp (hBdy_S ⟨k,t⟩ l j₁) (hBdy _ hB) hxl
    · exact disjoint_left.mp (hGS ⟨k,t⟩ l j₁) ⟨hx,hB⟩ hxl

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_tube_output
