import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_24_RichProtectedCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_23_RichTubeOutput4D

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

/-- The precise remaining geometric middle of Step 1 P2: push the
prepared embedded plus-cap family down to clean patches and tube into
height four. Cap preparation, exact annulus recovery, and room assembly
are already separate unconditional lemmas. -/
def P1BStep3CdxUltra3A_RichTubeEmbeddedCaps : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁),
    (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) →
    (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) →
    (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) →
    (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) →
    (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∀ (scale rs : A → ℝ) (hs0 : ∀ a, 0 < scale a) (hs32 : ∀ a, scale a ≤ 1 / 32)
      (C_pre : ∀ a, SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a))),
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) →
      (∀ a, Injective (C_pre a).disc.framing) →
      Pairwise (fun a c => Disjoint (range (C_pre a).disc.framing) (range (C_pre c).disc.framing)) →
      LocallyFinite (fun a => range (C_pre a).disc.framing) →
      (∀ a l i₁, Disjoint (range (C_pre a).disc.framing) (S_clean l i₁).closedCarrier) →
      (∀ a h, Disjoint (range (C_pre a).disc.framing) (closure (P1.U_A1 h))) →
      (∀ a h, Disjoint (range (C_pre a).disc.framing) (range (P1.D_pos3 h).disc.core)) →
      (∀ a l, a.1 ≠ l → Disjoint
        (range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a)).map)
        (P1.T6₁ l).baseCarrier) →
      (∀ a x, x ∈ range (C_pre a).disc.framing →
        P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      (∀ a (p : StandardHandle), rs a ≤ ‖(p.1 : Euc2)‖ →
        (C_pre a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, scale a • p.2.1))) →
      ∃ (b_ex : A → FramedDiskBoundary M OG.obstacleWExt) (G : ∀ a, SmoothModelGrope4D (b_ex a) 4),
        (∀ a, ((G a).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          ((P1.cap7_pos a.1 a.2).disc.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ a, range (b_ex a).map ⊆
          range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a)).map) ∧
        Pairwise (fun a c => Disjoint (G a).carrier (G c).carrier) ∧
        (∀ a x, x ∈ (G a).carrier →
          P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
        (∀ a l, Disjoint ((G a).carrier \ range (b_ex a).map) (P1.T6₁ l).baseCarrier) ∧
        (∀ a l j₁, Disjoint ((G a).carrier \ range (b_ex a).map) (S_clean l j₁).closedCarrier)

/-- Exact original Step 1 P2 obtained from only the prepared-cap tubing
middle; no other auxiliary geometric premises remain. -/
theorem cdxUltra3A_rich_piece2_of_tubeEmbeddedCaps
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BStep3P181S3_S1_Piece2Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD3 hSmix
  classical
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  obtain ⟨b', C', scale, rs, hs, hRs, hInj, hPw, hLf, hS, hA1, hD3, hBdy_for, hMix, hEq, hAnn⟩ :=
    cdxUltra3A_rich_embedded_caps_protected P1 S_clean hScap hSmix
  let hs0 (a : A) := (hs a).1
  let hs32 (a : A) := (hs a).2
  let b_pre (a : A) := (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a)
  have hbEq (a : A) : b' a = b_pre a := hEq a (hs0 a) (hs32 a)
  let C_pre (a : A) : SmoothCap4D (b_pre a) := hbEq a ▸ C' a
  have hFr (a : A) : (C_pre a).disc.framing = (C' a).disc.framing := by
    have h : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (e : b₁ = b₂) (C : SmoothCap4D b₁),
        (e ▸ C : SmoothCap4D b₂).disc.framing = C.disc.framing := by
      rintro _ _ rfl _; rfl
    exact h (b' a) (b_pre a) (hbEq a) (C' a)
  have hBdy_for' (a : A) (l : OG.κ) (hne : a.1 ≠ l) :
      Disjoint (range (b_pre a).map) (P1.T6₁ l).baseCarrier := by
    rw [← hbEq a]; exact hBdy_for a l hne
  have hBdy_S (a : A) (l : OG.κ) (j₁ : (P1.dec₁ l).r₁.Outlet) :
      Disjoint (range (b_pre a).map) (S_clean l j₁).closedCarrier := by
    refine (hS a l j₁).mono_left ?_
    rw [← hFr]
    rintro _ ⟨p,rfl⟩
    exact ⟨p.1, (C_pre a).disc.agrees_boundary p⟩
  obtain ⟨b_ex, G, hGerm, hBdy, hGpw, hGmix, hGbase, hGS⟩ :=
    hTube ε P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD3 hSmix
      scale rs hs0 hs32 C_pre hRs
      (fun a => by rw [hFr]; exact hInj a)
      (fun a c hne => by
        change Disjoint (range (C_pre a).disc.framing) (range (C_pre c).disc.framing)
        rw [hFr, hFr]; exact hPw hne)
      (by simpa only [hFr] using hLf)
      (fun a l i₁ => by rw [hFr]; exact hS a l i₁)
      (fun a h => by rw [hFr]; exact hA1 a h)
      (fun a h => by rw [hFr]; exact hD3 a h)
      hBdy_for' 
      (fun a x hx => hMix a x (by rwa [hFr] at hx))
      (fun a p hp => by rw [hFr]; exact hAnn a p hp)
  exact cdxUltra3A_rich_tube_output P1 S_clean b_pre b_ex G
    hGerm hBdy hBdy_for' hBdy_S hGpw hGmix hGbase hGS

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rich_piece2_of_tubeEmbeddedCaps
