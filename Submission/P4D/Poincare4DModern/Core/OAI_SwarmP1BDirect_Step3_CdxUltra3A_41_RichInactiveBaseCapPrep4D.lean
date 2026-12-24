import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_16_RichInactiveBase4D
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

set_option maxHeartbeats 1300000 in
/-- Prepare the actual embedded cap family with exact annuli and an
additional global clearance: no full framing meets the closed inactive
base, consisting of the bottom two stages, negative branches, collar
and L. Thus every base contact lies on some positive subtree. This is
proved at cap preparation, rather than inferred for arbitrary supplied
prepared caps. -/
theorem cdxUltra3A_rich_embedded_caps_inactiveBase
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hScap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier
      (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    ∃ (scale rs : A → ℝ) (hs0 : ∀ a, 0 < scale a) (hs32 : ∀ a, scale a ≤ 1 / 32)
      (C_pre : ∀ a, SmoothCap4D
        ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a))),
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) ∧
      (∀ a, Injective (C_pre a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (C_pre a).disc.framing) (range (C_pre c).disc.framing)) ∧
      LocallyFinite (fun a => range (C_pre a).disc.framing) ∧
      (∀ a l i₁, Disjoint (range (C_pre a).disc.framing) (S_clean l i₁).closedCarrier) ∧
      (∀ a h, Disjoint (range (C_pre a).disc.framing) (closure (P1.U_A1 h))) ∧
      (∀ a h, Disjoint (range (C_pre a).disc.framing) (range (P1.D_pos3 h).disc.core)) ∧
      (∀ a l, a.1 ≠ l → Disjoint
        (range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a)).map)
        (P1.T6₁ l).baseCarrier) ∧
      (∀ a x, x ∈ range (C_pre a).disc.framing →
        P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ a (p : StandardHandle), rs a ≤ ‖(p.1 : Euc2)‖ →
        (C_pre a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, scale a • p.2.1))) ∧
      (∀ a, Disjoint (range (C_pre a).disc.framing) (⋃ k, cdxS2P2_rich_baseRest P1 k)) ∧
      (∀ a, range (C_pre a).disc.framing ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h : H, (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
  classical
  intro A H
  let Z_rest : Set M := ⋃ k, cdxS2P2_rich_baseRest P1 k
  let Z_ext : Set M := ⋃ h : H, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core
  obtain ⟨hRestCl, hCapRest, _, hCover⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  obtain ⟨hExtCl, hCapExt⟩ := cdxS2P2_rich_protection P1
  have hZ_cl : IsClosed (Z_rest ∪ Z_ext) := hRestCl.union hExtCl
  have hCapZ : ∀ k t, Disjoint (range (P1.cap7_pos k t).disc.disc.core) (Z_rest ∪ Z_ext) :=
    fun k t => (hCapRest k t).union_right (hCapExt k t)
  obtain ⟨b', C', scale, rs, hs, hRs, hInj, hPw, hLf, hZ, hS, hBdy, hMix, hEq, hAnn⟩ :=
    cdxS2P2_rich_embedded_caps_avoid P1 S_clean hScap hSmix (Z_rest ∪ Z_ext) hZ_cl hCapZ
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
  have hRest (a : A) : Disjoint (range (C_pre a).disc.framing) Z_rest := by
    rw [hFr]
    exact (hZ a).mono_right subset_union_left
  refine ⟨scale, rs, hs0, hs32, C_pre, hRs,
    fun a => by rw [hFr]; exact hInj a,
    fun a c hne => by
      change Disjoint (range (C_pre a).disc.framing) (range (C_pre c).disc.framing)
      rw [hFr, hFr]; exact hPw hne,
    by simpa only [hFr] using hLf,
    fun a l i₁ => by rw [hFr]; exact hS a l i₁,
    ?_, ?_,
    fun a l hne => by change Disjoint (range (b_pre a).map) _; rw [← hbEq]; exact hBdy a l hne,
    fun a x hx => hMix a x (by rwa [hFr] at hx),
    fun a p hp => by rw [hFr]; exact hAnn a p hp,
    hRest, ?_⟩
  · intro a h
    rw [hFr]
    exact (hZ a).mono_right (subset_union_left.trans
      ((subset_iUnion (fun h : H => closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core) h).trans
        subset_union_right))
  · intro a h
    rw [hFr]
    exact (hZ a).mono_right (subset_union_right.trans
      ((subset_iUnion (fun h : H => closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core) h).trans
        subset_union_right))
  · intro a x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx.2
    rcases hCover k hk with hR | hPlus
    · exact (disjoint_left.mp (hRest a) hx.1 hR).elim
    · exact hPlus

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rich_embedded_caps_inactiveBase
