import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C1_DisjointH4PatchNecks4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real
open private step1Stage12Body from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 800000 in
/-- All room and body bookkeeping for Step 1 P2 follows from a controlled
family of disjoint full carriers with the exact boundary germ. -/
theorem cdxS2P2_step1P2_of_fullCarriers
    (P1 : P1BStep3Step1Piece1V2Data C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (b : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      FramedDiskBoundary M OG.obstacleWExt)
    (G : ∀ k t, SmoothModelGrope4D (b k t) 4)
    (hCol : ∀ k t,
      ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((G k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (hPw : Pairwise fun a₁ a₂ : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true} =>
      Disjoint (G a₁.1 a₁.2).carrier (G a₂.1 a₂.2).carrier)
    (hMix : ∀ k t, ∀ x ∈ (G k t).carrier,
      P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hOwn : ∀ k t, Disjoint ((G k t).carrier \ range (b k t).map) (P1.T6₁ k).baseCarrier)
    (hForeign : ∀ k t l, k ≠ l → Disjoint (G k t).carrier (P1.T6₁ l).baseCarrier)
    (hS : ∀ k t l i₁, Disjoint (G k t).carrier (S_clean l i₁).closedCarrier) :
    Nonempty (P1BStep3Step1Piece2V2Data C1 S0 P0 P1 S_clean) := by
  classical
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let Z_base : Set M := ⋃ k, (P1.T6₁ k).baseCarrier
  let Z_clean : Set M := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
  let Z_all := Z_base ∪ Z_clean
  have hB_lf : LocallyFinite (fun k => (P1.T6₁ k).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun k x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx
  have hS_lf : LocallyFinite (fun a : B => (S_clean a.1 a.2).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6)
      (by omega) (by omega) _ hSmix
  have hZ_cl : IsClosed Z_all :=
    (hB_lf.isClosed_iUnion fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed).union
      (hS_lf.isClosed_iUnion fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed)
  let Ω_ctrl (a : A) : Set M := {x | P1BStep3MixedChain r ε 3 10 x
    ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hΩ_open (a : A) : IsOpen (Ω_ctrl a) :=
    p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _
  have hG_lf : LocallyFinite (fun a : A => (G a.1 a.2).carrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 10)
      (by omega) (by omega) _ hMix
  have hG_Z (a : A) : Disjoint ((G a.1 a.2).carrier \ range (b a.1 a.2).map) Z_all := by
    rw [disjoint_left]
    rintro x hx (hBase | hClean)
    · rcases mem_iUnion.mp hBase with ⟨l, hl⟩
      by_cases heq : l = a.1
      · subst l; exact disjoint_left.mp (hOwn a.1 a.2) hx hl
      · exact disjoint_left.mp (hForeign a.1 a.2 l (Ne.symm heq)) hx.1 hl
    · rcases mem_iUnion.mp hClean with ⟨l, hl⟩
      exact disjoint_left.mp (hS a.1 a.2 l.1 l.2) hx.1 hl
  obtain ⟨R, hRo, hRK, hRpw, hRZ, hR12, hRsub, hRctrl, hRfin⟩ :=
    p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4 OG.isClosed_obstacleWExt
      (fun a : A => G a.1 a.2) hPw hG_lf Ω_ctrl hΩ_open (fun a => hMix a.1 a.2) Z_all hZ_cl hG_Z
  have hBody_sub (a : A) : (G a.1 a.2).bodyCarrier ⊆ (G a.1 a.2).carrier := subset_union_left
  have hOpen_sub (a : A) : (G a.1 a.2).openCapsCarrier ⊆ (G a.1 a.2).carrier := by
    intro y hy; right
    rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap] at hy
    rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
    rcases mem_iUnion.mp hy with ⟨ℓ, p, _, rfl⟩
    exact mem_iUnion.mpr ⟨ℓ, p, rfl⟩
  refine ⟨{
    b_pos := b
    G4_pos := G
    hCol := hCol
    hBody_pw := fun a₁ a₂ hne => (hPw hne).mono (hBody_sub a₁) (hBody_sub a₂)
    hOpenCaps_disj_body := fun a₁ a₂ => ?_
    hBody_open_own := fun k t => (hOwn k t).mono_left (sdiff_subset_sdiff_left (hBody_sub ⟨k,t⟩))
    hBody_foreign_base := fun k t l hne => (hForeign k t l hne).mono_left (hBody_sub ⟨k,t⟩)
    hBody_disj_Sclean := fun k t l i₁ => (hS k t l i₁).mono_left (hBody_sub ⟨k,t⟩)
    hBody_mixed := fun k t x hx => hMix k t x (hBody_sub ⟨k,t⟩ hx)
    RoomIdx := A
    R_room := R
    hR_open := hRo
    hR_obs := hRK
    hR_pw := hRpw
    hR_disj_base := fun a k => (hRZ a).mono_right ((subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) k).trans subset_union_left)
    hR_disj_Sclean := fun a k i₁ => (hRZ a).mono_right ((subset_iUnion (fun a : B => (S_clean a.1 a.2).closedCarrier) ⟨k,i₁⟩).trans subset_union_right)
    hR_disj_stage12 := fun a k t => hR12 a ⟨k,t⟩
    roomOf := fun a _ => a
    hSub2_in_room := hRsub
    hRoom_fin := hRfin
    hRoom_mixed := fun a _ x hx => hRctrl a hx }⟩
  by_cases heq : a₁ = a₂
  · subst a₂; exact m2_04c1_openCaps_disj_body _
  · exact (hPw heq).mono (hOpen_sub a₁) (hBody_sub a₂)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_step1P2_of_fullCarriers
