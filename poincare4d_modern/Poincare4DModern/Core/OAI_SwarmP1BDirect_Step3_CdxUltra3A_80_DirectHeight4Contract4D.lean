import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_00_HP1BV3OfStep1Only4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C1_DisjointH4PatchNecks4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Batteries.Tactic.OpenPrivate

/-!
# Direct height-four contraction with only the final geometry

This is an unrestricted tower-family variant of the existing rich assembly
contraction. The local input consists of the concrete Stage-6 family,
its decomposition, actual clean spheres, and actual height-four gropes.
No exterior-dual package, room factory, Stage-0 provenance, or uniform
rich hypothesis is needed. The sphere budget is the literal output
budget (7, 24), rather than the stronger intermediate budget (4, 6).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private step1_tower_attach_inj step1Stage12Body step1Stage12Body_sub_body
  step1Sub2_body_sub_G4 step1Sub2_openCaps_sub_G4 step1Sub2_bdy_sub_stage12
  step1Sub2_body_pw_same step1GraftHeight4Caps_body step1GraftHeight4Caps_caps_sub
  step1BuildOutletHeight2Grope from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

section DirectContraction

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
theorem cdxUltra3A_direct_contract_height4
    (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (dec : ∀ k, SixLevelTowerDecomp (T6 k).tower)
    (S_clean : ∀ k (i₁ : (dec k).r₁.Outlet), P1BStep3Stage2DualSphere (T6 k) (dec k) i₁)
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 7 24 x ((T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (b_pos : ∀ k (_ : {t : (T6 k).tower.Terminal // (dec k).isPlusTerminal t = true}),
      FramedDiskBoundary M OG.obstacleWExt)
    (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4)
    (hCol : ∀ k t,
      ((T6 k).Φ ∘ ((T6 k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (hPw : Pairwise fun a₁ a₂ : Σ k, {t : (T6 k).tower.Terminal // (dec k).isPlusTerminal t = true} =>
      Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier)
    (hOwn : ∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (T6 k).baseCarrier)
    (hFor : ∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (T6 l).baseCarrier)
    (hS : ∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier)
    (hMix : ∀ k t, ∀ x ∈ (G4_pos k t).carrier,
      P1BStep3MixedChain r ε 3 10 x ((T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    ∃ G7_pos : ∀ k (t : {t : (T6 k).tower.Terminal // (dec k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((T6 k).tower.terminalBoundary t.1) (T6 k).Φ,
      (∀ k, Pairwise fun t₁ t₂ => Disjoint (G7_pos k t₁).grope.carrier (G7_pos k t₂).grope.carrier) ∧
      (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (G7_pos k t₁).grope.carrier (G7_pos l t₂).grope.carrier) ∧
      (∀ k t, Disjoint ((G7_pos k t).grope.carrier \ range (G7_pos k t).b.map) (T6 k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (G7_pos k t).grope.carrier (T6 l).baseCarrier) ∧
      (∀ k t l j₁, Disjoint (G7_pos k t).grope.carrier (S_clean l j₁).closedCarrier) ∧
      (∀ k t, ∀ x ∈ (G7_pos k t).grope.carrier,
        P1BStep3MixedChain r ε 3 10 x ((T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  let A := Σ k : OG.κ, {t : (T6 k).tower.Terminal // (dec k).isPlusTerminal t = true}
  let B := Σ k : OG.κ, (dec k).r₁.Outlet
  let Z_all : Set M := (⋃ l, (T6 l).baseCarrier) ∪ (⋃ a : B, (S_clean a.1 a.2).closedCarrier)
  have hB_lf : LocallyFinite (fun k => (T6 k).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite T6 (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun k x hx => p1bStep3_mixedChain_of_mem_baseCarrier (T6 k) hx
  have hS_lf : LocallyFinite (fun a : B => (S_clean a.1 a.2).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite T6 (m_eps := 7) (m_del := 24) (by omega) (by omega) _ hSmix
  have hZ_cl : IsClosed Z_all :=
    (hB_lf.isClosed_iUnion fun k => (T6 k).isCompact_baseCarrier.isClosed).union
      (hS_lf.isClosed_iUnion fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed)
  let Ω_ctrl (a : A) : Set M :=
    {x | P1BStep3MixedChain r ε 3 10 x ((T6 a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hG_lf : LocallyFinite (fun a : A => (G4_pos a.1 a.2).carrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite T6 (m_eps := 3) (m_del := 10) (by omega) (by omega) _ hMix
  have hG_Z (a : A) : Disjoint ((G4_pos a.1 a.2).carrier \ range (b_pos a.1 a.2).map) Z_all := by
    rw [disjoint_left]; rintro x hx (hBase | hClean)
    · rcases mem_iUnion.mp hBase with ⟨l, hl⟩
      by_cases heq : l = a.1
      · subst l; exact disjoint_left.mp (hOwn a.1 a.2) hx hl
      · exact disjoint_left.mp (hFor a.1 a.2 l (Ne.symm heq)) hx.1 hl
    · rcases mem_iUnion.mp hClean with ⟨b, hb⟩
      exact disjoint_left.mp (hS a.1 a.2 b.1 b.2) hx.1 hb
  obtain ⟨R, hRo, hRK, hRpw, hRZ, hR12, hRsub, hRctrl, _⟩ :=
    p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4 OG.isClosed_obstacleWExt
      (fun a : A => G4_pos a.1 a.2) hPw hG_lf Ω_ctrl
      (fun a => p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _)
      (fun a => hMix a.1 a.2) Z_all hZ_cl hG_Z
  -- Contract each `G4_pos a`'s Stage-(3,4) height-2 sub-gropes independently inside `R a`!
  have hCon_one : ∀ a : A,
      ∃ Δ : ∀ s : Step1Height4Sub2Idx (G4_pos a.1 a.2), SmoothCap4D (step1Height4Sub2Bdy (G4_pos a.1 a.2) s),
        (∀ s, (Δ s).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ R a) ∧
        (∀ s, range (Δ s).disc.framing ⊆ R a ∪ range (step1Height4Sub2Bdy (G4_pos a.1 a.2) s).map) ∧
        Pairwise (fun s₁ s₂ => Disjoint (range (Δ s₁).disc.framing) (range (Δ s₂).disc.framing)) ∧
        (∀ s (u v : ClosedD2), u ≠ v → (Δ s).disc.core u = (Δ s).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (Δ s).disc) (discCoreMap4D (Δ s).disc) u.1 v.1 ≠ 0) ∧
        (∀ s, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ s).disc.core p.1 = (Δ s).disc.core p.2}.Finite) ∧
        (∀ s (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
          (Δ s).disc.core u = (Δ s).disc.core v → (Δ s).disc.core u ≠ (Δ s).disc.core w) ∧
        (∀ s, discSelfInterSignSum P.orient (Δ s).disc = 0) := fun a => by
    let _ : Fintype (Step1Height4Sub2Idx (G4_pos a.1 a.2)) := inferInstance
    obtain ⟨Δ, _, _, _, hOpen, hRng, hPwΔ, hSign, hFin, hNt, hBal⟩ :=
      p1bStep3_height2_family_balanced_contract P.orient
        (fun s => step1Height4Sub2Grope (G4_pos a.1 a.2) s)
        (fun _ _ hne => step1Sub2_body_pw_same (G4_pos a.1 a.2) hne)
        (fun s₁ s₂ => (m2_04c1_openCaps_disj_body (G4_pos a.1 a.2)).mono
          (step1Sub2_openCaps_sub_G4 _ s₁) (step1Sub2_body_sub_G4 _ s₂))
        (R a) (hRo a) (hRK a) ∅ isClosed_empty
        (fun s => by simpa only [sdiff_empty] using hRsub a s)
    exact ⟨Δ, fun s => by simpa only [sdiff_empty] using hOpen s,
      fun s => by simpa only [sdiff_empty] using hRng s, hPwΔ, hSign, hFin, hNt, hBal⟩
  choose Δ hΔ_open hΔ_rng hΔ_pw hΔ_sign hΔ_fin hΔ_nt hΔ_bal using hCon_one
  let G7_pos : ∀ k (t : {t : (T6 k).tower.Terminal // (dec k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((T6 k).tower.terminalBoundary t.1) (T6 k).Φ := fun k t =>
    step1BuildOutletHeight2Grope P.orient (G4_pos k t) (hCol k t) (Δ ⟨k, t⟩)
      (fun s => (hR12 ⟨k, t⟩ ⟨k, t⟩).mono_left (hΔ_open ⟨k, t⟩ s))
      (hΔ_pw ⟨k, t⟩) (hΔ_sign ⟨k, t⟩) (hΔ_fin ⟨k, t⟩) (hΔ_nt ⟨k, t⟩) (hΔ_bal ⟨k, t⟩)
  have hG7_body (a : A) : (G7_pos a.1 a.2).grope.bodyCarrier = step1Stage12Body (G4_pos a.1 a.2) :=
    step1GraftHeight4Caps_body _ _ _
  have hG7_caps (a : A) : (G7_pos a.1 a.2).grope.capsCarrier ⊆
      ⋃ s : Step1Height4Sub2Idx (G4_pos a.1 a.2), range (Δ a s).disc.framing :=
    step1GraftHeight4Caps_caps_sub _ _ _
  have hG7_sub (a : A) : (G7_pos a.1 a.2).grope.carrier ⊆ (G4_pos a.1 a.2).bodyCarrier ∪ R a :=
    union_subset (hG7_body a ▸ (step1Stage12Body_sub_body _).trans subset_union_left)
      ((hG7_caps a).trans (iUnion_subset fun s => (hΔ_rng a s).trans
        (union_subset subset_union_right
          (((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _)).trans subset_union_left))))
  -- Clean pairwise disjointness via `step1Stage12Body` + `hR12` + `hRpw`:
  have hG7_pw_clean : ∀ a₁ a₂ : A, a₁ ≠ a₂ →
      Disjoint (G7_pos a₁.1 a₁.2).grope.carrier (G7_pos a₂.1 a₂.2).grope.carrier := fun a₁ a₂ hne => by
    have hSub12 (a : A) : (G7_pos a.1 a.2).grope.carrier ⊆ step1Stage12Body (G4_pos a.1 a.2) ∪ R a :=
      union_subset (hG7_body a ▸ subset_union_left)
        ((hG7_caps a).trans (iUnion_subset fun s => (hΔ_rng a s).trans
          (union_subset subset_union_right ((step1Sub2_bdy_sub_stage12 _ _).trans subset_union_left))))
    exact Disjoint.mono (hSub12 a₁) (hSub12 a₂)
      (Disjoint.union_left
        (Disjoint.union_right
          ((hPw hne).mono ((step1Stage12Body_sub_body _).trans subset_union_left)
            ((step1Stage12Body_sub_body _).trans subset_union_left))
          (hR12 a₂ a₁).symm)
        (Disjoint.union_right (hR12 a₁ a₂) (hRpw hne)))
  refine ⟨G7_pos,
    fun k t₁ t₂ hne => hG7_pw_clean ⟨k, t₁⟩ ⟨k, t₂⟩ (fun h => hne (eq_of_heq (Sigma.mk.inj h).2)),
    fun k l hne t₁ t₂ => hG7_pw_clean ⟨k, t₁⟩ ⟨l, t₂⟩ (fun h => hne (congrArg Sigma.fst h)),
    fun k t => ?_,
    fun k t l hne => Disjoint.mono_left (hG7_sub ⟨k, t⟩)
      (Disjoint.union_left ((hFor k t l hne).mono_left subset_union_left)
        ((hRZ ⟨k, t⟩).mono_right ((subset_iUnion (fun l => (T6 l).baseCarrier) l).trans subset_union_left))),
    fun k t l j₁ => Disjoint.mono_left (hG7_sub ⟨k, t⟩)
      (Disjoint.union_left ((hS k t l j₁).mono_left subset_union_left)
        ((hRZ ⟨k, t⟩).mono_right ((subset_iUnion (fun b : B => (S_clean b.1 b.2).closedCarrier) ⟨l, j₁⟩).trans subset_union_right))),
    fun k t x hx => by
      rcases hG7_sub ⟨k, t⟩ hx with hxB | hxR
      · exact hMix k t x (Or.inl hxB)
      · exact hRctrl ⟨k, t⟩ hxR⟩
  rw [disjoint_left]; rintro x ⟨hxC, hxnB⟩ hxBase
  rcases hG7_sub ⟨k, t⟩ hxC with hxB | hxR
  · exact disjoint_left.mp (hOwn k t) ⟨Or.inl hxB, hxnB⟩ hxBase
  · exact disjoint_left.mp (hRZ ⟨k, t⟩) hxR (Or.inl (mem_iUnion.mpr ⟨k, hxBase⟩))

end DirectContraction
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_direct_contract_height4
