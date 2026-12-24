import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_34_RichFiniteClearDriver4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_35_RichCap7Protection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_11_RichGuardHandleClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_12_RichHandleProtection4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Prop. 18.1 Step 1 — Unconditional Closure of `P1BStep3P181S3_S1_ClearSrawRich` (`k = 3 → 2`)
(`OAI_SwarmP1BDirect_Step3_P181S3_S1_02_CloseClearSrawRich4D`)

Proves unconditionally:
- **`Poincare4DModern.Core.p1bStep3_p181s3_s1_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich`**
  (and alias `p1bStep3_p181s3_close_clearSrawRich`)
- **`Poincare4DModern.Core.p1bStep3_p181s3_step1_of_two_rich_pieces`**
- **`Poincare4DModern.Core.p1bStep3_p181s3_hP1B_v3_of_two_rich_pieces`**
  (reducing frozen `Poincare4DModern.Core.hP1B_v3` from 3 rich pieces to 2: `Piece1Rich` and `Piece2Rich`!).

Combines compiled `CdxUltra3A_34` (`cdxUltra3A_richClear_of_oneHandleClear`),
`CdxUltra3A_35`, `CdxS1_11` (`cdxS1_rich_clear_handle_with_slot`), and
`CdxS1_12` (`cdxS1_richKeep*`) via a precompact open envelope `Ω_pre` intersecting
the globally closed protected obstacle `cdxS1_richKeep P1 h todo` into a compact keep set.
Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section CloseClearSrawRich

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

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s1_02_exists_precompact_open {A : Set M} (hA : IsCompact A) :
    ∃ U : Set M, IsOpen U ∧ A ⊆ U ∧ IsCompact (closure U) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hpt : ∀ x ∈ A, ∃ Ux : Set M, IsOpen Ux ∧ x ∈ Ux ∧ IsCompact (closure Ux) := by
    intro x _
    obtain ⟨Kx, hKx_cpt, hx_int, _⟩ := exists_compact_subset isOpen_univ (mem_univ x)
    exact ⟨interior Kx, isOpen_interior, hx_int,
      hKx_cpt.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hKx_cpt.isClosed)⟩
  choose Ux hUx_o hUx_mem hUx_cpt using hpt
  obtain ⟨F, hF_cov⟩ := hA.elim_finite_subcover (fun x : A => Ux x.1 x.2)
    (fun x => hUx_o x.1 x.2) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hUx_mem x hx⟩)
  refine ⟨⋃ x ∈ F, Ux x.1 x.2, isOpen_biUnion fun x _ => hUx_o x.1 x.2, hF_cov, ?_⟩
  have hcl : closure (⋃ x ∈ F, Ux x.1 x.2) ⊆ ⋃ x ∈ F, closure (Ux x.1 x.2) :=
    closure_minimal (iUnion₂_mono fun _ _ => subset_closure)
      (F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
  exact (F.finite_toSet.isCompact_biUnion fun x _ => hUx_cpt x.1 x.2).of_isClosed_subset
    isClosed_closure hcl

private lemma s1_02_termHandle_snd
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : CdxUltra3ARichHdl P1)
    (t : {t : (P1.T6₁ h.1).tower.Terminal // (P1.dec₁ h.1).isPlusTerminal t = true})
    (hEq : cdxUltra3A_termHandle P1 ⟨h.1, t⟩ = h) :
    (⟨((P1.dec₁ h.1).terminalToSigma t.1).1.1,
      ((P1.dec₁ h.1).terminalToSigma t.1).1.2.1⟩ :
      Σ a₁ : (P1.dec₁ h.1).r₁.Outlet, ((P1.dec₁ h.1).r₂ a₁).Outlet) =
      ⟨h.2.1, h.2.2.1⟩ := by
  rcases h with ⟨l, i₁, ⟨i₂, hi₂⟩⟩
  dsimp only [cdxUltra3A_termHandle] at hEq ⊢
  have h2 : (⟨((P1.dec₁ l).terminalToSigma t.1).1.1,
      ⟨((P1.dec₁ l).terminalToSigma t.1).1.2.1, t.2⟩⟩ :
      Σ a₁ : (P1.dec₁ l).r₁.Outlet, {a₂ : ((P1.dec₁ l).r₂ a₁).Outlet // (P1.dec₁ l).isPlus2 a₂ = true}) =
      ⟨i₁, ⟨i₂, hi₂⟩⟩ := eq_of_heq (Sigma.mk.inj hEq).2
  exact congrArg (fun p : Σ a₁ : (P1.dec₁ l).r₁.Outlet,
      {a₂ : ((P1.dec₁ l).r₂ a₁).Outlet // (P1.dec₁ l).isPlus2 a₂ = true} =>
      (⟨p.1, p.2.1⟩ : Σ a₁ : (P1.dec₁ l).r₁.Outlet, ((P1.dec₁ l).r₂ a₁).Outlet)) h2

set_option maxHeartbeats 2400000 in
/-- Unconditional single-handle core-clearing kernel for rich Piece 3-pre. -/
theorem p1bStep3_p181s3_s1_oneHandleClear_uncond
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    CdxUltra3ARichOneHandleClear P1 := by
  intro k i₁ Ω h todo C hΩ _hΩ_obs hnot hH2Ω hWΩ hCapΩ hState
  obtain ⟨hCΩ, hGen, hBal, hCbase, hCUA1, hCDpos, hCcap, hCslot⟩ := hState
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let SR := P1.S_raw_thin k i₁
  let T_h_type := {s : {s : (P1.T6₁ h.1).tower.Terminal // (P1.dec₁ h.1).isPlusTerminal s = true} //
    cdxUltra3A_termHandle P1 ⟨h.1, s⟩ = h}
  let _ : Fintype T_h_type := Fintype.ofFinite T_h_type
  let eT : T_h_type ≃ Fin (Fintype.card T_h_type) := Fintype.equivFin T_h_type
  let m : ℕ := Fintype.card T_h_type
  let t : Fin m → {s : (P1.T6₁ h.1).tower.Terminal // (P1.dec₁ h.1).isPlusTerminal s = true} :=
    fun j => (eT.symm j).1
  have ht_val_inj : Injective t := Subtype.val_injective.comp eT.symm.injective
  have ht_inj : Injective fun j => (t j).1 := Subtype.val_injective.comp ht_val_inj
  have ht_handle : ∀ j : Fin m,
      (⟨((P1.dec₁ h.1).terminalToSigma (t j).1).1.1,
        ((P1.dec₁ h.1).terminalToSigma (t j).1).1.2.1⟩ :
        Σ a₁ : (P1.dec₁ h.1).r₁.Outlet, ((P1.dec₁ h.1).r₂ a₁).Outlet) =
        ⟨h.2.1, h.2.2.1⟩ := fun j => s1_02_termHandle_snd P1 h (t j) (eT.symm j).2
  have hG_fin : ∀ j₁ j₂ : Fin m,
      {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧
        (P1.cap7_pos h.1 (t j₁)).disc.disc.core p.1 =
          (P1.cap7_pos h.1 (t j₂)).disc.disc.core p.2}.Finite := fun j₁ j₂ =>
    (cdxUltra3A_richCap7_pair_finite P1 ⟨h.1, t j₁⟩ ⟨h.1, t j₂⟩).subset fun p hp =>
      ⟨fun hEq => hp.1 (Prod.ext (ht_val_inj (eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).1).2))
        (Prod.mk.inj hEq).2), hp.2⟩
  have hG_open : ∀ j : Fin m, ∀ u : Euc2, ‖u‖ < 1 →
      (P1.cap7_pos h.1 (t j)).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
        (P1.T6₁ h.1).baseCarrier := fun j u hu => cdxUltra3A_richCap7_open_own P1 ⟨h.1, t j⟩ u hu
  have hbObs : Disjoint (range SR.b_m.map) (cdxUltra3A_richClearObstacle P1) :=
    cdxUltra3A_richThin_bdy_clear P1 k i₁
  have hbSR : range SR.b_m.map ⊆ SR.closedCarrier :=
    SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
  have hbbase : Disjoint (range SR.b_m.map) (P1.T6₁ h.1).baseCarrier :=
    hbObs.mono_right ((subset_iUnion (fun l => (P1.T6₁ l).baseCarrier) h.1).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hbG : ∀ j : Fin m, Disjoint (range SR.b_m.map) (range (P1.cap7_pos h.1 (t j)).disc.disc.core) :=
    fun j => hbObs.mono_right
      ((subset_iUnion (fun a : CdxUltra3APlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) ⟨h.1, t j⟩).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  -- Precompact open envelope `Ω_pre` around `C`, active subtree `h₂`, active caps, and active slot:
  let K_act : Set M :=
    range C.disc.framing ∪
    (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ∪
    (⋃ j : Fin m, range (P1.cap7_pos h.1 (t j)).disc.disc.core) ∪
    (P1.slot_r3 h).closedCarrier
  have hKact_cpt : IsCompact K_act := by
    have hH2_cpt : IsCompact ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) :=
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
        ((P1.T6₁ h.1).smooth.continuousOn.mono
          ((cdxUltra3A_rich_h2_sub_tower P1 h).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)))
    exact (((isCompact_range C.disc.framing.continuous).union hH2_cpt).union
      (isCompact_iUnion fun j => isCompact_range (P1.cap7_pos h.1 (t j)).disc.disc.core.continuous)).union
      (P1.slot_r3 h).isCompact_closedCarrier
  obtain ⟨Ω_pre, hΩpre_o, hKact_sub, hΩpre_cpt⟩ := s1_02_exists_precompact_open hKact_cpt
  let Ω_all : Set M := Ω ∩ Ω_pre
  have hΩall_o : IsOpen Ω_all := hΩ.inter hΩpre_o
  let K_glob : Set M := cdxS1_richKeep P1 h todo
  let K_keep : Set M := K_glob ∩ closure Ω_pre
  have hKcpt : IsCompact K_keep := hΩpre_cpt.inter_left (cdxS1_richKeep_closed P1 h todo)
  have hC_Kglob : Disjoint (range C.disc.core) K_glob := by
    rw [disjoint_left]; intro x hxC hxK
    rcases hxK with ((((hb | hu) | hd) | hc) | hs)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp (hCbase l.1) hxC hl
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hu
      exact disjoint_left.mp (hCUA1 q) hxC hq
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hd
      exact disjoint_left.mp (hCDpos q) hxC hq
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
      exact disjoint_left.mp (hCcap a.1 a.2) hxC ha
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hs
      exact disjoint_left.mp (hCslot q (Finset.mem_insert_of_mem hq)) hxC hxq
  have hb_Kglob : Disjoint (range SR.b_m.map) K_glob := by
    rw [disjoint_left]; intro x hxb hxK
    rcases hxK with ((((hb | hu) | hd) | hc) | hs)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp hbObs hxb (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l.1, hl⟩))))
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hu
      exact disjoint_left.mp hbObs hxb (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hq⟩)))
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hd
      exact disjoint_left.mp hbObs hxb (Or.inr (mem_iUnion.mpr ⟨q, hq⟩))
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
      exact disjoint_left.mp hbObs hxb (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a.1, ha⟩))))
    · obtain ⟨q, _, hxq⟩ := mem_iUnion₂.mp hs
      exact disjoint_left.mp (P1.hWh_disj_Sraw q k i₁) ((P1.slot_r3 q).closedCarrier_sub_U hxq) (hbSR hxb)
  have hKhit : K_keep ∩ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆
      {cdxS1_richGuardMap P1 h (cdxS1_richPosGuard P1 h)} := by
    intro x ⟨hxK, hxH2⟩
    have hxD := cdxS1_richKeep_h2_inter P1 h todo hnot ⟨hxK.1, hxH2⟩
    rw [mem_singleton_iff] at hxD ⊢
    exact hxD.trans (cdxS1_richPosGuard_hit P1 h)
  have hGΩ : ∀ j : Fin m, range (P1.cap7_pos h.1 (t j)).disc.disc.core ⊆ Ω_all := fun j x hx =>
    ⟨hCapΩ ⟨h.1, t j⟩ (eT.symm j).2 hx,
      hKact_sub (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hx⟩)))⟩
  have hH2Ω_all : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ Ω_all := fun x hx =>
    ⟨hH2Ω hx, hKact_sub (Or.inl (Or.inl (Or.inr hx)))⟩
  have hCΩ_all : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all := fun x hx =>
    ⟨hCΩ hx, hKact_sub (Or.inl (Or.inl (Or.inl (image_subset_range _ _ hx))))⟩
  have hSlot_all : (P1.slot_r3 h).closedCarrier ⊆ Ω_all := fun x hx =>
    ⟨hWΩ ((P1.slot_r3 h).closedCarrier_sub_U hx), hKact_sub (Or.inr hx)⟩
  obtain ⟨C', hC'_open, hC'_co, hC'_gen, hC'_bal, _hC'_germ, hC'_G, hC'_base, hC'_Kkeep⟩ :=
    cdxS1_rich_clear_handle_with_slot P1 h hCol t ht_inj ht_handle hG_fin hG_open
      C hGen (hCbase h.1) hbbase hbG hKcpt
      (hC_Kglob.mono_right inter_subset_left)
      (hb_Kglob.mono_right inter_subset_left)
      (fun j => (cdxS1_richKeep_cap_preimage_finite P1 h todo ⟨h.1, t j⟩ (eT.symm j).2).subset fun _ hu => hu.1)
      hKhit hΩall_o hGΩ hΩall_o hH2Ω_all hΩall_o hCΩ_all Subset.rfl Subset.rfl hSlot_all
      (hCslot h (Finset.mem_insert_self h todo)).symm
      ((P1.hWh_disj_Sraw h k i₁).mono (P1.slot_r3 h).closedCarrier_sub_U hbSR)
      ((cdxS1_richKeep_slot_disj P1 h todo hnot).mono_right inter_subset_left)
  have hC'_sub_cl : range C'.disc.core ⊆ closure Ω_pre :=
    hC'_co.trans (union_subset
      ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans (hKact_sub.trans subset_closure))
      (inter_subset_right.trans subset_closure))
  have hC'_Kglob : Disjoint (range C'.disc.core) K_glob :=
    disjoint_left.mpr fun _ hxC hxK => disjoint_left.mp hC'_Kkeep hxC ⟨hxK, hC'_sub_cl hxC⟩
  refine ⟨C', hC'_open.trans inter_subset_left, hC'_gen, hC'_bal.trans hBal, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = h.1
    · subst hl; exact hC'_base
    · exact hC'_Kglob.mono_right fun x hx =>
        Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hx⟩))))
  · intro q
    exact hC'_Kglob.mono_right fun x hx =>
      Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hx⟩))))
  · intro q
    exact hC'_Kglob.mono_right fun x hx =>
      Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hx⟩)))
  · intro a ha_ntodo
    by_cases ha_h : cdxUltra3A_termHandle P1 a = h
    · rcases a with ⟨l, s⟩
      have hl : l = h.1 := congrArg Sigma.fst ha_h
      subst hl
      let j : Fin m := eT ⟨s, ha_h⟩
      have hj : t j = s := congrArg Subtype.val (eT.symm_apply_apply ⟨s, ha_h⟩)
      have hGj := hC'_G j
      change Disjoint (range C'.disc.core) (range (P1.cap7_pos h.1 (t j)).disc.disc.core) at hGj
      rwa [hj] at hGj
    · exact hC'_Kglob.mono_right fun x hx =>
        Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨a, fun hmem =>
          (Finset.mem_insert.mp hmem).elim ha_h ha_ntodo⟩, hx⟩))
  · intro q hq
    exact hC'_Kglob.mono_right fun x hx =>
      Or.inr (mem_iUnion₂.mpr ⟨q, hq, hx⟩)

/-- **Unconditional Closure of `P1BStep3P181S3_S1_ClearSrawRich` (`P3_pre_rich`)**! -/
theorem p1bStep3_p181s3_s1_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich :=
  fun _ε _M _ _ _ _ _r _δ_geom _K _ι _P _OG _D _H5 _C1 hCol _S0 _P0 P1 =>
    cdxUltra3A_richClear_of_oneHandleClear P1 (p1bStep3_p181s3_s1_oneHandleClear_uncond hCol P1)

/-- Alias for `p1bStep3_p181s3_s1_clearSrawRich_uncond`. -/
theorem p1bStep3_p181s3_close_clearSrawRich : P1BStep3P181S3_S1_ClearSrawRich :=
  p1bStep3_p181s3_s1_clearSrawRich_uncond

/-- **Reduced Top-Down Assembly (`k = 2`) for Prop. 18.1 Step 1** (`ClearSrawRich` eliminated!). -/
theorem p1bStep3_p181s3_step1_of_two_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1 p1bStep3_p181s3_s1_clearSrawRich_uncond hP2

/-- **Reduced Top-Down Assembly (`k = 2`) for Frozen `Poincare4DModern.Core.hP1B_v3`**! -/
theorem p1bStep3_p181s3_hP1B_v3_of_two_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only (p1bStep3_p181s3_step1_of_two_rich_pieces hP1 hP2)

end CloseClearSrawRich

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_oneHandleClear_uncond
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step1_of_two_rich_pieces
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_hP1B_v3_of_two_rich_pieces
