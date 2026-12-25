import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A2_ClearOneCap7Pos4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Axis-Only Single-`cap7` Push-Down (`FillTwist_04A2a`)
(`OAI_SwarmP1BDirect_Step3_FillTwist_04A2a_PushOneCap7AxisOnly4D`)

Sharpens `Close3A_04A2.close3A_push_one_cap7_to_r3` so `K_prot` only needs to avoid
`r₅.surface.image ∪ r₄.surface.image ∪ (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)`
rather than all of `r₃.surface.image`, allowing `K_prot` to protect both `closure W_h` (including
`S₁.closedCarrier ∩ r₃_reg`) and `closure U_A2` (including `S₂.closedCarrier ∩ r₃_reg`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private close3A_goodHits_of_sdiff_empty close3A_goodHits_of_disjoint
  close3A_goodHits_preserved_by_diffeo from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A2_ClearOneCap7Pos4D

section PushOneCap7AxisOnly

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 3200000 in
/-- **Single-`cap7` Push-Down `G → r₆ → r₅ → r₄ → r₃` (`close3A_push_one_cap7_to_r3`)**:
Given a generic `SmoothCap4D b` already in finite, simple, interior, 4D-transverse general position
with `G` (attached at terminal `s` under `(i₁, i₂)` of `T6`), disjoint from
`T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image` and with existing `P1BStep2GoodSurfaceHits`
on `r₃ = dec.r₃ i₁ i₂`, produces a single ambient diffeomorphism `Φ` supported in
`Ω_sub1E ∪ T6.Φ '' T6.W` fixing `K_prot ∪ O_bdy ∪ OG.obstacleWExt` and an open `O_X ⊇ X_keep`
pointwise, clearing `G` completely and landing `P1BStep2GoodSurfaceHits` on `r₃`! -/
theorem p1bStep3_fillTwist_push_one_cap7_to_r3_axisOnly
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol_l : ∀ i₁' : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁').support))
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (s : T6.tower.Terminal)
    (hs_handle : (⟨(dec.terminalToSigma s).1.1, (dec.terminalToSigma s).1.2.1⟩ :
      Σ a₁ : dec.r₁.Outlet, (dec.r₂ a₁).Outlet) = ⟨i₁, i₂⟩)
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary s) T6.Φ (T6.D_o s) (T6.U_mod s))
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 → G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood_r3 : P1BStep2GoodSurfaceHits P.orient C (dec.r₃ i₁ i₂).surface T6.Φ)
    (hC_disj_base_sdiff : Disjoint (range C.disc.core)
      (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.core v = C.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_sub1E Ω_W O_bdy K_prot X_keep : Set M}
    (hΩs_open : IsOpen Ω_sub1E)
    (hG_Ωs : range G.disc.disc.core ⊆ Ω_sub1E)
    (hΩW_open : IsOpen Ω_W)
    (hΩW_h2 : T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ Ω_W)
    (hObdy_open : IsOpen O_bdy)
    (hObdy_bdy : range b.map ⊆ O_bdy)
    (hObdy_disj : Disjoint (closure O_bdy) (T6.baseCarrier ∪ range G.disc.disc.core))
    (hKprot_cl : IsClosed K_prot)
    (hKprot_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hCG_disj_Kprot : Disjoint (range C.disc.core ∩ range G.disc.disc.core) K_prot)
    (hKprot_disj_sBdy : Disjoint K_prot (T6.Φ '' (T6.tower.terminalBoundary s).support))
    (hKprot_disj_r6Reg : Disjoint K_prot
      (T6.Φ '' ((dec.r₆ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
        (dec.terminalToSigma s).1.2.2.1 (dec.terminalToSigma s).1.2.2.2.1
        (dec.terminalToSigma s).1.2.2.2.2).surface.parametrization ''
        (dec.r₆ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
        (dec.terminalToSigma s).1.2.2.1 (dec.terminalToSigma s).1.2.2.2.1
        (dec.terminalToSigma s).1.2.2.2.2).surface.sites.regularInterior)))
    (hKprot_disj_r345 : Disjoint K_prot
      (T6.Φ '' ((dec.r₅ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
          (dec.terminalToSigma s).1.2.2.1 (dec.terminalToSigma s).1.2.2.2.1).surface.image ∪
        (dec.r₄ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
          (dec.terminalToSigma s).1.2.2.1).surface.image ∪
        ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles))))
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep T6.baseCarrier) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ x ∉ Ω_sub1E ∪ Ω_W, Φ x = x) ∧
      (∀ x ∈ K_prot ∪ O_bdy ∪ OG.obstacleWExt, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ Ω_sub1E ∪ Ω_W ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (range G.disc.disc.core) ∧
      Disjoint (range C'.disc.core) (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image) ∧
      P1BStep2GoodSurfaceHits P.orient C' (dec.r₃ i₁ i₂).surface T6.Φ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  -- Unpack the 6-level tower chain along `s`, identifying `(a₁, a₂) = (i₁, i₂)` cleanly via `cases`.
  rcases hσ : dec.terminalToSigma s with ⟨⟨a₁, a₂, i₃, i₄, i₅⟩, o_s⟩
  rw [hσ] at hs_handle hKprot_disj_r6Reg hKprot_disj_r345
  dsimp only at hs_handle hKprot_disj_r6Reg hKprot_disj_r345
  cases hs_handle
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₄ := dec.r₄ i₁ i₂ i₃
  let r₅ := dec.r₅ i₁ i₂ i₃ i₄
  let r₆ := dec.r₆ i₁ i₂ i₃ i₄ i₅
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach r₄ (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach r₅ (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hsub_h1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hsub_h3 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃
  have hsub_h4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄
  have hsub_h5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support := congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ r₃.body.trans (Tower.stage _)
  have hR4_sub_h3 : r₄.surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ r₄.body.trans (Tower.stage _)
  have hR5_sub_h4 : r₅.surface.image ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ r₅.body.trans (Tower.stage _)
  have hR6_sub_h5 : r₆.surface.image ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ r₆.body.trans (Tower.stage _)
  have hR3_T : r₃.surface.image ⊆ T6.tower.support := (hR3_sub_h2.trans hsub_h2).trans hsub_h1
  have hR4_T : r₄.surface.image ⊆ T6.tower.support := ((hR4_sub_h3.trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR5_T : r₅.surface.image ⊆ T6.tower.support := (((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR6_T : r₆.surface.image ⊆ T6.tower.support := ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR3_W : r₃.surface.image ⊆ T6.W := hR3_T.trans hT_sub_W
  have hR4_W : r₄.surface.image ⊆ T6.W := hR4_T.trans hT_sub_W
  have hR5_W : r₅.surface.image ⊆ T6.W := hR5_T.trans hT_sub_W
  have hR6_W : r₆.surface.image ⊆ T6.W := hR6_T.trans hT_sub_W
  have hR6_ΩW : T6.Φ '' r₆.surface.image ⊆ Ω_W :=
    (image_mono ((hR6_sub_h5.trans hsub_h5).trans (hsub_h4.trans hsub_h3))).trans hΩW_h2
  have hR5_ΩW : T6.Φ '' r₅.surface.image ⊆ Ω_W :=
    (image_mono ((hR5_sub_h4.trans hsub_h4).trans hsub_h3)).trans hΩW_h2
  have hR4_ΩW : T6.Φ '' r₄.surface.image ⊆ Ω_W :=
    (image_mono (hR4_sub_h3.trans hsub_h3)).trans hΩW_h2
  have hW_disj_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hO => H5.U_sub_ext l (T6.image_sub hx) hO
  have hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt :=
    G.disc.disc.disjoint_K.mono_left G.disc.disc.range_core_subset
  obtain ⟨hR34_inter, hR34_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₃ i₃ (dec.eq₄ i₁ i₂ i₃)
  obtain ⟨hR45_inter, hR45_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₄ i₄ (dec.eq₅ i₁ i₂ i₃ i₄)
  obtain ⟨hR56_inter, hR56_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₅ i₅ (dec.eq₆ i₁ i₂ i₃ i₄ i₅)
  have htb_germ_s : SameBoundaryGerm (T6.tower.terminalBoundary s).chart (r₆.surface.outgoingBoundary o_s.1).chart := by
    have hs_eq : s = dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := by
      rw [← hσ, dec.terminalToSigma.symm_apply_apply]
    rw [hs_eq, dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  have htb_supp_s : (T6.tower.terminalBoundary s).support = (r₆.surface.outgoingBoundary o_s.1).support :=
    htb_germ_s.framedCircle_image_eq
  let G_r6 := p1bStep3_outletDisk_retag_germ htb_germ_s G
  have hrot_s : r₆.surface.outletRotation o_s.1 = 1 := r₆.freeFactorUntwisted o_s.1 o_s.2
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    rintro (_ | _) h
    · cases h with | inl h1 => cases h1 | inr h2 => exact h2
    · rfl
  -- 9-piece compact decomposition of `T6.tower.support`
  let S_sib1 : Set complexTwoSpace := ⋃ j : r₁.Outlet, if j ≠ i₁ then (dec.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : r₂.Outlet, if j ≠ i₂ then (dec.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := r₁.surface.image ∪ S_sib1 ∪ r₂.surface.image ∪ S_sib2
  let S_sib3 : Set complexTwoSpace := ⋃ j : r₃.Outlet, if j ≠ i₃ then (dec.h₃ i₁ i₂ j).support else ∅
  let S_sib4 : Set complexTwoSpace := ⋃ j : r₄.Outlet, if j ≠ i₄ then (dec.h₄ i₁ i₂ i₃ j).support else ∅
  let S_sib5 : Set complexTwoSpace := ⋃ j : r₅.Outlet, if j ≠ i₅ then (dec.h₅ i₁ i₂ i₃ i₄ j).support else ∅
  let S_caps6 : Set complexTwoSpace := ⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image
  have hS_h5_eq : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support = r₆.surface.image ∪ S_caps6 := by
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact p1bStep3_stage6_support_eq ha₆ (dec.leaf₆ i₁ i₂ i₃ i₄ i₅)
  have hT_split : T6.tower.support =
      S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6 := by
    have h1 : T6.tower.support = r₁.surface.image ∪ S_sib1 ∪ (dec.h₁ i₁).support :=
      congrArg Tower.support dec.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (dec.h₁ i₁).support = r₂.surface.image ∪ S_sib2 ∪ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (dec.h₂ i₁ i₂).support = r₃.surface.image ∪ S_sib3 ∪ (dec.h₃ i₁ i₂ i₃).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ p1bStep3_uncapped_support_split i₃
    have h4 : (dec.h₃ i₁ i₂ i₃).support = r₄.surface.image ∪ S_sib4 ∪ (dec.h₄ i₁ i₂ i₃ i₄).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ p1bStep3_uncapped_support_split i₄
    have h5 : (dec.h₄ i₁ i₂ i₃ i₄).support = r₅.surface.image ∪ S_sib5 ∪ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ p1bStep3_uncapped_support_split i₅
    rw [h1, h2, h3, h4, h5, hS_h5_eq]; simp only [S_out3, union_assoc]
  have hS_out3_sub : S_out3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have hS_sib3_sub : S_sib3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  have hS_sib4_sub : S_sib4 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hS_sib5_sub : S_sib5 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  have hS_caps6_sub : S_caps6 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inr hx
  have hS_out3_cpt : IsCompact S_out3 :=
    ((r₁.surface.isCompact_image.union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₁ j).compact_support; exact isCompact_empty)).union
      r₂.surface.isCompact_image).union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₂ i₁ j).compact_support; exact isCompact_empty)
  have hS_sib3_cpt : IsCompact S_sib3 :=
    isCompact_iUnion fun j => by split_ifs; exact (dec.h₃ i₁ i₂ j).compact_support; exact isCompact_empty
  have hS_sib4_cpt : IsCompact S_sib4 :=
    isCompact_iUnion fun j => by split_ifs; exact (dec.h₄ i₁ i₂ i₃ j).compact_support; exact isCompact_empty
  have hS_sib5_cpt : IsCompact S_sib5 :=
    isCompact_iUnion fun j => by split_ifs; exact (dec.h₅ i₁ i₂ i₃ i₄ j).compact_support; exact isCompact_empty
  have hS_caps6_cpt : IsCompact S_caps6 :=
    r₆.surface.sites.finite.isCompact_biUnion fun p _ => (r₆.cap p).isCompact_image
  have hT_cont : ContinuousOn T6.Φ T6.tower.support := T6.smooth.continuousOn.mono hT_sub_W
  let K_colL : Set M := range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cl : IsClosed K_colL :=
    ((isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))).isClosed
  have hKcolL_disj_h1 : Disjoint K_colL (T6.Φ '' (dec.h₁ i₁).support) := hCol_l i₁
  -- Interior containment and layer disjointness
  have hR6_int_sub_h5 : r₆.surface.interiorImage ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR5_int_sub_h4 : r₅.surface.interiorImage ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR4_int_sub_h3 : r₄.surface.interiorImage ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR3_int_sub_h2 : r₃.surface.interiorImage ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hh5_int_h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ ((dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
  have hh4_int_h3 : (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ ((dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
  have hh3_int_h2 : (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ ((dec.h₃ i₁ i₂ i₃).nostrict.trans (ha₃.inside i₃))
  have hh2_int_h1 : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
  have hSout3_disj_h2 : Disjoint S_out3 (dec.h₂ i₁ i₂).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨⟨(ha₁.interior_disjoint i₁).symm.mono r₁.body hh2_int_h1, ?_⟩,
      (ha₂.interior_disjoint i₂).symm.mono_left r₂.body⟩, ?_⟩
    · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) (hh2_int_h1 hx2) hj
      · exact hj
    · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hx2 hj
      · exact hj
  have hS3_disj_h3 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3) (dec.h₃ i₁ i₂ i₃).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hSout3_disj_h2.mono_right hh3_int_h2, (ha₃.interior_disjoint i₃).symm.mono_left r₃.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx3; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₃.sibling_interior_disjoint hji.symm) hx3 hj
    · exact hj
  have hS4_disj_h4 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4)
      (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS3_disj_h3.mono_right hh4_int_h3, (ha₄.interior_disjoint i₄).symm.mono_left r₄.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx4; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₄.sibling_interior_disjoint hji.symm) hx4 hj
    · exact hj
  have hS5_disj_h5 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5) (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS4_disj_h4.mono_right hh5_int_h4, (ha₅.interior_disjoint i₅).symm.mono_left r₅.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx5; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₅.sibling_interior_disjoint hji.symm) hx5 hj
    · exact hj
  have hScaps6_disj_r6Reg : Disjoint S_caps6 (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hcap ⟨x, hx_reg, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap
    have hct : r₆.surface.parametrization x ∈ (r₆.cap p).attachingBoundary.support :=
      r₆.contact rfl hp ▸ ⟨mem_image_of_mem _ hx_reg.1.1, hzp⟩
    rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
      (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₆.surface.parametrization x =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle p .first v) := by
      rw [← hv, r₆.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl
    have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles hp .first v)).1 hax
    exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles hp .first v)
  have hHigher5_disj_r5Reg : Disjoint (S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₅.surface.parametrization '' r₅.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₅.Outlet, r₅.surface.parametrization x ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).support := by
      rcases hh with (hs5 | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji; exact ⟨j, hj⟩; exact hj.elim
      · exact ⟨i₅, hR6_sub_h5 hr6⟩
      · exact ⟨i₅, hS_h5_eq.symm ▸ Or.inr hc6⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₅.surface.parametrization x ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
      ha₅.contact j ▸ ⟨r₅.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₅.entry j).framedCircle_image_eq, (r₅.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₅.surface.parametrization x =
        r₅.surface.parametrization (r₅.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₅.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₅.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₅.surface.sites.axisCircles_subset_interior (r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  have hHigher4_disj_r4Reg : Disjoint (S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₄.surface.parametrization '' r₄.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₄.Outlet, r₄.surface.parametrization x ∈ (dec.h₄ i₁ i₂ i₃ j).support := by
      rcases hh with (((hs4 | hr5) | hs5) | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs4
        split_ifs at hj with hji; exact ⟨j, hj⟩; exact hj.elim
      · exact ⟨i₄, hR5_sub_h4 hr5⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji
        · exact ⟨i₄, congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j hj⟩
        · exact hj.elim
      · exact ⟨i₄, hsub_h5 (hR6_sub_h5 hr6)⟩
      · exact ⟨i₄, hsub_h5 (hS_h5_eq.symm ▸ Or.inr hc6)⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₄.surface.parametrization x ∈ (dec.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
      ha₄.contact j ▸ ⟨r₄.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₄.entry j).framedCircle_image_eq, (r₄.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₄.surface.parametrization x =
        r₄.surface.parametrization (r₄.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₄.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₄.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₄.surface.sites.axisCircles_subset_interior (r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  -- `G` disjointness from `K_colL`, `r₆.regularInterior`, `r₃ ∪ r₄ ∪ r₅`
  have hG_bdy_eq : G.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} =
      T6.Φ '' (T6.tower.terminalBoundary s).support := p1bStep3_outletDisk_core_bdy_eq G
  have hKcolL_disj_G : Disjoint K_colL (range G.disc.disc.core) := by
    rw [disjoint_left]; rintro _ hK ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hK_base : K_colL ⊆ T6.baseCarrier :=
        union_subset subset_union_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inr hz, rfl⟩)
      exact hG_open_own u.1 hu (hcore ▸ hK_base hK)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : G.disc.disc.core u ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support := by
        rw [← htb_supp_s, ← hG_bdy_eq]; exact ⟨u, hu1, rfl⟩
      have hsub_h1' : (r₆.surface.outgoingBoundary o_s.1).support ⊆ (dec.h₁ i₁).support :=
        (((r₆.surface.outgoingBoundary_subset_interior o_s.1).trans sdiff_subset).trans hR6_sub_h5).trans
          (((hsub_h5.trans hsub_h4).trans hsub_h3).trans hsub_h2)
      exact disjoint_left.mp hKcolL_disj_h1 hK (image_mono hsub_h1' hmem)
  have hG_disj_r6Reg : Disjoint (range G.disc.disc.core)
      (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ hx_reg.1.1)), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : T6.Φ (r₆.surface.parametrization x) ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support := by
        rw [← htb_supp_s, ← hG_bdy_eq]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨z, hz, hzEq⟩ := hmem
      have hz_T : z ∈ T6.tower.support := hR6_T ((r₆.surface.outgoingBoundary_subset_interior o_s.1 hz).1)
      have hzx := T6.injective (hT_sub_W hz_T) (hR6_W (mem_image_of_mem _ hx_reg.1.1)) hzEq
      rw [hzx, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle] at hz
      obtain ⟨v, hv⟩ := hz
      rw [r₆.surface.circle_outgoingBoundary o_s.1] at hv
      have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)).1 hv.symm
      exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)
  have hsBdy_disj_r345 : Disjoint (T6.tower.terminalBoundary s).support
      (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image) := by
    rw [htb_supp_s]
    have h_int5 : (r₆.surface.outgoingBoundary o_s.1).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
      (r₆.surface.outgoingBoundary_subset_interior o_s.1).trans hR6_int_sub_h5
    exact ((ha₅.interior_disjoint i₅).mono h_int5 r₅.body).union_right
      ((ha₄.interior_disjoint i₄).mono (h_int5.trans hh5_int_h4) r₄.body) |>.union_right
      ((ha₃.interior_disjoint i₃).mono ((h_int5.trans hh5_int_h4).trans hh4_int_h3) r₃.body)
  have hG_disj_r345 : Disjoint (range G.disc.disc.core)
      (T6.Φ '' (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image)) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hzT : z ∈ T6.tower.support := by
        rcases hz with (h5 | h4) | h3; exact hR5_T h5; exact hR4_T h4; exact hR3_T h3
      exact hG_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : T6.Φ z ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
        rw [← hG_bdy_eq]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hmem
      have hzT : z ∈ T6.tower.support := by
        rcases hz with (h5 | h4) | h3; exact hR5_T h5; exact hR4_T h4; exact hR3_T h3
      have hwz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hw)) (hT_sub_W hzT) hwEq
      exact Set.disjoint_left.mp hsBdy_disj_r345 (hwz ▸ hw) hz
  -- Initial disjointness of `C` from `r₆`, `r₅`, `r₄` (from `hC_disj_base_sdiff` + `hGood_r3`)!
  have hr456_disj_r3Reg : ∀ z, (z ∈ r₆.surface.image ∨ z ∈ r₅.surface.image ∨ z ∈ r₄.surface.image) →
      z ∉ r₃.surface.parametrization '' r₃.surface.sites.regularInterior := by
    intro z hz ⟨x, hx_reg, hxEq⟩
    have hz_h3 : z ∈ (dec.h₃ i₁ i₂ i₃).support := by
      rcases hz with h6 | h5 | h4
      · exact hsub_h4 (hsub_h5 (hR6_sub_h5 h6))
      · exact hsub_h4 (hR5_sub_h4 h5)
      · exact hR4_sub_h3 h4
    have hct : z ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
      ha₃.contact i₃ ▸ ⟨r₃.body (hxEq ▸ mem_image_of_mem _ hx_reg.1.1), hz_h3⟩
    rw [(ha₃.entry i₃).framedCircle_image_eq, (r₃.outletCircle i₃).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₃.surface.parametrization x =
        r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 v) := by
      rw [hxEq, ← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary i₃.1]; rfl
    have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)
  have hC_disj_r654 : ∀ S_ch : Set complexTwoSpace,
      (∀ z ∈ S_ch, z ∈ r₆.surface.image ∨ z ∈ r₅.surface.image ∨ z ∈ r₄.surface.image) →
      Disjoint (range C.disc.core) (T6.Φ '' S_ch) := by
    intro S_ch hSub
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
    have hzT : z ∈ T6.tower.support := by
      rcases hSub z hz with h6 | h5 | h4; exact hR6_T h6; exact hR5_T h5; exact hR4_T h4
    by_cases hr3 : T6.Φ z ∈ T6.Φ '' r₃.surface.image
    · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hGood_r3.2 u (hEq ▸ hr3)
      have hzx := T6.injective (hT_sub_W hzT) (hR3_W (mem_image_of_mem _ hx_reg.1.1)) (hEq.trans hxEq.symm)
      exact hr456_disj_r3Reg z (hSub z hz) ⟨x, hx_reg, hzx.symm⟩
    · exact disjoint_left.mp hC_disj_base_sdiff ⟨u, rfl⟩ ⟨Or.inl ⟨z, Or.inl hzT, hEq⟩, hEq ▸ hr3⟩
  have hC_disj_r6 : Disjoint (range C.disc.core) (T6.Φ '' r₆.surface.image) :=
    hC_disj_r654 _ fun _ h => Or.inl h
  have hC_disj_r5 : Disjoint (range C.disc.core) (T6.Φ '' r₅.surface.image) :=
    hC_disj_r654 _ fun _ h => Or.inr (Or.inl h)
  have hC_disj_r4 : Disjoint (range C.disc.core) (T6.Φ '' r₄.surface.image) :=
    hC_disj_r654 _ fun _ h => Or.inr (Or.inr h)
  -- Include `X_r3 := range C.core ∩ T6.Φ '' r₃.surface.image` in `X_keep'` for Steps 1–3 so `hGood_r3` is untouched!
  let X_r3 : Set M := range C.disc.core ∩ T6.Φ '' r₃.surface.image
  have hXr3_fin : X_r3.Finite :=
    (hGood_r3.1.image C.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
  let X_keep1 : Set M := X_keep ∪ X_r3
  have hXk1_fin : X_keep1.Finite := hX_fin.union hXr3_fin
  have hXk1_disj_G : Disjoint X_keep1 (range G.disc.disc.core) :=
    hX_disj_G.union_left (hG_disj_r345.symm.mono (inter_subset_right.trans (image_mono subset_union_right)) Subset.rfl)
  have hXr3_disj_r654 : ∀ S_ch : Set complexTwoSpace,
      (∀ z ∈ S_ch, z ∈ r₆.surface.image ∨ z ∈ r₅.surface.image ∨ z ∈ r₄.surface.image) →
      Disjoint X_r3 (T6.Φ '' S_ch) := fun S_ch hSub =>
    (hC_disj_r654 S_ch hSub).mono_left inter_subset_left
  -- **Step 1 (`G → r₆`)**: `p1bStep3_clear_outletDisk_crossings_to_stage6` with `B_excl = ∅, K_pt = ∅`!
  let S_rest1 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ S_caps6
  have hSrest1_sub : S_rest1 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hR5_T) hS_sib5_sub) hS_caps6_sub
  have hSrest1_cpt : IsCompact S_rest1 :=
    ((((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union r₅.surface.isCompact_image).union
      hS_sib5_cpt).union hS_caps6_cpt
  let K_rest1 : Set M := T6.Φ '' S_rest1
  have hKrest1_cl : IsClosed K_rest1 := (hSrest1_cpt.image_of_continuousOn (hT_cont.mono hSrest1_sub)).isClosed
  let Z_1 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ K_colL ∪ K_rest1
  have hclZ1_eq : closure Z_1 = OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ K_colL ∪ K_rest1 := by
    dsimp only [Z_1]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      hKcolL_cl.closure_eq, hKrest1_cl.closure_eq]
  have hG_Krest1_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_rest1}.Finite := by
    let u1 : ClosedD2 := ⟨complexToEuc2CLE_A8 (1 : ℂ),
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, norm_one])⟩
    refine (finite_singleton u1).subset fun u hu => ?_
    rcases hu with ⟨z, hz, hEq⟩
    have hu1 : ‖(u : Euc2)‖ = 1 := by
      by_contra hne1
      have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hlt (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
    let w : ℂ := complexToEuc2CLE_A8.symm u.1
    have hw1 : ‖w‖ = 1 := (complexToEuc2CLE_A8_symm_norm u.1).trans hu1
    have hw_att : (w, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hw1, rfl⟩
    have hcol := G_r6.collar.self_of_nhdsSet hw_att
    have h2 : complexTwoToEuc4CLE_A8 (w, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [w, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ ((r₆.surface.outgoingBoundary o_s.1).chart (w, 0)) =
      G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (w, 0)) at hcol
    rw [h2, G.disc.disc.extMap_eq] at hcol
    let wu : unitCircle := ⟨w, mem_unitCircleSet.mpr hw1⟩
    have hchart_eq : (r₆.surface.outgoingBoundary o_s.1).chart (w, 0) =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      congrFun (r₆.surface.circle_outgoingBoundary o_s.1) wu
    have hz_eq : z = r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      T6.injective (hT_sub_W (hSrest1_sub hz))
        (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1))
        (hEq.trans (hcol.symm.trans (congrArg T6.Φ hchart_eq)))
    rcases hz with hrest5 | hcap6
    · exfalso
      exact disjoint_left.mp hS5_disj_h5 hrest5 (hz_eq ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
        mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu))))
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
      have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
        r₆.contact rfl hp ▸ ⟨hz_eq ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1, hzp⟩
      rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
        (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
          (r₆.surface.outgoingBoundary o_s.1).circle wu := by
        rw [hv, hz_eq, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
      obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
      rw [hFree_second o_s.2] at h2ov
      have hw_eq1 : w = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
      rw [mem_singleton_iff]; apply Subtype.ext
      change u.1 = complexToEuc2CLE_A8 (1 : ℂ)
      rw [← hw_eq1]; exact (complexToEuc2CLE_A8.apply_symm_apply u.1).symm
  have hGZ1_fin : {u : ClosedD2 | G_r6.disc.disc.core u ∈ closure Z_1}.Finite := by
    rw [hclZ1_eq]
    refine (hKprot_G_fin.union hG_Krest1_fin).subset fun u hu => ?_
    rcases hu with ((((hO | hK) | hOb) | hCol') | hR)
    · exact (disjoint_left.mp hG_obs (mem_range_self u) hO).elim
    · exact Or.inl hK
    · exact (disjoint_left.mp hObdy_disj hOb (Or.inr (mem_range_self u))).elim
    · exact (disjoint_left.mp hKcolL_disj_G hCol' (mem_range_self u)).elim
    · exact Or.inr hR
  let q_seam_s : M := T6.Φ (r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI))
  have hqSeam_s_in_sBdy : q_seam_s ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
    rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
    exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
  have hqSeam_s_in_G : q_seam_s ∈ range G.disc.disc.core := by
    have hmem := hqSeam_s_in_sBdy; rw [← hG_bdy_eq] at hmem
    rcases hmem with ⟨u, _, hEq⟩; exact ⟨u, hEq⟩
  have hqSeam_s_nclZ1 : q_seam_s ∉ closure Z_1 := by
    rw [hclZ1_eq]
    have hq_W : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1)
    rintro ((((hO | hK) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_sBdy hK hqSeam_s_in_sBdy
    · exact disjoint_left.mp hObdy_disj hOb (Or.inr hqSeam_s_in_G)
    · exact disjoint_left.mp hKcolL_disj_G hCol' hqSeam_s_in_G
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest1_sub hz)) hq_W hEq
      rcases hz with hrest5 | hcap6
      · exact disjoint_left.mp hS5_disj_h5 hrest5 (hzz ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
          mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI))))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
        have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
          r₆.contact rfl hp ▸ ⟨hzz ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, hzp⟩
        rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
          (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
        obtain ⟨v, hv⟩ := hct
        have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
            (r₆.surface.outgoingBoundary o_s.1).circle p1bStep2_unitI := by
          rw [hv, hzz, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
        obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
        rw [hFree_second o_s.2] at h2ov
        have hI1 : (p1bStep2_unitI : ℂ) = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
        have him := congrArg Complex.im hI1
        norm_num [p1bStep2_unitI] at him
  have hqSeam_s_nC : q_seam_s ∉ range C.disc.core := fun hC =>
    disjoint_left.mp hC_disj_r6 hC ⟨_, mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
      (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, rfl⟩
  have hqSeam_s_nX1 : q_seam_s ∉ X_keep1 := fun hX =>
    disjoint_left.mp hXk1_disj_G hX hqSeam_s_in_G
  have hCG_nclZ1 : Disjoint (range C.disc.core ∩ range G_r6.disc.disc.core) (closure Z_1) := by
    rw [hclZ1_eq, disjoint_left]; rintro _ ⟨⟨u, rfl⟩, ⟨y, hyEq⟩⟩ ((((hO | hK) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hG_obs ⟨y, hyEq⟩ hO
    · exact disjoint_left.mp hCG_disj_Kprot ⟨⟨u, rfl⟩, ⟨y, hyEq⟩⟩ hK
    · exact disjoint_left.mp hObdy_disj hOb (Or.inr ⟨y, hyEq⟩)
    · exact disjoint_left.mp hKcolL_disj_G hCol' ⟨y, hyEq⟩
    · rcases hR with ⟨z, hz, hzEq⟩
      have hy_lt : ‖y.1‖ < 1 := (hCG_transv u y hyEq.symm).2.1
      have hcore : G.disc.disc.core y = G.disc.disc.extMap (euc2ProdToEuc4 (y.1, 0)) :=
        (G.disc.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own y.1 hy_lt (hcore ▸ hyEq ▸ hzEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hXk1_OX1, hΦ₁_out, hΦ₁_Z1, hΦ₁_OX1,
      hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hC1_disj_G, hGood_r6_sdiff⟩ :=
    p1bStep3_clear_outletDisk_crossings_to_stage6 P.orient C r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR6_W o_s.1 hrot_s G_r6 hG_fin
      (fun u hu hR6 => hG_open_own u hu (by rcases hR6 with ⟨z, hz, hEq⟩; exact hEq ▸ Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩))
      (empty_subset _) (disjoint_empty _) hΩs_open hG_Ωs hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      hGZ1_fin hqSeam_s_nclZ1 hqSeam_s_nC hqSeam_s_nX1 hXk1_fin hXk1_disj_G
      hCG_fin hCG_transv hCG_simple_C hCG_simple_G hCG_nclZ1
      (by simpa [sdiff_empty] using hC_disj_r6) hGen
  have hGood_r6 : P1BStep2GoodSurfaceHits P.orient C₁ r₆.surface T6.Φ :=
    close3A_goodHits_of_sdiff_empty C₁ r₆.surface T6.Φ hGood_r6_sdiff
  have hΦ₁_r3 : ∀ x ∈ T6.Φ '' r₃.surface.image, Φ₁ x = x := fun x hx =>
    hΦ₁_Z1 x (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))))) hx))
  obtain ⟨_, hC1_r3_eq, hGood_r3_1⟩ :=
    close3A_goodHits_preserved_by_diffeo Φ₁ r₃.surface T6.Φ hCo₁_pt hΦ₁_r3 hOX1_o
      (subset_union_right.trans hXk1_OX1) hΦ₁_OX1 hGood_r3
  have hC1_disj_r5 : Disjoint (range C₁.disc.core) (T6.Φ '' r₅.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hR5
    have hfix := hΦ₁_Z1 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inr hz))) hR5))
    exact disjoint_left.mp hC_disj_r5 hyC (Φ₁.injective hfix.symm ▸ hR5)
  have hC1_disj_r4 : Disjoint (range C₁.disc.core) (T6.Φ '' r₄.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hR4
    have hfix := hΦ₁_Z1 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))) hR4))
    exact disjoint_left.mp hC_disj_r4 hyC (Φ₁.injective hfix.symm ▸ hR4)
  -- **Step 2 (`r₆ → r₅`)**: `p1bStep2_clear_childSurface_to_parent`
  let S_rest2 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ S_sib5 ∪ S_caps6
  have hSrest2_sub : S_rest2 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hS_sib5_sub) hS_caps6_sub
  have hSrest2_cpt : IsCompact S_rest2 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union hS_sib5_cpt).union hS_caps6_cpt
  let K_rest2 : Set M := T6.Φ '' S_rest2
  have hKrest2_cl : IsClosed K_rest2 := (hSrest2_cpt.image_of_continuousOn (hT_cont.mono hSrest2_sub)).isClosed
  let Z_2 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2
  have hclZ2_eq : closure Z_2 =
      OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2 := by
    dsimp only [Z_2]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest2_cl.closure_eq]
  have hZ2_disj_r6Reg : Disjoint (closure Z_2)
      (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    rw [hclZ2_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₆.surface.parametrization x ∈ r₆.surface.image := mem_image_of_mem _ hx.1.1
    rcases hy with ((((hO | hK) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR6_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r6Reg hK ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR6_T hx_img), rfl⟩))
    · exact disjoint_left.mp hG_disj_r6Reg hG ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (((hR6_sub_h5 hx_img |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest2_sub hz)) (hR6_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inr h3))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inr h4)))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inr h5)
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hScaps6_disj_r6Reg h6 (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r6 : M := T6.Φ (r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI))
  have hqSeam_r6_nclZ2 : q_seam_r6 ∉ closure Z_2 := by
    rw [hclZ2_eq]
    have hq_r5 := r₅.surface.sites.axisCircles_subset_interior
      (r₅.surface.sites.generatingCircle_axisCircles i₅.1.1.2 i₅.1.2 p1bStep2_unitI)
    have hq_W : r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR5_W (mem_image_of_mem _ hq_r5.1)
    rintro (((((hO | hK) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inl (mem_image_of_mem _ hq_r5.1))))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR5_T (mem_image_of_mem _ hq_r5.1)), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inl (mem_image_of_mem _ hq_r5.1))))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR5_sub_h4 (mem_image_of_mem _ hq_r5.1) |> hsub_h4) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest2_sub hz)) hq_W hEq
      rcases hz with (h4rest | hsib5) | hcaps6
      · exact disjoint_left.mp hS4_disj_h4 h4rest
          (hzz ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r5))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib5
        split_ifs at hj with hji
        · have hct : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
            ha₅.contact j ▸ ⟨r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1), hj⟩
          rw [(ha₅.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₅.surface
            (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcaps6
        have h3 : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
        exact disjoint_left.mp (ha₅.interior_disjoint i₅) h3 (r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1))
  obtain ⟨Φ₂, C₂, O_X2, _, hOX2_o, hXk2_OX2, hΦ₂_out, hΦ₂_Z2, hΦ₂_OX2,
      hFr₂, _, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgerm₂, hC2_disj_r6, hGood_r5, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C₁ r₅.surface r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR5_W hR6_W hR56_inter i₅.1 hR56_germ
      hΩW_open hR6_ΩW hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hZ2_disj_r6Reg hqSeam_r6_nclZ2 hXk1_fin
      ((hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩)).union_left
        (hXr3_disj_r654 _ fun _ h => Or.inl h))
      hGen₁ hGood_r6 (close3A_goodHits_of_disjoint C₁ r₅.surface T6.Φ hC1_disj_r5)
  have hΦ₂_r3 : ∀ x ∈ T6.Φ '' r₃.surface.image, Φ₂ x = x := fun x hx =>
    hΦ₂_Z2 x (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))) hx))
  obtain ⟨_, hC2_r3_eq, hGood_r3_2⟩ :=
    close3A_goodHits_preserved_by_diffeo Φ₂ r₃.surface T6.Φ hCo₂_pt hΦ₂_r3 hOX2_o
      (by rw [hC1_r3_eq]; exact subset_union_right.trans (subset_union_left.trans hXk2_OX2)) hΦ₂_OX2 hGood_r3_1
  have hC2_disj_G : Disjoint (range C₂.disc.core) (range G.disc.disc.core) := by
    rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC1, rfl⟩ hG
    have hfix := hΦ₂_Z2 _ (Or.inl (Or.inl (Or.inr hG)))
    exact disjoint_left.mp hC1_disj_G hyC1 (Φ₂.injective hfix.symm ▸ hG)
  have hC2_disj_r4 : Disjoint (range C₂.disc.core) (T6.Φ '' r₄.surface.image) := by
    rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC1, rfl⟩ hR4
    have hfix := hΦ₂_Z2 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))) hR4))
    exact disjoint_left.mp hC1_disj_r4 hyC1 (Φ₂.injective hfix.symm ▸ hR4)
  -- **Step 3 (`r₅ → r₄`)**: `p1bStep2_clear_childSurface_to_parent`
  let S_rest3 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest3_sub : S_rest3 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hS_sib4_sub) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest3_cpt : IsCompact S_rest3 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      hS_sib4_cpt).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest3 : Set M := T6.Φ '' S_rest3
  have hKrest3_cl : IsClosed K_rest3 := (hSrest3_cpt.image_of_continuousOn (hT_cont.mono hSrest3_sub)).isClosed
  let Z_3 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3
  have hclZ3_eq : closure Z_3 =
      OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3 := by
    dsimp only [Z_3]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest3_cl.closure_eq]
  have hZ3_disj_r5Reg : Disjoint (closure Z_3)
      (T6.Φ '' (r₅.surface.parametrization '' r₅.surface.sites.regularInterior)) := by
    rw [hclZ3_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₅.surface.parametrization x ∈ r₅.surface.image := mem_image_of_mem _ hx.1.1
    rcases hy with ((((hO | hK) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR5_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inl hx_img)))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR5_T hx_img), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inl hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR5_sub_h4 hx_img |> hsub_h4) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest3_sub hz)) (hR5_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inr h1))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inr h2)))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inr h3)
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inl h4)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r5 : M := T6.Φ (r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI))
  have hqSeam_r5_nclZ3 : q_seam_r5 ∉ closure Z_3 := by
    rw [hclZ3_eq]
    have hq_r4 := r₄.surface.sites.axisCircles_subset_interior
      (r₄.surface.sites.generatingCircle_axisCircles i₄.1.1.2 i₄.1.2 p1bStep2_unitI)
    have hq_W : r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR4_W (mem_image_of_mem _ hq_r4.1)
    rintro (((((hO | hK) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1))))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR4_T (mem_image_of_mem _ hq_r4.1)), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1))))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (hR4_sub_h3 (mem_image_of_mem _ hq_r4.1) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest3_sub hz)) hq_W hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inl h0))
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inr h1))
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inr h2)
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h3
        split_ifs at hj with hji
        · have hct : z ∈ (dec.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
            ha₄.contact j ▸ ⟨r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1), hj⟩
          rw [(ha₄.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₄.surface
            (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h4
        split_ifs at hj with hji
        · have hz_h4 : z ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
            by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support
            · rw [(ha₅.entry j).framedCircle_image_eq] at hbd
              exact hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior j.1 hbd)
            · exact (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸
                ((dec.h₅ i₁ i₂ i₃ i₄ j).nostrict.trans (ha₅.inside j))) ⟨hj, hbd⟩
          exact disjoint_left.mp (ha₄.interior_disjoint i₄) hz_h4 (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
        · exact hj
      · have hz_int5 : z ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
          by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).attachingBoundary.support
          · rw [(ha₅.entry i₅).framedCircle_image_eq] at hbd
            exact hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior i₅.1 hbd)
          · exact hh5_int_h4 ⟨hR6_sub_h5 h5, hbd⟩
        exact disjoint_left.mp (ha₄.interior_disjoint i₄) hz_int5 (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp h6
        have h3 : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
        exact disjoint_left.mp (ha₄.interior_disjoint i₄) (hh5_int_h4 h3) (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
  obtain ⟨Φ₃, C₃, O_X3, _, hOX3_o, hXk3_OX3, hΦ₃_out, hΦ₃_Z3, hΦ₃_OX3,
      hFr₃, _, hCo₃, hCo₃_pt, hGen₃, hsi₃, hgerm₃, hC3_disj_r5, hGood_r4, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C₂ r₄.surface r₅.surface
      T6.openW T6.smooth T6.injective T6.regular hR4_W hR5_W hR45_inter i₄.1 hR45_germ
      hΩW_open hR5_ΩW hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hZ3_disj_r5Reg hqSeam_r5_nclZ3 hXk1_fin
      ((hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR5_T hz), rfl⟩)).union_left
        (hXr3_disj_r654 _ fun _ h => Or.inr (Or.inl h)))
      hGen₂ hGood_r5 (close3A_goodHits_of_disjoint C₂ r₄.surface T6.Φ hC2_disj_r4)
  have hΦ₃_r3 : ∀ x ∈ T6.Φ '' r₃.surface.image, Φ₃ x = x := fun x hx =>
    hΦ₃_Z3 x (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))) hx))
  obtain ⟨_, _, hGood_r3_3⟩ :=
    close3A_goodHits_preserved_by_diffeo Φ₃ r₃.surface T6.Φ hCo₃_pt hΦ₃_r3 hOX3_o
      (by rw [hC2_r3_eq, hC1_r3_eq]; exact subset_union_right.trans (subset_union_left.trans hXk3_OX3)) hΦ₃_OX3 hGood_r3_2
  have hC3_disj_G : Disjoint (range C₃.disc.core) (range G.disc.disc.core) := by
    rw [hCo₃, disjoint_left]; rintro _ ⟨y, hyC2, rfl⟩ hG
    have hfix := hΦ₃_Z3 _ (Or.inl (Or.inl (Or.inr hG)))
    exact disjoint_left.mp hC2_disj_G hyC2 (Φ₃.injective hfix.symm ▸ hG)
  have hC3_disj_r6 : Disjoint (range C₃.disc.core) (T6.Φ '' r₆.surface.image) := by
    rw [hCo₃, disjoint_left]; rintro _ ⟨y, hyC2, rfl⟩ hR6
    have hfix := hΦ₃_Z3 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6))
    exact disjoint_left.mp hC2_disj_r6 hyC2 (Φ₃.injective hfix.symm ▸ hR6)
  -- **Step 4 (`r₄ → r₃`)**: `p1bStep2_clear_childSurface_to_parent` preserving existing `hGood_r3_3`!
  let S_rest4 : Set complexTwoSpace :=
    S_out3 ∪ S_sib3 ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest4_sub : S_rest4 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hS_sib3_sub) hS_sib4_sub) hR5_T) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest4_cpt : IsCompact S_rest4 :=
    (((((hS_out3_cpt.union hS_sib3_cpt).union hS_sib4_cpt).union
      r₅.surface.isCompact_image).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest4 : Set M := T6.Φ '' S_rest4
  have hKrest4_cl : IsClosed K_rest4 := (hSrest4_cpt.image_of_continuousOn (hT_cont.mono hSrest4_sub)).isClosed
  let Z_4 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4
  have hclZ4_eq : closure Z_4 =
      OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4 := by
    dsimp only [Z_4]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest4_cl.closure_eq]
  have hZ4_disj_r4Reg : Disjoint (closure Z_4)
      (T6.Φ '' (r₄.surface.parametrization '' r₄.surface.sites.regularInterior)) := by
    rw [hclZ4_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₄.surface.parametrization x ∈ r₄.surface.image := mem_image_of_mem _ hx.1.1
    rcases hy with ((((hO | hK) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR4_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inr hx_img)))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR4_T hx_img), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inr hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol' ⟨_, (hR4_sub_h3 hx_img |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest4_sub hz)) (hR4_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inl h0))
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inr h1)
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inl h2)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inr h3)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inr h4))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r4 : M := T6.Φ (r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI))
  have hqSeam_r4_nclZ4 : q_seam_r4 ∉ closure Z_4 := by
    rw [hclZ4_eq]
    have hq_r3 := r₃.surface.sites.axisCircles_subset_interior
      (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 p1bStep2_unitI)
    have hq_W : r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR3_W (mem_image_of_mem _ hq_r3.1)
    rintro (((((hO | hK) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inr ⟨_, r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 p1bStep2_unitI, rfl⟩))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hq_r3.1)), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inr (mem_image_of_mem _ hq_r3.1)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol' ⟨_, hR3_sub_h2 (mem_image_of_mem _ hq_r3.1) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest4_sub hz)) hq_W hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hSout3_disj_h2 h0
          (hzz ▸ hR3_int_sub_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r3))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h1
        split_ifs at hj with hji
        · have hct : z ∈ (dec.h₃ i₁ i₂ j).attachingBoundary.support :=
            ha₃.contact j ▸ ⟨r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1), hj⟩
          rw [(ha₃.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₃.surface
            (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h2
        split_ifs at hj with hji
        · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
            by_cases hbd : z ∈ (dec.h₄ i₁ i₂ i₃ j).attachingBoundary.support
            · rw [(ha₄.entry j).framedCircle_image_eq] at hbd
              exact hR4_int_sub_h3 (r₄.surface.outgoingBoundary_subset_interior j.1 hbd)
            · exact (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸
                ((dec.h₄ i₁ i₂ i₃ j).nostrict.trans (ha₄.inside j))) ⟨hj, hbd⟩
          exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
          by_cases hbd : z ∈ (dec.h₄ i₁ i₂ i₃ i₄).attachingBoundary.support
          · rw [(ha₄.entry i₄).framedCircle_image_eq] at hbd
            exact hR4_int_sub_h3 (r₄.surface.outgoingBoundary_subset_interior i₄.1 hbd)
          · exact hh4_int_h3 ⟨hR5_sub_h4 h3, hbd⟩
        exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h4
        split_ifs at hj with hji
        · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
            by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support
            · rw [(ha₅.entry j).framedCircle_image_eq] at hbd
              exact hh4_int_h3 (hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior j.1 hbd))
            · exact hh4_int_h3 ((congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸
                ((dec.h₅ i₁ i₂ i₃ i₄ j).nostrict.trans (ha₅.inside j))) ⟨hj, hbd⟩)
          exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
          by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).attachingBoundary.support
          · rw [(ha₅.entry i₅).framedCircle_image_eq] at hbd
            exact hh4_int_h3 (hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior i₅.1 hbd))
          · exact hh4_int_h3 (hh5_int_h4 ⟨hR6_sub_h5 h5, hbd⟩)
        exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp h6
        have h3' : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
        exact disjoint_left.mp (ha₃.interior_disjoint i₃) (hh4_int_h3 (hh5_int_h4 h3')) (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
  obtain ⟨Φ₄, C₄, O_X4, _, hOX4_o, hXk4_OX4, hΦ₄_out, hΦ₄_Z4, hΦ₄_OX4,
      hFr₄, _, hCo₄, hCo₄_pt, hGen₄, hsi₄, hgerm₄, hC4_disj_r4, hGood_r3_4, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C₃ r₃.surface r₄.surface
      T6.openW T6.smooth T6.injective T6.regular hR3_W hR4_W hR34_inter i₃.1 hR34_germ
      hΩW_open hR4_ΩW hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hZ4_disj_r4Reg hqSeam_r4_nclZ4 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR4_T hz), rfl⟩))
      hGen₃ hGood_r4 hGood_r3_3
  -- Compose `Φ := Φ₁.trans (Φ₂.trans (Φ₃.trans Φ₄))` and collect all invariants!
  let Φ : SmoothDiffeo4D M := Φ₁.trans (Φ₂.trans (Φ₃.trans Φ₄))
  let O_X : Set M := O_X1 ∩ O_X2 ∩ O_X3 ∩ O_X4
  have hOX_o : IsOpen O_X := ((hOX1_o.inter hOX2_o).inter hOX3_o).inter hOX4_o
  have hX_OX : X_keep ⊆ O_X := fun x hx =>
    ⟨⟨⟨hXk1_OX1 (Or.inl hx), hXk2_OX2 (Or.inl (Or.inl hx))⟩,
      hXk3_OX3 (Or.inl (Or.inl hx))⟩, hXk4_OX4 (Or.inl hx)⟩
  have hΦ_out : ∀ x ∉ Ω_sub1E ∪ Ω_W, Φ x = x := fun x hx => by
    have h1 : x ∉ Ω_sub1E := fun h => hx (Or.inl h)
    have h2 : x ∉ Ω_W := fun h => hx (Or.inr h)
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_out x h1, hΦ₂_out x h2, hΦ₃_out x h2, hΦ₄_out x h2]
  have hΦ_fix : ∀ x ∈ K_prot ∪ O_bdy ∪ OG.obstacleWExt, Φ x = x := fun x hx => by
    have h1 : Φ₁ x = x := hΦ₁_Z1 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inr hK)))
      · exact Or.inl (Or.inl (Or.inr hO))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hE))))
    have h2 : Φ₂ x = x := hΦ₂_Z2 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hO)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))
    have h3 : Φ₃ x = x := hΦ₃_Z3 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hO)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))
    have h4 : Φ₄ x = x := hΦ₄_Z4 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hO)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x; rw [h1, h2, h3, h4]
  have hΦ_OX : ∀ x ∈ O_X, Φ x = x := fun x ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_OX1 x h1, hΦ₂_OX2 x h2, hΦ₃_OX3 x h3, hΦ₄_OX4 x h4]
  have hFr_eq : range C₄.disc.framing = Φ '' range C.disc.framing := by
    rw [hFr₄, hFr₃, hFr₂, hFr₁, ← image_comp, ← image_comp, ← image_comp]; rfl
  have hFr_sub : range C₄.disc.framing ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W := by
    rw [hFr_eq]; rintro _ ⟨x, hx, rfl⟩
    by_cases hmem : x ∈ Ω_sub1E ∪ Ω_W
    · have hΦm : Φ x ∈ Ω_sub1E ∪ Ω_W := by
        by_contra hnot
        exact hnot ((Φ.injective (hΦ_out (Φ x) hnot)).symm ▸ hmem)
      rcases hΦm with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · rw [hΦ_out x hmem]; exact Or.inl (Or.inl hx)
  have hFr_open_sub : C₄.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ Ω_sub1E ∪ Ω_W := by
    rintro _ ⟨p, hp, rfl⟩
    have hmem : C₄.disc.framing p ∈ Φ '' range C.disc.framing := hFr_eq ▸ mem_range_self p
    rcases hmem with ⟨_, ⟨q, rfl⟩, hq⟩
    by_cases hqΩ : C.disc.framing q ∈ Ω_sub1E ∪ Ω_W
    · have hΦm : C₄.disc.framing p ∈ Ω_sub1E ∪ Ω_W := by
        by_contra hnot
        have h1 : C₄.disc.framing p = C.disc.framing q :=
          Φ.injective ((hΦ_out _ hnot).trans hq.symm)
        exact hnot (h1.symm ▸ hqΩ)
      rcases hΦm with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · have hfix' : C₄.disc.framing p = C.disc.framing q := hq.symm.trans (hΦ_out _ hqΩ)
      by_cases hqo : (q.1 : Euc2) ∈ OpenD2
      · rw [hfix']; exact Or.inl (Or.inl ⟨q, hqo, rfl⟩)
      · exfalso
        have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        have hb : C.disc.framing q ∈ range b.map :=
          ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩).symm⟩
        exact disjoint_left.mp C₄.open_disj_bdy ⟨p, hp, rfl⟩ (hfix'.symm ▸ hb)
  have hCo_eq : range C₄.disc.core = Φ '' range C.disc.core := by
    rw [hCo₄, hCo₃, hCo₂, hCo₁, ← image_comp, ← image_comp, ← image_comp]; rfl
  have hCo_pt : ∀ u : Euc2, discCoreMap4D C₄.disc u = Φ (discCoreMap4D C.disc u) := fun u => by
    rw [hCo₄_pt u, hCo₃_pt u, hCo₂_pt u, hCo₁_pt u]; rfl
  have hC4_disj_G : Disjoint (range C₄.disc.core) (range G.disc.disc.core) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC3, rfl⟩ hG
    have hfix := hΦ₄_Z4 _ (Or.inl (Or.inl (Or.inr hG)))
    exact disjoint_left.mp hC3_disj_G hyC3 (Φ₄.injective hfix.symm ▸ hG)
  have hC4_disj_r5 : Disjoint (range C₄.disc.core) (T6.Φ '' r₅.surface.image) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC3, rfl⟩ hR5
    have hfix := hΦ₄_Z4 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))) hR5))
    exact disjoint_left.mp hC3_disj_r5 hyC3 (Φ₄.injective hfix.symm ▸ hR5)
  have hC4_disj_r6 : Disjoint (range C₄.disc.core) (T6.Φ '' r₆.surface.image) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC3, rfl⟩ hR6
    have hfix := hΦ₄_Z4 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6))
    exact disjoint_left.mp hC3_disj_r6 hyC3 (Φ₄.injective hfix.symm ▸ hR6)
  have hC4_disj_base_sdiff : Disjoint (range C₄.disc.core) (T6.baseCarrier \ T6.Φ '' r₃.surface.image) := by
    rw [disjoint_left]; rintro y hyC4 ⟨hyB, hynR3⟩
    have hfix_all : ∀ x, (x ∈ K_colL ∨
        x ∈ T6.Φ '' (S_out3 ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ S_caps6)) → Φ x = x := by
      intro x hx
      have h1 : Φ₁ x = x := hΦ₁_Z1 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      have h2 : Φ₂ x = x := hΦ₂_Z2 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      have h3 : Φ₃ x = x := hΦ₃_Z3 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h)
      have h4 : Φ₄ x = x := hΦ₄_Z4 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h)
      change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x; rw [h1, h2, h3, h4]
    have hcontra_fixed : Φ y = y → False := fun hfy => by
      rw [hCo_eq] at hyC4
      obtain ⟨x, hxC, hxEq⟩ := hyC4
      have hxy : x = y := Φ.injective (hxEq.trans hfy.symm)
      exact disjoint_left.mp hC_disj_base_sdiff (hxy ▸ hxC) ⟨hyB, hynR3⟩
    rcases hyB with ⟨z, hzT | hzL, rfl⟩ | hcol
    · rw [hT_split] at hzT
      rcases hzT with (((((((h0 | h3) | hs3) | h4) | hs4) | h5) | hs5) | h6) | hc6
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inl (Or.inl (Or.inl h0))), rfl⟩))
      · exact hynR3 ⟨z, h3, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inl (Or.inl (Or.inr hs3))), rfl⟩))
      · exact disjoint_left.mp hC4_disj_r4 hyC4 ⟨z, h4, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inl (Or.inr hs4)), rfl⟩))
      · exact disjoint_left.mp hC4_disj_r5 hyC4 ⟨z, h5, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inr hs5), rfl⟩))
      · exact disjoint_left.mp hC4_disj_r6 hyC4 ⟨z, h6, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inr hc6, rfl⟩))
    · exact hcontra_fixed (hfix_all _ (Or.inl (Or.inr ⟨z, hzL, rfl⟩)))
    · exact hcontra_fixed (hfix_all _ (Or.inl (Or.inl hcol)))
  exact ⟨Φ, C₄, O_X, hOX_o, hX_OX, hΦ_out, hΦ_fix, hΦ_OX, hFr_eq, hFr_sub, hFr_open_sub, hCo_eq, hCo_pt,
    hGen₄, hsi₄.trans (hsi₃.trans (hsi₂.trans hsi₁)), hgerm₄.trans (hgerm₃.trans (hgerm₂.trans hgerm₁)),
    hC4_disj_G, hC4_disj_base_sdiff, hGood_r3_4⟩


end PushOneCap7AxisOnly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_push_one_cap7_to_r3_axisOnly
