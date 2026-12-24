/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamBC_ExactPoleSeamAlignment4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC1_PoleToDonorMultiSlotRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_InstCross`: Concrete `SwFinal_98.SwFinalInstCrossPack` Closer (`#26, #32, #36, #37`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D`)

Compact (`≤ 26 KB`), concrete cross-pack assembly module wiring `SwFinal_SeamBC` + `SwFinal_GroupD` +
`SwFinal_GroupC1` + `SwFinal_Room01` directly into **`SwFinal_98.SwFinalInstCrossPack`** while
simultaneously preserving **`SwFinal_98.SwFinalInstBPack`** and **`SwFinal_98.SwFinalInstCPack`**:

1. **Canonical A±/B± Flank-Sign & Product-Cylinder Domain (`#499, #502, #504 #1, #505`)**:
   - `swFinalInstCross_canonicalBu`: exact `xor isB isPos` flank reflection bit (`A+: true, A-: false, B+: false, B-: true`).
   - `swFinalInstCross_cyl` (open product cylinder `{‖u - z_p‖ < r_u ∧ ‖v‖ < R_max}`, decoupling `r_u`
     from `(S1.ρ l).1`!) and `swFinalInstCross_collarShell` (compact collar shell `{‖u - z_p‖ ≤ r_u ∧ R_0 * ρ_l ≤ ‖v‖ ≤ R_hi * ρ_l}`).
   - `swFinalInstCross_cylCeiling_of_baseF`: 1-line converter from `SwP1Wire_03C`'s `Φ_B` product-cylinder
     pole ceiling (`#502`) to the `W.extMap` cylinder ceiling.
2. **Product-Cylinder Pole-Collar Taper+Lift (`swFinalInstCross_poleCollar_taperAndLift_cyl`)**:
   - Upgrades `SwFinal_SeamBC.swFinalSeamBC_poleCollar_taperAndLift` to the open product cylinder
     `swFinalInstCross_cyl` and requires `U_safe` ONLY on the compact collar shell `swFinalInstCross_collarShell`!
3. **Concrete Out-Room Shrinker for `#32` & `#37` (`swFinalInstCross_shrink_outRooms_for_base_and_in0`)**:
   - Shrinks `SwFinal_GroupC1`'s `(U_box, W_out)` by the closed unions of all `swFinalBasePunc` and
     foreign `A_in₀` (still covering `K_box i` and the donor pole!), closing `#32` and `#37` (on `A_in₀`)
     automatically for any `InstC` output inside `W_out'`.
4. **Automatic Safe Collar-Room Builder (`swFinalInstCross_exists_safeCollarRooms`)**:
   - Uses `SwFinal_01.swFinal_exists_pairwiseDisjoint_lf_openRooms` on the compact collar shells to
     build pairwise-disjoint locally-finite open rooms `U_safe i` clearing `(U_slot_req i)ᶜ`, all
     `BasePunc`, all `ThinDonor`, and all foreign `A_in₀`/`A_out₀`.
5. **Master 4-Pack & 45-Field Closers (`swFinalInstCross_align_BC_and_close_packs`, `swFinalInstCross_ledger_of_rawABC`)**:
   - Takes concrete `InstA` + raw `InstB` (with `SwP1Wire_03C` cylinder ceiling) + raw `InstC` +
     cross/shell clearances and outputs `(b_q, b_w, A_in, A_out)` simultaneously satisfying
     **`SwFinalInstBPack`**, **`SwFinalInstCPack`**, and **`SwFinalInstCrossPack`** (`#26, #32, #36, #37`),
     plus 1-shot `SwFinalLedger` (`45/45` verbatim fields via `SwFinal_98`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Canonical A±/B± flank reflection bit (`#504` #1 / `#505`): `xor isB isPos`
(`A+: true`, `A-: false`, `B+: false`, `B-: true`). -/
def swFinalInstCross_canonicalBu
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (i : Bool × S2BPuncIdx Sel) : Bool :=
  xor (Sel.partner i.2.1 i.2.2).1.2.1.isRight i.1

/-- Open Whitney product cylinder `{z | ‖fst z - z_p‖ < r_u ∧ ‖snd z‖ < R_max}`, decoupling the
horizontal `u`-radius `r_u` from `(S1.ρ l).1` (`#499` / `#502`). -/
def swFinalInstCross_cyl (z_p : Euc 2) (r_u R_max : ℝ) : Set Euc4 :=
  {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - z_p‖ < r_u ∧ ‖(euc4ToEuc2Prod z).2‖ < R_max}

/-- Compact Whitney pole-collar shell `{‖fst z - z_p‖ ≤ r_u ∧ R_0 * ρ_l ≤ ‖snd z‖ ≤ R_hi * ρ_l}`
mapped by `(Qv.Q.S.whitney l).extMap`. -/
def swFinalInstCross_collarShell
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) (r_u R_0 R_hi : ℝ) : Set M :=
  (Qv.Q.S.whitney l).extMap ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - z_p.1‖ ≤ r_u ∧
      R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1}

lemma swFinalInstCross_isOpen_cyl (z_p : Euc 2) (r_u R_max : ℝ) :
    IsOpen (swFinalInstCross_cyl z_p r_u R_max) :=
  (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

private lemma swInstCross_norm_sub_z0 (u₀ : Euc 2) (z : Euc4) :
    ‖z - euc2ProdToEuc4 (u₀, 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have hsub : z - euc2ProdToEuc4 (u₀, 0) =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
    calc z - euc2ProdToEuc4 (u₀, 0)
        = euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM (u₀, 0) := by
            rw [show euc2ProdToEuc4CLM (euc4ToEuc2Prod z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]; rfl
      _ = euc2ProdToEuc4CLM (euc4ToEuc2Prod z - (u₀, 0)) := (map_sub _ _ _).symm
      _ = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
            simp only [Prod.sub_def, sub_zero]; rfl
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)‖ ^ 2 =
      ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)),
    norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), norm_nonneg (euc4ToEuc2Prod z).2]

lemma swFinalInstCross_isCompact_collarShell
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) (r_u R_0 R_hi : ℝ) :
    IsCompact (swFinalInstCross_collarShell S1 l z_p r_u R_0 R_hi) := by
  let S : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - z_p.1‖ ≤ r_u ∧
      R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1}
  have hS_cl : IsClosed S :=
    (isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hS_sub : S ⊆ Metric.closedBall (euc2ProdToEuc4 (z_p.1, 0)) (r_u + R_hi * (S1.ρ l).1) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [swInstCross_norm_sub_z0 z_p.1 z, hz.1, hz.2.2]
  exact ((isCompact_closedBall _ _).of_isClosed_subset hS_cl hS_sub).image
    (Qv.Q.S.whitney l).contMDiff_extMap.continuous

omit [SecondCountableTopology M] in
private lemma swInstCross_isOpen_image_of_bij {f : Euc4 → M} {U V : Set Euc4}
    (hU : IsOpen U) (hUV : U ⊆ V)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f V)
    (hbij : ∀ x ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  let e := chartAt Euc4 (f x)
  let W₀ : Set Euc4 := U ∩ f ⁻¹' e.source
  have hW₀_open : IsOpen W₀ := (hcd.continuousOn.mono hUV).isOpen_inter_preimage hU e.open_source
  have hcdW : ContDiffOn ℝ ∞ (e ∘ f) W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hcd.mono (inter_subset_left.trans hUV)) fun _ h => h.2)
  have hbx := hbij x (hUV hxU)
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ f) x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt (e ∘ f) (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcdW.contDiffAt (hW₀_open.mem_nhds ⟨hxU, mem_chart_source Euc4 (f x)⟩)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ f)
  have hN_open : IsOpen (e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW₀_open)
  have hfx_N : f x ∈ e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀) := by
    refine ⟨mem_chart_source Euc4 (f x), loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    have hinv : loc.symm (e (f x)) = x := loc.left_inv hsf.mem_toOpenPartialHomeomorph_source
    change loc.symm (e (f x)) ∈ W₀; rw [hinv]; exact ⟨hxU, mem_chart_source Euc4 (f x)⟩
  refine Filter.mem_of_superset (hN_open.mem_nhds hfx_N) fun y hy => ?_
  exact ⟨loc.symm (e y), hy.2.2.1, e.injOn hy.2.2.2 hy.1 (loc.right_inv hy.2.1)⟩

private lemma swInstCross_isClosed_basePunc
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : SwFinalGroupFPosIdx Sel → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) :
    IsClosed (swFinalBasePunc C u δ x) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
        ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed

private lemma swInstCross_isClosed_thinDonor
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (i : Bool × S2BPuncIdx Sel) :
    IsClosed (swFinalThinDonor R i) :=
  (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((R i.1).torus i.2).htor_cd.continuousOn.comp
      ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
      fun _ hz => ((R i.1).torus i.2).htor_dom_full
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swInstCross_locallyFinite_union {α : Type*} {F₁ F₂ : α → Set M}
    (h1 : LocallyFinite F₁) (h2 : LocallyFinite F₂) :
    LocallyFinite (fun a => F₁ a ∪ F₂ a) := by
  intro x
  obtain ⟨U₁, hU₁, hFin₁⟩ := h1 x
  obtain ⟨U₂, hU₂, hFin₂⟩ := h2 x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hFin₁.union hFin₂).subset ?_⟩
  rintro a ⟨y, hy1 | hy2, hyU₁, hyU₂⟩
  · exact Or.inl ⟨y, hy1, hyU₁⟩
  · exact Or.inr ⟨y, hy2, hyU₂⟩

/-- **1-Line `SwP1Wire_03C` `Φ_B` Product-Cylinder Ceiling Converter (`swFinalInstCross_cylCeiling_of_baseF`)**:
Converts `@p1b-1a-wire`'s exact `#502` `Φ_B` product-cylinder pole ceiling directly into the
`W.extMap` cylinder ceiling on `swFinalInstCross_cyl z_p.1 r_u R_max`! -/
theorem swFinalInstCross_cylCeiling_of_baseF
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) {r_u r_u_wire R_0 δ_ceil R_max : ℝ}
    (hru_le : r_u ≤ r_u_wire) (hball_a : ‖(z_p : Euc 2)‖ + r_u ≤ S1.B.a l)
    (hRmax_le : R_max ≤ (R_0 + δ_ceil) * (S1.ρ l).1)
    {A_in₀ : Cdx25B2RegularAnnulus M}
    (hCeil_baseF : ∀ u ∈ Metric.closedBall z_p.1 r_u_wire, ∀ v : Euc 2,
      R_0 < ‖v‖ → ‖v‖ ≤ R_0 + δ_ceil →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∉ A_in₀.F '' cdx25B_annulus) :
    ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
      R_0 * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
        (Qv.Q.S.whitney l).extMap z ∉ A_in₀.F '' cdx25B_annulus := by
  intro z hz hGt
  have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  let u : Euc 2 := (euc4ToEuc2Prod z).1
  let v : Euc 2 := ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2
  have hu_mem : u ∈ Metric.closedBall z_p.1 r_u_wire := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1.le.trans hru_le
  have hu_a : ‖u‖ ≤ S1.B.a l := by
    have htri := norm_add_le z_p.1 (u - z_p.1)
    rw [add_sub_cancel] at htri
    linarith [hz.1]
  have hv_norm : ‖v‖ = ((S1.ρ l).1)⁻¹ * ‖(euc4ToEuc2Prod z).2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
  have hv_gt : R_0 < ‖v‖ := by
    rw [hv_norm]; exact (lt_inv_mul_iff₀ hρ0).mpr (by linarith)
  have hv_le : ‖v‖ ≤ R_0 + δ_ceil := by
    rw [hv_norm]; exact (inv_mul_le_iff₀ hρ0).mpr (by linarith [hz.2])
  have hEq : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) = (Qv.Q.S.whitney l).extMap z := by
    rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l hu_a]
    congr 1
    rw [show (S1.ρ l).1 • v = (euc4ToEuc2Prod z).2 by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  rw [← hEq]
  exact hCeil_baseF u hu_mem v hv_gt hv_le

/-- **1-Line `A_in₀ ⊥ A_out₀` Discharger via Cylinder/Tail Decomposition**:
If `A_out₀` splits into `C_cyl ∩ {R_hi * ρ_l ≤ ‖snd‖}` and a tail `K_tail` avoided by `A_in₀`,
then `hIn₀_ceiling` on `C_cyl` immediately proves `Disjoint (A_in₀ '' annulus) (A_out₀ '' annulus)`. -/
theorem swFinalInstCross_in0_disj_out0_of_cylDecomp
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) {r_u R_max R_0 R_hi : ℝ} (hR_lt : R_0 < R_hi)
    {A_in₀ A_out₀ : Cdx25B2RegularAnnulus M} {K_tail : Set M}
    (hIn₀_ceiling : ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
      R_0 * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
        (Qv.Q.S.whitney l).extMap z ∉ A_in₀.F '' cdx25B_annulus)
    (hOut₀_decomp : ∀ y ∈ A_out₀.F '' cdx25B_annulus,
      (∃ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
        R_hi * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ y = (Qv.Q.S.whitney l).extMap z) ∨ y ∈ K_tail)
    (hIn₀_noTail : Disjoint (A_in₀.F '' cdx25B_annulus) K_tail) :
    Disjoint (A_in₀.F '' cdx25B_annulus) (A_out₀.F '' cdx25B_annulus) := by
  rw [Set.disjoint_left]; intro y hyIn hyOut
  rcases hOut₀_decomp y hyOut with ⟨z, hzC, hzGe, rfl⟩ | hyT
  · exact hIn₀_ceiling z hzC (by nlinarith [(S1.ρ l).2.1]) hyIn
  · exact Set.disjoint_left.mp hIn₀_noTail hyIn hyT

end Helpers

/-! ## Section 1: Product-Cylinder Pole-Collar Taper+Lift (`swFinalInstCross_poleCollar_taperAndLift_cyl`) -/

section ProductCylinderTaperLift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Product-Cylinder Pole-Collar Taper+Lift (`swFinalInstCross_poleCollar_taperAndLift_cyl`)**:
Upgrades `SwFinal_SeamBC.swFinalSeamBC_poleCollar_taperAndLift` to the open product cylinder
`swFinalInstCross_cyl z_p.1 r_u R_max` (`max ρ_0 ρ_1 < r_u`, `R_1 * ρ_l < R_max`) and requires
`U_safe` ONLY on the compact collar shell `swFinalInstCross_collarShell S1 l z_p (max ρ_0 ρ_1) R_0 R_1`! -/
theorem swFinalInstCross_poleCollar_taperAndLift_cyl
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) (flipW_eff b_pole b_u : Bool) {ρ_0 ρ_1 R_0 R_1 r_u R_max : ℝ}
    (hρ0 : 0 < ρ_0) (hρ1 : 0 < ρ_1) (hR0_1 : 1 < R_0) (hR_lt : R_0 < R_1)
    (hball_a : ‖(z_p : Euc 2)‖ + ρ_0 ≤ S1.B.a l)
    (hru : max ρ_0 ρ_1 < r_u) (hRmax : R_1 * (S1.ρ l).1 < R_max)
    (hcyl_bij : ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘
        (Qv.Q.S.whitney l).extMap) z))
    (hcyl_inj : Set.InjOn (Qv.Q.S.whitney l).extMap (swFinalInstCross_cyl z_p.1 r_u R_max))
    {U_safe : Set M} (hUsafe_open : IsOpen U_safe)
    (hUsafe_shell : swFinalInstCross_collarShell S1 l z_p (max ρ_0 ρ_1) R_0 R_1 ⊆ U_safe)
    (A_in₀ : Cdx25B2RegularAnnulus M)
    (hIn₀_out : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          (z_p.1 + ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1), R_0 • tgReflX2D b_u q.1.1.1)))
    (hIn₀_ceiling : ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
      R_0 * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
        (Qv.Q.S.whitney l).extMap z ∉ A_in₀.F '' cdx25B_annulus) :
    let W := Qv.Q.S.whitney l
    let C_cyl : Set Euc4 := swFinalInstCross_cyl z_p.1 r_u R_max
    ∃ A_in : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_in.F (handleToEuc4 q.1) = A_in₀.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_in.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          W.extMap (euc2ProdToEuc4
            (z_p.1 + ρ_1 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1),
              (R_1 * (S1.ρ l).1) • tgReflX2D b_u q.1.1.1))) ∧
      A_in.F '' cdx25B_annulus ⊆ A_in₀.F '' cdx25B_annulus ∪ U_safe ∧
      A_in.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        A_in₀.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ U_safe ∧
      (∀ y ∈ A_in.F '' cdx25B_openAnnulus,
        y ∈ A_in₀.F '' cdx25B_annulus ∨
        ∃ z ∈ C_cyl, ‖(euc4ToEuc2Prod z).2‖ < R_1 * (S1.ρ l).1 ∧ y = W.extMap z) := by
  intro W C_cyl
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  let L_pol : Euc 2 →L[ℝ] Euc 2 := (tgReflY2D flipW_eff).comp (tgReflX2D b_pole)
  have hLpol_bij : Function.Bijective L_pol :=
    Function.bijective_iff_has_inverse.mpr ⟨(tgReflX2D b_pole).comp (tgReflY2D flipW_eff),
      fun v => by change tgReflX2D b_pole (tgReflY2D flipW_eff (tgReflY2D flipW_eff (tgReflX2D b_pole v))) = v
                  rw [tgReflY2D_invol, tgReflX2D_invol],
      fun v => by change tgReflY2D flipW_eff (tgReflX2D b_pole (tgReflX2D b_pole (tgReflY2D flipW_eff v))) = v
                  rw [tgReflX2D_invol, tgReflY2D_invol]⟩
  have hLpol_norm : ‖L_pol‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp only [L_pol, ContinuousLinearMap.comp_apply, tgReflY2D_norm, tgReflX2D_norm, one_mul, le_refl]
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_bd⟩ :=
    swFinalSeamBC_taperLift_euc4 z_p.1 L_pol hLpol_bij b_u hρ0 hρ1
      (by nlinarith : (0 : ℝ) < R_0 * (S1.ρ l).1) (by nlinarith : R_0 * (S1.ρ l).1 < R_1 * (S1.ρ l).1)
  have hAe_cyl : ∀ z ∈ cdx25B_annulus, A_euc.F z ∈ C_cyl := fun z hz => by
    obtain ⟨h1, _, h3, _, _⟩ := hAe_bd z hz
    have hmax0 : 0 ≤ max ρ_0 ρ_1 := hρ0.le.trans (le_max_left _ _)
    have h1' : ‖(euc4ToEuc2Prod (A_euc.F z)).1 - z_p.1‖ ≤ max ρ_0 ρ_1 :=
      h1.trans (mul_le_of_le_one_right hmax0 hLpol_norm)
    exact ⟨lt_of_le_of_lt h1' hru, lt_of_le_of_lt h3 hRmax⟩
  let A_lift : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc (swFinalInstCross_isOpen_cyl z_p.1 r_u R_max)
      W.contMDiff_extMap.contMDiffOn hcyl_bij hcyl_inj (image_subset_iff.mpr hAe_cyl)
  have hLift_sub_shell : A_lift.F '' cdx25B_annulus ⊆
      swFinalInstCross_collarShell S1 l z_p (max ρ_0 ρ_1) R_0 R_1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3, _, _⟩ := hAe_bd z hz
    have hmax0 : 0 ≤ max ρ_0 ρ_1 := hρ0.le.trans (le_max_left _ _)
    exact ⟨A_euc.F z, ⟨h1.trans (mul_le_of_le_one_right hmax0 hLpol_norm), h2, h3⟩, rfl⟩
  have hu_le : ∀ q : attachingRegion,
      ‖z_p.1 + ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1)‖ ≤ S1.B.a l := fun q => by
    have htri := norm_add_le z_p.1 (ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1))
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflY2D_norm, tgReflX2D_norm] at htri
    have hq1 : ρ_0 * ‖q.1.2.1‖ ≤ ρ_0 := mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
    linarith
  have hSeam : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_lift.F (handleToEuc4 q.1) := fun q => by
    rw [hIn₀_out q, sub24_08E_baseF_eq_whitneyExt_linear S1 l (hu_le q)]
    change W.extMap _ = W.extMap (A_euc.F (handleToEuc4 q.1))
    rw [hAe_in q, smul_smul, mul_comm (S1.ρ l).1 R_0]; rfl
  have hDisj : Disjoint (A_in₀.F '' cdx25B_openAnnulus) (A_lift.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁_ann : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    rcases eq_or_lt_of_le (hAe_bd z₂ hz₂).2.1 with hEqR | hGtR
    · have hz₂_1 : ‖(euc4ToEuc2Prod z₂).1‖ = 1 := (hAe_bd z₂ hz₂).2.2.2.1 hEqR.symm
      obtain ⟨q, hqz₂⟩ := cdx25B2_at_radius 1 zero_lt_one hz₂_1 hz₂.2.2
      have hq_handle : z₂ = handleToEuc4 q.1 := by simpa [handleToEuc4, one_smul] using hqz₂
      have hEq_rim : A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_in₀.F z₁ := by
        rw [hSeam q, ← hq_handle]; exact hEq
      have hq32_ann : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
        cdx25B2_param_mem (by norm_num) le_rfl q
      have hz₁_eq := A_in₀.hinj hq32_ann hz₁_ann hEq_rim
      have hnorm := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hz₁_eq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2, mul_one] at hnorm
      linarith [hz₁.2.1]
    · exact hIn₀_ceiling (A_euc.F z₂) (hAe_cyl z₂ hz₂) hGtR ⟨z₁, hz₁_ann, hEq.symm⟩
  let U_mid : Set Euc4 := C_cyl ∩
    {z : Euc4 | (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < R_1 * (S1.ρ l).1}
  have hUmid_open : IsOpen U_mid :=
    (swFinalInstCross_isOpen_cyl z_p.1 r_u R_max).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let V_mid : Set M := U_safe ∩ W.extMap '' U_mid
  have hVmid_open : IsOpen V_mid :=
    hUsafe_open.inter (swInstCross_isOpen_image_of_bij hUmid_open inter_subset_left
      W.contMDiff_extMap.contMDiffOn hcyl_bij)
  have hRoom : ∀ q : attachingRegion, A_lift.F (handleToEuc4 q.1) ∈ V_mid := fun q => by
    have hqm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    refine ⟨hUsafe_shell (hLift_sub_shell ⟨_, hqm, rfl⟩), A_euc.F (handleToEuc4 q.1),
      ⟨hAe_cyl _ hqm, ?_, ?_⟩, rfl⟩
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by positivity),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by positivity),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
  obtain ⟨A_in, hIn_eq, hOut_eq, hSub, hOpen, hStrict⟩ :=
    sub24_08D_join_two_regular_annuli A_in₀ A_lift hVmid_open hSeam hDisj hRoom
  refine ⟨A_in, hIn_eq, fun q => ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [hOut_eq q]; change W.extMap (A_euc.F _) = _; rw [hAe_out q]; rfl
  · exact hSub.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr hV.1
      · exact Or.inr (hUsafe_shell (hLift_sub_shell hL))
  · exact hStrict.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr hV.1
      · exact Or.inr (hUsafe_shell (hLift_sub_shell hL))
  · rcases hOpen hy with (h1 | ⟨_, z, hz, rfl⟩) | ⟨w, hw, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨z, hz.1, hz.2.2, rfl⟩
    · exact Or.inr ⟨A_euc.F w, hAe_cyl w ⟨hw.1, hw.2.1.le, hw.2.2⟩,
        (hAe_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩).2.2.2.2 hw, rfl⟩

end ProductCylinderTaperLift

/-! ## Section 2: Concrete Out-Room Shrinker (`#32, #37`) & Automatic Safe Collar-Room Builder -/

section ConcreteRooms

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}

/-- 1-line helper: `swFinalBasePunc ⊆ U_base_req` automatically clears every donor puncture box `K_box i`! -/
theorem swFinalInstCross_puncBox_disj_base_of_U_base_req
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel) :
    Disjoint (sub24_08F2_donorPuncBox ((R i.1).torus i.2)) (swFinalBasePunc C u δ x) := by
  rw [Set.disjoint_left]; intro y hyK hyB
  exact (hBase_sub x hyB).2 (Set.mem_iUnion.mpr ⟨i, sub24_08F2_donorPuncBox_subset_full _ hyK⟩)

/-- **Concrete Out-Room Shrinker for `#32` & `#37` (`swFinalInstCross_shrink_outRooms_for_base_and_in0`)**:
Intersects `SwFinal_GroupC1`'s open rooms `(U_box, W_out)` with the open complements of ALL
`swFinalBasePunc` and ALL foreign `A_in₀` (still containing `K_box i` and the donor pole!).
Any `A_out₀ i ⊆ W_out' i` automatically satisfies `#32 hOut_disj_allBase` AND `#37` against `A_in₀`! -/
theorem swFinalInstCross_shrink_outRooms_for_base_and_in0
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    {A_in₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hIn₀_lf : LocallyFinite (fun i => (A_in₀ i).F '' cdx25B_annulus))
    {U_box W_out : Bool × S2BPuncIdx Sel → Set M}
    (hUb_open : ∀ i, IsOpen (U_box i))
    (hK_Ub : ∀ i, sub24_08F2_donorPuncBox ((R i.1).torus i.2) ⊆ U_box i)
    (hWo_open : ∀ i, IsOpen (W_out i))
    (hK_base : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint (sub24_08F2_donorPuncBox ((R i.1).torus i.2)) (swFinalBasePunc C u δ x))
    (hK_in0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (sub24_08F2_donorPuncBox ((R i.1).torus i.2)) ((A_in₀ j).F '' cdx25B_annulus)) :
    ∃ U_box' W_out' : Bool × S2BPuncIdx Sel → Set M,
      (∀ i, IsOpen (U_box' i)) ∧
      (∀ i, U_box' i ⊆ U_box i) ∧
      (∀ i, sub24_08F2_donorPuncBox ((R i.1).torus i.2) ⊆ U_box' i) ∧
      (∀ i, IsOpen (W_out' i)) ∧
      (∀ i, W_out' i ⊆ W_out i) ∧
      (∀ i x, Disjoint (U_box' i) (swFinalBasePunc C u δ x)) ∧
      (∀ i x, Disjoint (W_out' i) (swFinalBasePunc C u δ x)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint ((A_in₀ i).F '' cdx25B_annulus) (U_box' j)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint ((A_in₀ i).F '' cdx25B_annulus) (W_out' j)) := by
  let AllBase : Set M := ⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x
  have hAllBase_cl : IsClosed AllBase := hBase_lf.isClosed_iUnion (swInstCross_isClosed_basePunc C u δ)
  let ForIn (i : Bool × S2BPuncIdx Sel) : Set M :=
    ⋃ j : {j : Bool × S2BPuncIdx Sel // j ≠ i}, (A_in₀ j.1).F '' cdx25B_annulus
  have hForIn_cl (i : Bool × S2BPuncIdx Sel) : IsClosed (ForIn i) :=
    (hIn₀_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (cdx25B_regular_annulus_compact (A_in₀ j.1)).isClosed
  let U_box' (i : Bool × S2BPuncIdx Sel) : Set M := U_box i ∩ AllBaseᶜ ∩ (ForIn i)ᶜ
  let W_out' (i : Bool × S2BPuncIdx Sel) : Set M := W_out i ∩ AllBaseᶜ ∩ (ForIn i)ᶜ
  refine ⟨U_box', W_out',
    fun i => ((hUb_open i).inter hAllBase_cl.isOpen_compl).inter (hForIn_cl i).isOpen_compl,
    fun _ => inter_subset_left.trans inter_subset_left,
    fun i y hy => ⟨⟨hK_Ub i hy, fun hB => by
        rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩
        exact Set.disjoint_left.mp (hK_base i x) hy hx⟩,
      fun hI => by
        rcases Set.mem_iUnion.mp hI with ⟨⟨j, hji⟩, hj⟩
        exact Set.disjoint_left.mp (hK_in0 i j hji) hy hj⟩,
    fun i => ((hWo_open i).inter hAllBase_cl.isOpen_compl).inter (hForIn_cl i).isOpen_compl,
    fun _ => inter_subset_left.trans inter_subset_left,
    fun i x => Set.disjoint_left.mpr fun _ hm hx => hm.1.2 (Set.mem_iUnion.mpr ⟨x, hx⟩),
    fun i x => Set.disjoint_left.mpr fun _ hm hx => hm.1.2 (Set.mem_iUnion.mpr ⟨x, hx⟩),
    fun i j hji => Set.disjoint_right.mpr fun _ hm hi => hm.2 (Set.mem_iUnion.mpr ⟨⟨i, hji.symm⟩, hi⟩),
    fun i j hji => Set.disjoint_right.mpr fun _ hm hi => hm.2 (Set.mem_iUnion.mpr ⟨⟨i, hji.symm⟩, hi⟩)⟩

/-- **Automatic Safe Collar-Room Builder (`swFinalInstCross_exists_safeCollarRooms`)**:
Applies `SwFinal_01.swFinal_exists_pairwiseDisjoint_lf_openRooms` to the compact pole-collar shells
`K_cyl i := swFinalInstCross_collarShell ...` to construct pairwise-disjoint locally-finite open
rooms `U_safe i ⊇ K_cyl i` clearing `(U_slot_req i)ᶜ`, all `BasePunc`, all `ThinDonor`, and all
foreign `A_in₀`/`A_out₀`! -/
theorem swFinalInstCross_exists_safeCollarRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    {A_in₀ A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hIn₀_lf : LocallyFinite (fun i => (A_in₀ i).F '' cdx25B_annulus))
    (hOut₀_lf : LocallyFinite (fun i => (A_out₀ i).F '' cdx25B_annulus))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (r_shell R_0 R_hi : Bool × S2BPuncIdx Sel → ℝ)
    (hCyl_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i)))
    (hCyl_slot : ∀ i,
      swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i) ⊆
        swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hCyl_base : ∀ i x,
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i))
        (swFinalBasePunc C u δ x))
    (hCyl_thinD : ∀ i j,
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i))
        (swFinalThinDonor R j))
    (hCyl_in0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i))
        ((A_in₀ j).F '' cdx25B_annulus))
    (hCyl_out0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i))
        ((A_out₀ j).F '' cdx25B_annulus)) :
    ∃ U_safe : Bool × S2BPuncIdx Sel → Set M,
      (∀ i, IsOpen (U_safe i)) ∧
      (∀ i, swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i) ⊆ U_safe i) ∧
      Pairwise (Disjoint on U_safe) ∧
      LocallyFinite U_safe ∧
      (∀ i, U_safe i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
      (∀ i x, Disjoint (U_safe i) (swFinalBasePunc C u δ x)) ∧
      (∀ i j, Disjoint (U_safe i) (swFinalThinDonor R j)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (U_safe i) ((A_in₀ j).F '' cdx25B_annulus)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (U_safe i) ((A_out₀ j).F '' cdx25B_annulus)) := by
  let K_cyl (i : Bool × S2BPuncIdx Sel) : Set M :=
    swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i) (r_shell i) (R_0 i) (R_hi i)
  have hK_cl (i : Bool × S2BPuncIdx Sel) : IsClosed (K_cyl i) :=
    (swFinalInstCross_isCompact_collarShell S1 _ _ _ _ _).isClosed
  have hK_lf : LocallyFinite K_cyl :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hCyl_slot i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1
  let AllBase : Set M := ⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x
  have hAllBase_cl : IsClosed AllBase := hBase_lf.isClosed_iUnion (swInstCross_isClosed_basePunc C u δ)
  let AllThinD : Set M := ⋃ j : Bool × S2BPuncIdx Sel, swFinalThinDonor R j
  have hAllThinD_cl : IsClosed AllThinD :=
    (h04A.hR_lf.subset (swFinalRoom01_thinDonor_sub_full R)).isClosed_iUnion (swInstCross_isClosed_thinDonor R)
  let ForIn (i : Bool × S2BPuncIdx Sel) : Set M :=
    ⋃ j : {j : Bool × S2BPuncIdx Sel // j ≠ i}, (A_in₀ j.1).F '' cdx25B_annulus
  have hForIn_cl (i : Bool × S2BPuncIdx Sel) : IsClosed (ForIn i) :=
    (hIn₀_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (cdx25B_regular_annulus_compact (A_in₀ j.1)).isClosed
  let ForOut (i : Bool × S2BPuncIdx Sel) : Set M :=
    ⋃ j : {j : Bool × S2BPuncIdx Sel // j ≠ i}, (A_out₀ j.1).F '' cdx25B_annulus
  have hForOut_cl (i : Bool × S2BPuncIdx Sel) : IsClosed (ForOut i) :=
    (hOut₀_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (cdx25B_regular_annulus_compact (A_out₀ j.1)).isClosed
  let U_req (i : Bool × S2BPuncIdx Sel) : Set M :=
    swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∩
      AllBaseᶜ ∩ AllThinDᶜ ∩ (ForIn i)ᶜ ∩ (ForOut i)ᶜ
  have hUreq_open (i : Bool × S2BPuncIdx Sel) : IsOpen (U_req i) :=
    (((((swFinalRoom01_U_slot_req_props hFull h04A i).1).inter hAllBase_cl.isOpen_compl).inter
      hAllThinD_cl.isOpen_compl).inter (hForIn_cl i).isOpen_compl).inter (hForOut_cl i).isOpen_compl
  have hK_sub (i : Bool × S2BPuncIdx Sel) : K_cyl i ⊆ U_req i := fun y hy =>
    ⟨⟨⟨⟨hCyl_slot i hy,
      fun hB => by rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩; exact Set.disjoint_left.mp (hCyl_base i x) hy hx⟩,
      fun hD => by rcases Set.mem_iUnion.mp hD with ⟨j, hj⟩; exact Set.disjoint_left.mp (hCyl_thinD i j) hy hj⟩,
      fun hI => by rcases Set.mem_iUnion.mp hI with ⟨⟨j, hji⟩, hj⟩; exact Set.disjoint_left.mp (hCyl_in0 i j hji) hy hj⟩,
      fun hO => by rcases Set.mem_iUnion.mp hO with ⟨⟨j, hji⟩, hj⟩; exact Set.disjoint_left.mp (hCyl_out0 i j hji) hy hj⟩
  obtain ⟨U_safe, hUs_open, hK_Us, hUs_sub, hUs_pw, hUs_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_cyl U_req hK_cl hCyl_pw hK_lf hUreq_open hK_sub
  refine ⟨U_safe, hUs_open, hK_Us, hUs_pw, hUs_lf,
    fun i y hy => (hUs_sub i hy).1.1.1.1,
    fun i x => Set.disjoint_left.mpr fun _ hy hx => (hUs_sub i hy).1.1.1.2 (Set.mem_iUnion.mpr ⟨x, hx⟩),
    fun i j => Set.disjoint_left.mpr fun _ hy hj => (hUs_sub i hy).1.1.2 (Set.mem_iUnion.mpr ⟨j, hj⟩),
    fun i j hji => Set.disjoint_left.mpr fun _ hy hj => (hUs_sub i hy).1.2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩),
    fun i j hji => Set.disjoint_left.mpr fun _ hy hj => (hUs_sub i hy).2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)⟩

end ConcreteRooms

/-! ## Section 3: Master `SwFinal_98.SwFinalInstCrossPack` + `SwFinalLedger` Concrete Closers -/

section MasterInstCross

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}

/-- **Master Concrete `SwFinal_98` Cross-Pack Alignment & Closer (`swFinalInstCross_align_BC_and_close_packs`)**:
Given concrete `SwFinalInstAPack` (unchanged), raw `SwFinalInstBPack ... A_in₀`, raw
`SwFinalInstCPack ... b_q₀ b_w₀ A_out₀`, product-cylinder pole ceiling (`SwP1Wire_03C`), `A_out₀`
radial lower bound, and compact collar-shell + cross clearances, simultaneously constructs
`(b_q, b_w, A_in, A_out)` satisfying ALL THREE packs:
- **`SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in`** (`10` fields preserved verbatim!),
- **`SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out`** (`9` fields preserved verbatim!),
- **`SwFinalInstCrossPack sep Sel C u δ A_in A_out`** (**ALL 4/4 cross fields**: `#26, #32, #36, #37`)! -/
theorem swFinalInstCross_align_BC_and_close_packs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {b_q₀ b_w₀ : Bool × S2BPuncIdx Sel → Bool}
    {A_in₀ A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p)
    (hB₀ : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀)
    (hC₀ : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q₀ b_w₀ A_out₀)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 ρ_w R_0 R_hi r_u R_max : Bool × S2BPuncIdx Sel → ℝ)
    (hρ0 : ∀ i, 0 < ρ_0 i) (hρw : ∀ i, 0 < ρ_w i)
    (hR0_1 : ∀ i, 1 < R_0 i) (hR_lt : ∀ i, R_0 i < R_hi i)
    (hball_a : ∀ i, ‖(z_p i : Euc 2)‖ + ρ_0 i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2))
    (hru : ∀ i, max (ρ_0 i) (ρ_w i) < r_u i)
    (hRmax : ∀ i, R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 < R_max i)
    (hcyl_bij : ∀ i, ∀ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z) ∘
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap) z))
    (hcyl_inj : ∀ i, Set.InjOn (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      (swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i)))
    -- Exact B–C pole boundary formulas & radial split
    (hIn₀_out : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          ((z_p i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            R_0 i • tgReflX2D (b_u i) q.1.1.1)))
    (hIn₀_ceiling : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ (A_in₀ i).F '' cdx25B_annulus)
    (hOut₀_in : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_out₀ i).F (handleToEuc4 q.1) =
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
          ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            (R_hi i * (S1.ρ l).1) • q.1.1.1)))
    (hOut₀_noBelow : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
        ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
          (Qv.Q.S.whitney l).extMap z ∉ (A_out₀ i).F '' cdx25B_annulus)
    -- Raw cross clearances (`#32`, `#36` base, `#37` base)
    (hOut₀_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint ((A_out₀ i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hIn₀_disj_out₀ : ∀ i, Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ i).F '' cdx25B_annulus))
    (hIn₀_otherOut₀ : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    -- Compact pole-collar shell clearances
    (hCyl_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)))
    (hCyl_slot : ∀ i,
      swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i) ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hCyl_base : ∀ i x,
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) (swFinalBasePunc C u δ x))
    (hCyl_thinD : ∀ i j,
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) (swFinalThinDonor R j))
    (hCyl_in0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) ((A_in₀ j).F '' cdx25B_annulus))
    (hCyl_out0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) ((A_out₀ j).F '' cdx25B_annulus)) :
    let b_q : Bool × S2BPuncIdx Sel → Bool := fun i => (b_q₀ i == b_u i)
    let b_w : Bool × S2BPuncIdx Sel → Bool := b_w₀
    ∃ A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
      SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
      SwFinalInstCrossPack sep Sel C u δ A_in A_out := by
  classical
  intro b_q b_w
  -- 1. Build pairwise-disjoint locally-finite open collar rooms `U_safe i ⊇ K_cyl i` automatically!
  obtain ⟨U_safe, hUs_open, hUs_shell, hUs_pw, hUs_lf, hUs_slot, hUs_base, hUs_thinD, hUs_in0, hUs_out0⟩ :=
    swFinalInstCross_exists_safeCollarRooms hFull h04A hA.hBase_lf hB₀.hIn_lf hC₀.hOut_lf
      z_p (fun i => max (ρ_0 i) (ρ_w i)) R_0 R_hi
      hCyl_pw hCyl_slot hCyl_base hCyl_thinD hCyl_in0 hCyl_out0
  -- 2. Apply product-cylinder pole-collar taper+lift to each `A_in₀ i`
  have hIn_ex : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∃ A : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = (A_in₀ i).F (handleToEuc4 q.1)) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
              ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
                (R_hi i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1))) ∧
        A.F '' cdx25B_annulus ⊆ (A_in₀ i).F '' cdx25B_annulus ∪ U_safe i ∧
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
          (A_in₀ i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ U_safe i ∧
        (∀ y ∈ A.F '' cdx25B_openAnnulus,
          y ∈ (A_in₀ i).F '' cdx25B_annulus ∨
          ∃ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
            ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 ∧ y = (Qv.Q.S.whitney l).extMap z) :=
    fun i => swFinalInstCross_poleCollar_taperAndLift_cyl S1 (cdxAstra25_partnerBase Sel i.2)
      (z_p i) (flipW_eff i) (b_pole i) (b_u i) (hρ0 i) (hρw i) (hR0_1 i) (hR_lt i)
      (hball_a i) (hru i) (hRmax i) (hcyl_bij i) (hcyl_inj i) (hUs_open i) (hUs_shell i)
      (A_in₀ i) (hIn₀_out i) (hIn₀_ceiling i)
  choose A_in hIn_in hIn_out hIn_sub hIn_strict hIn_open using hIn_ex
  -- 3. Flank-align each `A_out₀ i` via `SwFinal_SeamBC.swFinalSeamBC_precompOut_flankMatch`
  have hOut₀_out_all : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_out₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ i) q.1.1.1, tgReflX2D (b_w₀ i) q.1.2.1)) := by
    intro i q
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
    rcases hEq with rfl
    exact hC₀.hRim_out x j q
  have hOut_ex : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∃ A : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion,
          A.F (handleToEuc4 q.1) =
            (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
              ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
                (R_hi i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1))) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
              (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q i) q.1.1.1,
                tgReflX2D (b_w i) q.1.2.1))) ∧
        A.F '' cdx25B_annulus = (A_out₀ i).F '' cdx25B_annulus ∧
        A.F '' cdx25B_openAnnulus = (A_out₀ i).F '' cdx25B_openAnnulus :=
    fun i => swFinalSeamBC_precompOut_flankMatch (A_out₀ i)
      (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
      (z_p i).1 (flipW_eff i) (b_pole i) (b_u i) (b_q₀ i) (b_w₀ i)
      (ρ_w i) (R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1)
      (hOut₀_in i) (hOut₀_out_all i)
  choose A_out hOut_in hOut_out hOut_img hOut_openImg using hOut_ex
  -- 4. Package `SwFinalInstBPack`, `SwFinalInstCPack`, and `SwFinalInstCrossPack` simultaneously!
  refine ⟨A_in, A_out, ?_, ?_, ?_⟩
  · -- Preserved `SwFinalInstBPack` (all 10 fields: `#17–#25, #40`)
    refine
      { hRim_in := fun x j q => (hIn_in (swFinalGroupF_slot Sel x j) q).trans (hB₀.hRim_in x j q)
        hIn_pw := fun i j hij =>
          (((hB₀.hIn_pw hij).union_left (hUs_in0 i j hij.symm)).union_right
            ((hUs_in0 j i hij).symm.union_left (hUs_pw hij))).mono (hIn_sub i) (hIn_sub j)
        hIn_lf := (swInstCross_locallyFinite_union hB₀.hIn_lf hUs_lf).subset hIn_sub
        hIn_disj_allD := fun i j =>
          ((hB₀.hIn_disj_allD i j).union_left (hUs_thinD i j)).mono_left (hIn_sub i)
        hIn_disj_ownBase := fun x j =>
          ((hB₀.hIn_disj_ownBase x j).union_left (hUs_base (swFinalGroupF_slot Sel x j) x)).mono_left
            (hIn_strict (swFinalGroupF_slot Sel x j))
        hIn_disj_otherBase := fun x y j hxy =>
          ((hB₀.hIn_disj_otherBase x y j hxy).union_left (hUs_base (swFinalGroupF_slot Sel x j) y)).mono_left
            (hIn_sub (swFinalGroupF_slot Sel x j))
        hIn_obs := fun x j => by
          have hUs_obs := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.2.1
          rw [swFinalGroupF_owner_slot] at hUs_obs
          exact ((hB₀.hIn_obs x j).union_left (hUs_obs.mono_left (hUs_slot _))).mono_left (hIn_sub _)
        hIn_zero := fun i y =>
          ((hB₀.hIn_zero i y).union_left
            (((swFinalRoom01_U_slot_req_props hFull h04A i).2.2.2.1.mono_left (hUs_slot i)).mono_right
              (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
                Set.range (G.C z.1).disc.core) y))).mono_left (hIn_sub i)
        hIn_N := fun x j => by
          have hUs_N := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.1
          rw [swFinalGroupF_owner_slot] at hUs_N
          exact (hIn_sub _).trans (union_subset (hB₀.hIn_N x j) ((hUs_slot _).trans hUs_N))
        hTop_core_in := fun i j =>
          ((hB₀.hTop_core_in i j).union_right
            ((swFinal_topOpenCore_disj_of_topAll
              (swFinalRoom01_U_slot_req_props hFull h04A j).2.2.2.2 i).mono_right (hUs_slot j))).mono_right
            (hIn_sub j) }
  · -- Preserved `SwFinalInstCPack` (all 9 fields: `#27–#31, #33–#35, #41`)
    refine
      { hRim_out := fun x j q => hOut_out (swFinalGroupF_slot Sel x j) q
        hOut_pw := fun i j hij => by dsimp only [Function.onFun]; rw [hOut_img i, hOut_img j]; exact hC₀.hOut_pw hij
        hOut_lf := by simpa only [hOut_img] using hC₀.hOut_lf
        hOut_disj_ownD := fun i => by rw [hOut_openImg i]; exact hC₀.hOut_disj_ownD i
        hOut_disj_otherD := fun i j hji => by rw [hOut_img i]; exact hC₀.hOut_disj_otherD i j hji
        hOut_obs := fun x j => by rw [hOut_img]; exact hC₀.hOut_obs x j
        hOut_zero := fun i y => by rw [hOut_img i]; exact hC₀.hOut_zero i y
        hOut_N := fun x j => by rw [hOut_img]; exact hC₀.hOut_N x j
        hTop_core_out := fun i j => by rw [hOut_img j]; exact hC₀.hTop_core_out i j }
  · -- Closed `SwFinalInstCrossPack` (all 4/4 fields: `#26 hSeam, #32 hOut_disj_allBase, #36 hIn_open_ownOut, #37 hIn_otherOut`)
    refine
      { hSeam := fun i q => (hIn_out i q).trans (hOut_in i q).symm
        hOut_disj_allBase := fun i x => by rw [hOut_img i]; exact hOut₀_allBase i x
        hIn_open_ownOut :=
          swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower
            (fun i => swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i)) R_hi
            (fun i z hz hlt => by rw [hOut_img i]; exact hOut₀_noBelow i z hz hlt)
            (fun i y hy => by
              rcases hIn_open i y hy with hIn0 | hCyl
              · exact Or.inr (by rw [hOut_img i]; exact Set.disjoint_left.mp (hIn₀_disj_out₀ i) hIn0)
              · exact Or.inl hCyl)
        hIn_otherOut := fun i j hji => by
          rw [hOut_img j]
          exact ((hIn₀_otherOut₀ i j hji).union_left (hUs_out0 i j hji)).mono_left (hIn_sub i) }

/-- **1-Shot `SwFinal_98` → Verbatim 45-Field `SwFinalLedger` Closer (`swFinalInstCross_ledger_of_rawABC`)**:
Directly combines `InstA` + raw `InstB` + raw `InstC` + cross/shell clearances into ALL **45/45**
verbatim fields of `SwFinal_00.SwFinalLedger` via `SwFinal_98.swFinal98_ledger_of_instPacks`! -/
theorem swFinalInstCross_ledger_of_rawABC
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {b_q₀ b_w₀ : Bool × S2BPuncIdx Sel → Bool}
    {A_in₀ A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p)
    (hB₀ : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀)
    (hC₀ : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q₀ b_w₀ A_out₀)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 ρ_w R_0 R_hi r_u R_max : Bool × S2BPuncIdx Sel → ℝ)
    (hρ0 : ∀ i, 0 < ρ_0 i) (hρw : ∀ i, 0 < ρ_w i)
    (hR0_1 : ∀ i, 1 < R_0 i) (hR_lt : ∀ i, R_0 i < R_hi i)
    (hball_a : ∀ i, ‖(z_p i : Euc 2)‖ + ρ_0 i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2))
    (hru : ∀ i, max (ρ_0 i) (ρ_w i) < r_u i)
    (hRmax : ∀ i, R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 < R_max i)
    (hcyl_bij : ∀ i, ∀ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z) ∘
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap) z))
    (hcyl_inj : ∀ i, Set.InjOn (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      (swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i)))
    (hIn₀_out : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          ((z_p i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            R_0 i • tgReflX2D (b_u i) q.1.1.1)))
    (hIn₀_ceiling : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ (A_in₀ i).F '' cdx25B_annulus)
    (hOut₀_in : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_out₀ i).F (handleToEuc4 q.1) =
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
          ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            (R_hi i * (S1.ρ l).1) • q.1.1.1)))
    (hOut₀_noBelow : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ swFinalInstCross_cyl (z_p i).1 (r_u i) (R_max i),
        ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
          (Qv.Q.S.whitney l).extMap z ∉ (A_out₀ i).F '' cdx25B_annulus)
    (hOut₀_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint ((A_out₀ i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hIn₀_disj_out₀ : ∀ i, Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ i).F '' cdx25B_annulus))
    (hIn₀_otherOut₀ : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hCyl_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)))
    (hCyl_slot : ∀ i,
      swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i) ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hCyl_base : ∀ i x,
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) (swFinalBasePunc C u δ x))
    (hCyl_thinD : ∀ i j,
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) (swFinalThinDonor R j))
    (hCyl_in0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) ((A_in₀ j).F '' cdx25B_annulus))
    (hCyl_out0 : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
        (max (ρ_0 i) (ρ_w i)) (R_0 i) (R_hi i)) ((A_out₀ j).F '' cdx25B_annulus)) :
    ∃ (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
      (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      SwFinalLedger sep Sel R CA_ext CB_ext C (swFinalGroupF_g Sel) R_src u δ ε_p
        (swFinalGroupF_slot Sel) b_q b_w A_in A_out (swFinalRoom01_N_br Sel R) := by
  obtain ⟨A_in, A_out, hB, hC, hX⟩ :=
    swFinalInstCross_align_BC_and_close_packs hFull h04A hA hB₀ hC₀
      z_p flipW_eff b_pole b_u ρ_0 ρ_w R_0 R_hi r_u R_max
      hρ0 hρw hR0_1 hR_lt hball_a hru hRmax hcyl_bij hcyl_inj
      hIn₀_out hIn₀_ceiling hOut₀_in hOut₀_noBelow
      hOut₀_allBase hIn₀_disj_out₀ hIn₀_otherOut₀
      hCyl_pw hCyl_slot hCyl_base hCyl_thinD hCyl_in0 hCyl_out0
  exact ⟨fun i => (b_q₀ i == b_u i), b_w₀, A_in, A_out,
    swFinal98_ledger_of_instPacks hA hB hC hX⟩

end MasterInstCross

#print axioms Poincare4DModern.Core.swFinalInstCross_cylCeiling_of_baseF
#print axioms Poincare4DModern.Core.swFinalInstCross_in0_disj_out0_of_cylDecomp
#print axioms Poincare4DModern.Core.swFinalInstCross_poleCollar_taperAndLift_cyl
#print axioms Poincare4DModern.Core.swFinalInstCross_puncBox_disj_base_of_U_base_req
#print axioms Poincare4DModern.Core.swFinalInstCross_shrink_outRooms_for_base_and_in0
#print axioms Poincare4DModern.Core.swFinalInstCross_exists_safeCollarRooms
#print axioms Poincare4DModern.Core.swFinalInstCross_align_BC_and_close_packs
#print axioms Poincare4DModern.Core.swFinalInstCross_ledger_of_rawABC

end Poincare4DModern.Core
