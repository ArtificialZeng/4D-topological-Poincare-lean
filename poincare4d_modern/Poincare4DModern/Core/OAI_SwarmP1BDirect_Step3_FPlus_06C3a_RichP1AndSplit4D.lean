import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C1_DisjointH4PatchNecks4D

/-!
# Pillar 1B Direct V2 Step 3 — Rich Piece 1 Interface & Dual-Handle Splitting (`FPlus_06C3a`)
(`OAI_SwarmP1BDirect_Step3_FPlus_06C3a_RichP1AndSplit4D`)

Defines the obstruction-free rich Piece 1 interface **`FPlusStep1Piece1RichData`** (carrying
`CdxS1GraftedBase` plus per-handle `P1BStep3UniDualRoomTMinusPkg` inside pairwise-disjoint
precompact open handle rooms `U_room ⊆ H5.U k`), and proves **`fplus_split_richP1_handle`**:

Splits each handle's height-3 exterior `(+)`-dual `TM` into TWO strictly disjoint geometric engines:
1. **Piece 2 Engine (`A1`)**: height-3 `(T_A1, D_A1)` in a precompact open room `U_A1` + embedded
   planar patch `(F_patch, z_patch)` on `r₃⁺.surface` inside `O_F` with `D_A1.core 0 = F_patch.extMap (0, 0)`
   uniquely and 4D-transversely, AND `range D_A1.framing ∩ r₃⁺ ⊆ ball (z_patch 0) r_g` (matching
   EVERY hypothesis of `FPlus_06C2` + `UniDrv_M2_04C1` / `04C2`!).
2. **Piece 3 Engine (`A2`)**: a live height-2 dual slot **`S_A2 : P1BStep3UniDualHandleSlot env`**
   whose compact `closedCarrier` is 100% disjoint from `closure U_A1 ∪ range D_A1.disc.framing ∪
   range F_patch.framing`, ALL `P0.S_raw`, ALL `cap7_pos`, and ALL `h₃⁺ ∪ r₃⁺.axisCircles` —
   ready for obstruction-free `S_A2.split` clearing of `S_raw → S_clean`!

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

section RichP1AndSplit

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Rich Piece 1 Data & Split-Handle Output Bundle -/

/-- **Rich Piece 1 Data (`FPlusStep1Piece1RichData`)**:
Obstruction-free, Piece-2-ready & Piece-3-ready Piece 1 package carrying:
- `base k : CdxS1GraftedBase P0 k` (all tower & retagged `cap7_pos` fields),
- pairwise-disjoint precompact clean open handle rooms `U_room k i₁ i₂ ⊆ H5.U k`,
- per-handle height-3 exterior `(+)`-dual packets `TM k i₁ i₂ : P1BStep3UniDualRoomTMinusPkg`
  avoiding all `P0.S_raw`, all `cap7_pos`, all `baseCarrier \ (h₂⁻ ∪ r₂ ∪ r₃⁺)`, and all
  `h₃⁺ ∪ r₃⁺.axisCircles`. -/
structure FPlusStep1Piece1RichData
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) where
  base : ∀ k, CdxS1GraftedBase P0 k
  U_room : ∀ k (i₁ : (base k).dec.r₁.Outlet),
    {i₂ : ((base k).dec.r₂ i₁).Outlet // (base k).dec.isPlus2 i₂ = true} → Set M
  K_avoid_tot : ∀ k (i₁ : (base k).dec.r₁.Outlet),
    {i₂ : ((base k).dec.r₂ i₁).Outlet // (base k).dec.isPlus2 i₂ = true} → Set M
  TM : ∀ k (i₁ : (base k).dec.r₁.Outlet)
    (i₂ : {i₂ : ((base k).dec.r₂ i₁).Outlet // (base k).dec.isPlus2 i₂ = true}),
    P1BStep3UniDualRoomTMinusPkg (base k).T6 (base k).dec i₁ i₂.1
      (U_room k i₁ i₂) (K_avoid_tot k i₁ i₂) ∅
  hUroom_open : ∀ k i₁ i₂, IsOpen (U_room k i₁ i₂)
  hUroom_obs : ∀ k i₁ i₂, Disjoint (U_room k i₁ i₂) OG.obstacleWExt
  hUroom_cl_cpt : ∀ k i₁ i₂, IsCompact (closure (U_room k i₁ i₂))
  hUroom_cl_sub_H5U : ∀ k i₁ i₂, closure (U_room k i₁ i₂) ⊆ H5.U k
  hUroom_pw_same : ∀ k, Pairwise fun a₁ a₂ : (Σ i₁ : (base k).dec.r₁.Outlet,
      {i₂ : ((base k).dec.r₂ i₁).Outlet // (base k).dec.isPlus2 i₂ = true}) =>
    Disjoint (closure (U_room k a₁.1 a₁.2)) (closure (U_room k a₂.1 a₂.2))
  hKtot_base_sub : ∀ k i₁ i₂,
    (base k).T6.baseCarrier \ (base k).T6.Φ '' ((base k).dec.r₃ i₁ i₂.1).surface.image ⊆
      K_avoid_tot k i₁ i₂ ∪ ((base k).T6.Φ '' ((base k).dec.h₂ i₁
        (p1bStep3_dualStage2Outlet (base k).dec i₂.1)).support ∪
        (base k).T6.Φ '' ((base k).dec.r₂ i₁).surface.image)
  hKtot_h3ax_sub : ∀ k i₁ i₂,
    (⋃ i₃ : ((base k).dec.r₃ i₁ i₂.1).Outlet,
        (base k).T6.Φ '' ((base k).dec.h₃ i₁ i₂.1 i₃).support) ∪
      (base k).T6.Φ '' (((base k).dec.r₃ i₁ i₂.1).surface.parametrization ''
        ((base k).dec.r₃ i₁ i₂.1).surface.sites.axisCircles) ⊆
      K_avoid_tot k i₁ i₂
  hTM_disj_Sraw : ∀ k i₁ i₂ l j₁,
    Disjoint ((TM k i₁ i₂).T_ext.carrier ∪ range (TM k i₁ i₂).D_ext.disc.framing)
      (P0.S_raw l j₁).closedCarrier
  hTM_disj_cap7 : ∀ k i₁ i₂ l t,
    Disjoint ((TM k i₁ i₂).T_ext.carrier ∪ range (TM k i₁ i₂).D_ext.disc.framing)
      (range ((base l).cap7_pos t).disc.disc.core)

/-- Canonical `P1BStep3UniDualHandleEnv` on one `(+)`-handle of `R : FPlusStep1Piece1RichData`. -/
def FPlusStep1Piece1RichData.envOf
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (R : FPlusStep1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (R.base k).dec.r₁.Outlet)
    (i₂ : {i₂ : ((R.base k).dec.r₂ i₁).Outlet // (R.base k).dec.isPlus2 i₂ = true}) :
    P1BStep3UniDualHandleEnv (R.base k).T6 (R.base k).dec i₁ i₂.1 (R.U_room k i₁ i₂) where
  K_avoid_tot := R.K_avoid_tot k i₁ i₂
  K_body_avoid := ∅
  TM := R.TM k i₁ i₂
  hU_open := R.hUroom_open k i₁ i₂
  hU_obs := R.hUroom_obs k i₁ i₂
  hr₃_W := by
    let T6 := (R.base k).T6
    let dec := (R.base k).dec
    have h1 : (dec.r₃ i₁ i₂.1).surface.image ⊆ (dec.h₂ i₁ i₂.1).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂.1) ▸ (dec.r₃ i₁ i₂.1).body.trans (Tower.stage _)
    have h2 : (dec.h₂ i₁ i₂.1).support ⊆ (dec.h₁ i₁).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂.1
    have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
    exact ((h1.trans h2).trans h3).trans (subset_union_left.trans T6.base_sub)
  hBase_sub := R.hKtot_base_sub k i₁ i₂
  hH3Ax_sub := R.hKtot_h3ax_sub k i₁ i₂

/-- Split dual-handle bundle produced from `R.TM k i₁ i₂`:
simultaneously provides Piece 2's `(U_A1, V_ext, O_F, T_A1, D_A1, F_patch, z_patch, r_g)` AND
Piece 3's live height-2 slot `S_A2`, strictly disjoint inside `R.U_room k i₁ i₂`! -/
structure FPlusSplitHandleData
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (R : FPlusStep1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (R.base k).dec.r₁.Outlet)
    (i₂ : {i₂ : ((R.base k).dec.r₂ i₁).Outlet // (R.base k).dec.isPlus2 i₂ = true}) where
  S_A2 : P1BStep3UniDualHandleSlot (R.envOf k i₁ i₂)
  U_A1 : Set M
  V_ext : Set M
  O_F : Set M
  b_A1 : FramedDiskBoundary M OG.obstacleWExt
  T_A1 : SmoothModelGrope4D b_A1 3
  D_A1 : SmoothCap4D b_A1
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  r_g : ℝ
  hUA1_open : IsOpen U_A1
  hUA1_cpt : IsCompact (closure U_A1)
  hUA1_cl_sub : closure U_A1 ⊆ R.U_room k i₁ i₂ \ (R.base k).T6.baseCarrier
  hVext_open : IsOpen V_ext
  hVext_sub : V_ext ⊆ R.U_room k i₁ i₂ ∩ (R.base k).T6.Φ '' (R.base k).T6.W
  hOF_open : IsOpen O_F
  hOF_sub : O_F ⊆ R.U_room k i₁ i₂ ∩ (R.base k).T6.Φ '' (R.base k).T6.W
  hUA1_disj_OF : Disjoint U_A1 O_F
  hTA1_sub_UA1 : T_A1.carrier ⊆ U_A1
  hDA1_sub_Vext : range D_A1.disc.framing ⊆ V_ext
  hTA1_inter_D : T_A1.bodyCarrier ∩ range D_A1.disc.framing = range b_A1.map
  hTA1_open_disj_D : Disjoint T_A1.openCapsCarrier (range D_A1.disc.framing)
  hDA1_inj : Set.InjOn D_A1.disc.framing univ
  hDA1_rng_TM : range D_A1.disc.framing ⊆ range (R.TM k i₁ i₂).D_ext.disc.framing
  hF_inj : Function.Injective F_patch.framing
  hF_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  hF_sub_OF : range F_patch.framing ⊆ O_F
  hz_cont : Continuous z_patch
  hz_inj : Function.Injective z_patch
  hz_open : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  hz_props : ∀ x : ClosedD2,
    z_patch x ∈ ball (0 : ℂ) 1 ∩ ((R.base k).dec.r₃ i₁ i₂.1).surface.sites.remainingPlane (closedDisk 2) ∧
    F_patch.core x = (R.base k).T6.Φ (((R.base k).dec.r₃ i₁ i₂.1).surface.parametrization
      (((R.base k).dec.r₃ i₁ i₂.1).surface.sites.planeInclusion (z_patch x)))
  hHit₀ : D_A1.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    F_patch.extMap (euc2ProdToEuc4 (0, 0))
  hUniq₀ : ∀ x : ClosedD2, D_A1.disc.core x ∈ range F_patch.core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hTr₀ : IsManifoldTransverseAt 4 (discCoreMap4D D_A1.disc)
    (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0
  hrg_pos : 0 < r_g
  hBall_rg_sub : closedBall (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g ⊆
    z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  hDA1_r3_in_rg : range D_A1.disc.framing ∩ (R.base k).T6.Φ '' ((R.base k).dec.r₃ i₁ i₂.1).surface.image ⊆
    (R.base k).T6.Φ '' (((R.base k).dec.r₃ i₁ i₂.1).surface.parametrization ''
      (((R.base k).dec.r₃ i₁ i₂.1).surface.sites.planeInclusion ''
        ball (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g))
  hSA2_disj_A1 : Disjoint S_A2.closedCarrier (closure U_A1 ∪ range D_A1.disc.framing ∪ range F_patch.framing)
  hSA2_disj_Sraw : ∀ l j₁, Disjoint S_A2.closedCarrier (P0.S_raw l j₁).closedCarrier
  hSA2_disj_cap7 : ∀ l t, Disjoint S_A2.closedCarrier (range ((R.base l).cap7_pos t).disc.disc.core)
  hUA1_cl_disj_Sraw : ∀ l j₁, Disjoint (closure U_A1) (P0.S_raw l j₁).closedCarrier
  hUA1_cl_disj_cap7 : ∀ l t, Disjoint (closure U_A1) (range ((R.base l).cap7_pos t).disc.disc.core)
  hDA1_disj_Sraw : ∀ l j₁, Disjoint (range D_A1.disc.framing) (P0.S_raw l j₁).closedCarrier
  hDA1_disj_cap7 : ∀ l t, Disjoint (range D_A1.disc.framing) (range ((R.base l).cap7_pos t).disc.disc.core)
  hDA1_disj_base_nonR3 : Disjoint (range D_A1.disc.framing)
    ((R.base k).T6.baseCarrier \ (R.base k).T6.Φ '' ((R.base k).dec.r₃ i₁ i₂.1).surface.image)
  hDA1_disj_h3ax : Disjoint (range D_A1.disc.framing)
    ((⋃ i₃ : ((R.base k).dec.r₃ i₁ i₂.1).Outlet,
        (R.base k).T6.Φ '' ((R.base k).dec.h₃ i₁ i₂.1 i₃).support) ∪
      (R.base k).T6.Φ '' (((R.base k).dec.r₃ i₁ i₂.1).surface.parametrization ''
        ((R.base k).dec.r₃ i₁ i₂.1).surface.sites.axisCircles))

/-! ## Section 2 — Compact Local Helpers -/

omit [SecondCountableTopology M] in
private lemma fplus06c3a_exists_precompact_open
    {A U : Set M} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set M, IsOpen V ∧ IsCompact (closure V) ∧ A ⊆ V ∧ closure V ⊆ U := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨V, hVo, hAV, hVcl⟩ := exists_open_between_and_isCompact_closure hA hU hAU
  exact ⟨V, hVo, hVcl.2, hAV, hVcl.1⟩

omit [SecondCountableTopology M] in
private lemma fplus06c3a_subCap_framing_apply
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (p : StandardHandle) :
    (C.subCap hα hρ0 hρ32).disc.framing p =
      C.disc.framing (p.1, ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have hp2 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
          have h0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans hp2
          have h1 : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans hp2
          have hsin : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
          have hsq : ‖(WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2)‖ ^ 2 =
              (ρ * p.2.1 0) ^ 2 + (Real.sin α + ρ * p.2.1 1) ^ 2 := by
            rw [euc2_norm_sq_expand]; simp
          have ha : |ρ * p.2.1 0| ≤ 1 / 32 := by
            rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg (p.2.1 0)]
          have hb : |Real.sin α + ρ * p.2.1 1| ≤ 3 / 32 := by
            calc |Real.sin α + ρ * p.2.1 1| ≤ |Real.sin α| + |ρ * p.2.1 1| := abs_add_le _ _
              _ = |Real.sin α| + ρ * |p.2.1 1| := by rw [abs_mul, abs_of_pos hρ0]
              _ ≤ 3 / 32 := by nlinarith [abs_nonneg (p.2.1 1)]
          have hle1 : (ρ * p.2.1 0) ^ 2 + (Real.sin α + ρ * p.2.1 1) ^ 2 ≤ 1 := by
            rw [← sq_abs (ρ * p.2.1 0), ← sq_abs (Real.sin α + ρ * p.2.1 1)]
            nlinarith [abs_nonneg (ρ * p.2.1 0), abs_nonneg (Real.sin α + ρ * p.2.1 1)]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2)])⟩) := by
  rw [← (C.subCap hα hρ0 hρ32).disc.extMap_eq, ← C.disc.extMap_eq]
  rfl

omit [SecondCountableTopology M] in
private lemma fplus06c3a_transv_congr_affine
    {f₁ f₂ g₁ g₂ : Euc2 → M} {x₀ u₀ : Euc2} {r_c : ℝ} (hrc0 : 0 < r_c)
    (htr : IsManifoldTransverseAt 4 f₁ g₁ x₀ u₀)
    (hg1_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g₁ u₀)
    (hf : f₁ =ᶠ[𝓝 x₀] f₂)
    (hg : g₂ =ᶠ[𝓝 0] fun u : Euc2 => g₁ (u₀ + r_c • u)) :
    IsManifoldTransverseAt 4 f₂ g₂ x₀ 0 := by
  intro hval
  have hfval : f₂ x₀ = f₁ x₀ := hf.self_of_nhds.symm
  have hgval : g₂ 0 = g₁ u₀ := by
    have h0 := hg.self_of_nhds; simpa using h0
  have hval₁ : f₁ x₀ = g₁ u₀ := by rw [← hfval, ← hgval]; exact hval
  have hspan := htr hval₁
  dsimp only at hspan ⊢
  set e := chartAt Euc4 (f₂ x₀)
  have hfe : (e ∘ f₁) =ᶠ[𝓝 x₀] (e ∘ f₂) := hf.mono fun y hy => congrArg e hy
  have hfd_f : fderiv ℝ (e ∘ f₂) x₀ = fderiv ℝ (e ∘ f₁) x₀ := hfe.symm.fderiv_eq
  have hge : (e ∘ g₂) =ᶠ[𝓝 0] (fun u : Euc2 => (e ∘ g₁) (u₀ + r_c • u)) :=
    hg.mono fun u hu => congrArg e hu
  have hdiff_g1 : DifferentiableAt ℝ (e ∘ g₁) u₀ := by
    have hcd := (contMDiffAt_iff.mp hg1_cd).2
    have hsame : chartAt Euc4 (g₁ u₀) = e := by simp [e, hfval, hval₁]
    rw [hsame] at hcd
    exact (hcd.differentiableWithinAt (by simp)).differentiableAt (by simp)
  have haff_d : HasFDerivAt (fun u : Euc2 => u₀ + r_c • u) (r_c • ContinuousLinearMap.id ℝ Euc2) 0 := by
    simpa using (hasFDerivAt_const u₀ (0 : Euc2)).add ((hasFDerivAt_id (0 : Euc2)).const_smul r_c)
  have hfd_g : fderiv ℝ (e ∘ g₂) 0 =
      (fderiv ℝ (e ∘ g₁) u₀).comp (r_c • ContinuousLinearMap.id ℝ Euc2) := by
    rw [hge.fderiv_eq]
    exact (hdiff_g1.hasFDerivAt.comp (0 : Euc2) (by simpa using haff_d)).fderiv
  have hrange_g : LinearMap.range (fderiv ℝ (e ∘ g₂) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ g₁) u₀).toLinearMap := by
    rw [hfd_g]; ext w; constructor
    · rintro ⟨v, rfl⟩; exact ⟨r_c • v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨r_c⁻¹ • v, by simp [smul_smul, inv_mul_cancel₀ hrc0.ne']⟩
  have he_eq : chartAt Euc4 (f₁ x₀) = e := by simp [e, hfval]
  rw [he_eq] at hspan
  rw [hfd_f, hrange_g]; exact hspan

private lemma fplus06c3a_rem2_sub_chart (S : FramedSurface) :
    S.sites.remainingPlane (closedDisk 2) ⊆ S.sites.planeChartSource := by
  intro z hz
  change z ∈ (⋃ p : S.sites.sites, S.sites.sitePatch p.1 (closedDisk 2))ᶜ at hz
  change z ∈ (⋃ p : S.sites.sites, S.sites.sitePatch p.1 (closedDisk (1 / 2)))ᶜ
  intro hmem; apply hz
  rcases mem_iUnion.mp hmem with ⟨p, hp⟩
  refine mem_iUnion.mpr ⟨p, ?_⟩
  rcases hp with ⟨w, hw, rfl⟩
  exact ⟨w, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans (by norm_num)), rfl⟩

/-! ## Section 3 — Master Dual-Handle Splitting Theorem (`fplus_split_richP1_handle`) -/

set_option maxHeartbeats 4800000 in
/-- **Master Dual-Handle Splitter (`fplus_split_richP1_handle`)**:
Splits `R.TM k i₁ i₂` inside `R.U_room k i₁ i₂` into:
- Piece 3's live height-2 slot `S_A2 : P1BStep3UniDualHandleSlot (R.envOf k i₁ i₂)`,
- Piece 2's height-3 `(T_A1, D_A1)` in `U_A1` + embedded planar patch `(F_patch, z_patch)` in `O_F`,
all strictly separated inside `R.U_room k i₁ i₂` and avoiding `P0.S_raw` and `cap7_pos`! -/
theorem fplus_split_richP1_handle
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (R : FPlusStep1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (R.base k).dec.r₁.Outlet)
    (i₂ : {i₂ : ((R.base k).dec.r₂ i₁).Outlet // (R.base k).dec.isPlus2 i₂ = true}) :
    Nonempty (FPlusSplitHandleData R k i₁ i₂) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let T6 := (R.base k).T6
  let dec := (R.base k).dec
  let S3 := (dec.r₃ i₁ i₂.1).surface
  let env := R.envOf k i₁ i₂
  let TM := R.TM k i₁ i₂
  have hT6base_cl : IsClosed T6.baseCarrier := (p1bStep3_t6_baseCarrier_isCompact T6).isClosed
  have hDext_inj : Function.Injective TM.D_ext.disc.framing := injOn_univ.mp TM.hDext_injOn
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  -- Step 0: Closed global unions `Z_Sraw_all` and `Z_cap7_all` via local finiteness!
  have hLF_Sraw : LocallyFinite (fun a : (Σ l : OG.κ, (S0.dec l).r₁.Outlet) => (P0.S_raw a.1 a.2).closedCarrier) := by
    have hH : LocallyFinite (fun l : OG.κ => ⋃ j₁ : (S0.dec l).r₁.Outlet, (P0.S_raw l j₁).closedCarrier) :=
      p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5) _ (fun l =>
        p1bStep3_mixedChain_budget (a := 2) (b := 8) (by omega) (by omega) (fun x hx y hy => by
          rcases mem_iUnion.mp hx with ⟨j₁, hj₁⟩
          rcases mem_iUnion.mp hy with ⟨j₂, hj₂⟩
          exact (P0.S_raw_mixed l j₁ x hj₁).trans (P0.S_raw_mixed l j₂ y hj₂).symm))
        (fun l => by
          obtain ⟨p⟩ := (S0.dec l).r₁.surface.sites.nonempty_sites
          let j₁ : (S0.dec l).r₁.Outlet := ⟨⟨p, .first⟩, rfl⟩
          exact ⟨(P0.S_raw l j₁).F_patch.core ⟨0, mem_closedBall_self zero_le_one⟩,
            mem_iUnion.mpr ⟨j₁, Or.inr ((P0.S_raw l j₁).F_patch.range_core_subset (mem_range_self _))⟩,
            Or.inl (p1bStep3_t6_chart_sub_U (C1.T6 l) (by
              have h1 := ((P0.S_raw l j₁).z_props ⟨0, mem_closedBall_self zero_le_one⟩).2
              rw [h1]
              have hr2 : ((S0.dec l).r₂ j₁).surface.image ⊆ (C1.T6 l).tower.support := by
                rw [(S0.dec l).eq₁]
                exact ((S0.dec l).r₂ j₁).body.trans (((S0.dec l).eq₂ j₁ ▸ Tower.stage _).trans
                  (Tower.child_subset _ j₁))
              have hz_s : ((S0.dec l).r₂ j₁).surface.sites.planeInclusion
                  ((P0.S_raw l j₁).z_patch ⟨0, mem_closedBall_self zero_le_one⟩) ∈
                  ((S0.dec l).r₂ j₁).surface.sites.surface := by
                have hz := ((P0.S_raw l j₁).z_props ⟨0, mem_closedBall_self zero_le_one⟩).1
                have hsrc : (P0.S_raw l j₁).z_patch ⟨0, mem_closedBall_self zero_le_one⟩ ∈
                    ((S0.dec l).r₂ j₁).surface.sites.planeChartSource := by
                  intro hmem; apply hz.2
                  rcases mem_iUnion.mp hmem with ⟨q, ⟨w, hw, rfl⟩⟩
                  exact mem_iUnion.mpr ⟨q, ⟨w, mem_closedBall_zero_iff.mpr
                    ((mem_closedBall_zero_iff.mp hw).trans (by norm_num)), rfl⟩⟩
                exact (((S0.dec l).r₂ j₁).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
                  (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
              exact ⟨_, Or.inl (hr2 (mem_image_of_mem _ hz_s)), rfl⟩))⟩)
    intro x; obtain ⟨V, hVx, hfin⟩ := hH x
    refine ⟨V, hVx, ?_⟩
    have hsub : {a : (Σ l : OG.κ, (S0.dec l).r₁.Outlet) | ((P0.S_raw a.1 a.2).closedCarrier ∩ V).Nonempty} ⊆
        ⋃ l ∈ {l : OG.κ | ((⋃ j₁ : (S0.dec l).r₁.Outlet, (P0.S_raw l j₁).closedCarrier) ∩ V).Nonempty},
          (fun j₁ : (S0.dec l).r₁.Outlet => (⟨l, j₁⟩ : Σ l : OG.κ, (S0.dec l).r₁.Outlet)) '' univ := by
      rintro ⟨l, j₁⟩ ⟨y, hyS, hyV⟩
      exact mem_iUnion₂.mpr ⟨l, ⟨y, mem_iUnion.mpr ⟨j₁, hyS⟩, hyV⟩, ⟨j₁, trivial, rfl⟩⟩
    exact (hfin.biUnion fun l _ => (finite_univ.image _)).subset hsub
  let Z_Sraw_all : Set M := ⋃ a : (Σ l : OG.κ, (S0.dec l).r₁.Outlet), (P0.S_raw a.1 a.2).closedCarrier
  have hZSraw_cl : IsClosed Z_Sraw_all :=
    hLF_Sraw.isClosed_iUnion fun a => (P0.S_raw a.1 a.2).isCompact_closedCarrier.isClosed
  have hLF_cap7 : LocallyFinite (fun a : (Σ l : OG.κ, {t : (R.base l).T6.tower.Terminal // (R.base l).dec.isPlusTerminal t = true}) =>
      range ((R.base a.1).cap7_pos a.2).disc.disc.core) := by
    have hH : LocallyFinite (fun l : OG.κ =>
        ⋃ t : {t : (R.base l).T6.tower.Terminal // (R.base l).dec.isPlusTerminal t = true},
          range ((R.base l).cap7_pos t).disc.disc.core) :=
      p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5) _ (fun l =>
        p1bStep3_mixedChain_budget (a := 2) (b := 2) (by omega) (by omega) (fun x hx y hy => by
          rcases mem_iUnion.mp hx with ⟨t₁, ⟨u₁, rfl⟩⟩
          rcases mem_iUnion.mp hy with ⟨t₂, ⟨u₂, rfl⟩⟩
          rw [(R.base l).hcap7_pos_core t₁ u₁, (R.base l).hcap7_pos_core t₂ u₂]
          have h1 := p1bStep3_mixedChain_of_mem_cap7_gp (S0 := S0) l ((R.base l).ePlusTerm t₁).1 (mem_range_self u₁)
          have h2 := p1bStep3_mixedChain_of_mem_cap7_gp (S0 := S0) l ((R.base l).ePlusTerm t₂).1 (mem_range_self u₂)
          exact h1.trans h2.symm))
        (fun l => by
          obtain ⟨p₁⟩ := (S0.dec l).r₁.surface.sites.nonempty_sites
          let i₁' : (S0.dec l).r₁.Outlet := ⟨⟨p₁, .first⟩, rfl⟩
          obtain ⟨p₂⟩ := ((S0.dec l).r₂ i₁').surface.sites.nonempty_sites
          let i₂' : ((S0.dec l).r₂ i₁').Outlet := ⟨⟨p₂, .first⟩, rfl⟩
          obtain ⟨p₃⟩ := ((S0.dec l).r₃ i₁' i₂').surface.sites.nonempty_sites
          let i₃' : ((S0.dec l).r₃ i₁' i₂').Outlet := ⟨⟨p₃, .first⟩, rfl⟩
          obtain ⟨p₄⟩ := ((S0.dec l).r₄ i₁' i₂' i₃').surface.sites.nonempty_sites
          let i₄' : ((S0.dec l).r₄ i₁' i₂' i₃').Outlet := ⟨⟨p₄, .first⟩, rfl⟩
          obtain ⟨p₅⟩ := ((S0.dec l).r₅ i₁' i₂' i₃' i₄').surface.sites.nonempty_sites
          let i₅' : ((S0.dec l).r₅ i₁' i₂' i₃' i₄').Outlet := ⟨⟨p₅, .first⟩, rfl⟩
          obtain ⟨p₆⟩ := ((S0.dec l).r₆ i₁' i₂' i₃' i₄' i₅').surface.sites.nonempty_sites
          let o₆' : ((S0.dec l).r₆ i₁' i₂' i₃' i₄' i₅').Outlet := ⟨⟨p₆, .second⟩, rfl⟩
          let t₀ : {t : (C1.T6 l).tower.Terminal // (S0.dec l).isPlusTerminal t = true} :=
            ⟨(S0.dec l).terminalToSigma.symm ⟨⟨i₁', i₂', i₃', i₄', i₅'⟩, o₆'⟩, by
              simp [SixLevelTowerDecomp.isPlusTerminal, SixLevelTowerDecomp.isPlus2, i₂']⟩
          let t := (R.base l).ePlusTerm.symm t₀
          let u₁ : ClosedD2 := ⟨complexToEuc2CLE_A8 (1 : ℂ),
            mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, norm_one])⟩
          have hu1 : ((R.base l).cap7_pos t).disc.disc.core u₁ ∈ H5.U l := by
            have hb : ((R.base l).cap7_pos t).disc.disc.core u₁ ∈
                (R.base l).T6.Φ '' ((R.base l).T6.tower.terminalBoundary t.1).support := by
              rw [← p1bStep3_outletDisk_core_bdy_eq ((R.base l).cap7_pos t)]
              exact ⟨u₁, by rw [complexToEuc2CLE_A8_norm, norm_one], rfl⟩
            rcases hb with ⟨z, hz, hEq⟩
            exact hEq ▸ (R.base l).T6.image_sub ⟨z, (R.base l).T6.base_sub (Or.inl ((R.base l).T6.tower.outlet_subset t.1 hz)), rfl⟩
          exact ⟨_, mem_iUnion.mpr ⟨t, mem_range_self u₁⟩, Or.inl hu1⟩)
    intro x; obtain ⟨V, hVx, hfin⟩ := hH x
    refine ⟨V, hVx, ?_⟩
    have hsub : {a : (Σ l : OG.κ, {t : (R.base l).T6.tower.Terminal // (R.base l).dec.isPlusTerminal t = true}) |
          (range ((R.base a.1).cap7_pos a.2).disc.disc.core ∩ V).Nonempty} ⊆
        ⋃ l ∈ {l : OG.κ | ((⋃ t, range ((R.base l).cap7_pos t).disc.disc.core) ∩ V).Nonempty},
          (fun t => (⟨l, t⟩ : Σ l : OG.κ, {t : (R.base l).T6.tower.Terminal // (R.base l).dec.isPlusTerminal t = true})) '' univ := by
      rintro ⟨l, t⟩ ⟨y, hyC, hyV⟩
      exact mem_iUnion₂.mpr ⟨l, ⟨y, mem_iUnion.mpr ⟨t, hyC⟩, hyV⟩, ⟨t, trivial, rfl⟩⟩
    exact (hfin.biUnion fun l _ => (finite_univ.image _)).subset hsub
  let Z_cap7_all : Set M := ⋃ a : (Σ l : OG.κ, {t : (R.base l).T6.tower.Terminal // (R.base l).dec.isPlusTerminal t = true}),
    range ((R.base a.1).cap7_pos a.2).disc.disc.core
  have hZcap7_cl : IsClosed Z_cap7_all :=
    hLF_cap7.isClosed_iUnion fun a => (isCompact_range ((R.base a.1).cap7_pos a.2).disc.disc.core.continuous).isClosed
  -- Step 1: Split height-3 `(TM.T_ext, TM.D_ext)` into 2 strictly pairwise-disjoint height-2 slots
  -- strictly avoiding `Z_bad := T6.baseCarrier ∪ Z_Sraw_all ∪ Z_cap7_all`!
  let Z_bad : Set M := T6.baseCarrier ∪ Z_Sraw_all ∪ Z_cap7_all
  have hZbad_cl : IsClosed Z_bad := (hT6base_cl.union hZSraw_cl).union hZcap7_cl
  have hText_UZ : TM.T_ext.carrier ⊆ R.U_room k i₁ i₂ \ Z_bad := fun y hy => by
    have hc := TM.hText_car_clean hy
    refine ⟨hc.1, fun hB => ?_⟩
    rcases hB with (hBase | hSr) | hC7
    · by_cases hr3 : y ∈ T6.Φ '' S3.image
      · exact hc.2 (Or.inr hr3)
      · exact hc.2 (Or.inl (Or.inl (R.hKtot_base_sub k i₁ i₂ ⟨hBase, hr3⟩)))
    · rcases mem_iUnion.mp hSr with ⟨⟨l, j₁⟩, hyS⟩
      exact Set.disjoint_left.mp (R.hTM_disj_Sraw k i₁ i₂ l j₁) (Or.inl hy) hyS
    · rcases mem_iUnion.mp hC7 with ⟨⟨l, t⟩, hyC⟩
      exact Set.disjoint_left.mp (R.hTM_disj_cap7 k i₁ i₂ l t) (Or.inl hy) hyC
  have hDext_open_disj_Text : Disjoint (TM.D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      TM.T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · exact Set.disjoint_left.mp TM.D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (TM.hText_inter_D ▸ ⟨hb, mem_range_self p⟩)
    · exact Set.disjoint_left.mp TM.hText_caps_disj_D hc (mem_range_self p)
  have hText_open_disj_Dext : Disjoint TM.T_ext.openCapsCarrier (range TM.D_ext.disc.framing) :=
    TM.hText_caps_disj_D.mono_left (step1_grope_openCaps_sub_caps TM.T_ext)
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, _, _,
      hT2_UZ, _, hD2_rng, hD2_inj, hD2_fr, _, hD2_open_T2, hT2_open_D2, hT2_pw,
      _, _, _, _, _, _, _, _, _, _⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus (ι := Empty)
      P.orient (R.hUroom_open k i₁ i₂) (R.hUroom_obs k i₁ i₂) hZbad_cl
      TM.T_ext TM.D_ext hDext_inj hText_UZ hDext_open_disj_Text hText_open_disj_Dext
      (TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      (b_out := fun e => Empty.elim e) (fun e => Empty.elim e)
      (fun e => Empty.elim e) (fun e => Empty.elim e) (fun e => Empty.elim e)
      (fun e => Empty.elim e) (fun e => Empty.elim e) 2
  -- Slot #1 is Piece 3's live height-2 slot `S_A2`!
  let S_A2 : P1BStep3UniDualHandleSlot env :=
    { α_slot := α_h 1, ρ_slot := ρ_h, hα_slot := hα_h 1, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := TM.b_ext.subDisc (hα_h 1) hρ_h0 hρ_h32
      T_slot := T_ext2 1, D_slot := D_ext2 1
      hT_UZ := (hT2_UZ 1).trans (sdiff_subset_sdiff Subset.rfl (subset_union_left.trans subset_union_left))
      hD_inj := hD2_inj 1, hD_rng := hD2_rng 1, hD_fr := hD2_fr 1
      hD_open_disj_T := hD2_open_T2 1, hT_open_disj_D := hT2_open_D2 1 }
  have hS0_disj_S1 : Disjoint ((T_ext2 0).carrier ∪ range (D_ext2 0).disc.framing) S_A2.closedCarrier :=
    hT2_pw (by decide : (0 : Fin 2) ≠ 1)
  have hSA2_disj_Sraw : ∀ l j₁, Disjoint S_A2.closedCarrier (P0.S_raw l j₁).closedCarrier := fun l j₁ =>
    Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hyT hyS => (hT2_UZ 1 hyT).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, j₁⟩, hyS⟩))))
      ((R.hTM_disj_Sraw k i₁ i₂ l j₁).mono_left ((hD2_rng 1).trans subset_union_right))
  have hSA2_disj_cap7 : ∀ l t, Disjoint S_A2.closedCarrier (range ((R.base l).cap7_pos t).disc.disc.core) := fun l t =>
    Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hyT hyC => (hT2_UZ 1 hyT).2 (Or.inr (mem_iUnion.mpr ⟨⟨l, t⟩, hyC⟩)))
      ((R.hTM_disj_cap7 k i₁ i₂ l t).mono_left ((hD2_rng 1).trans subset_union_right))
  -- Step 2: Precompact open room `U_A1 ⊇ (T_ext2 0).carrier` inside `R.U_room \ (Z_bad ∪ S_A2.closedCarrier)`!
  have hT0_sub_open : (T_ext2 0).carrier ⊆ R.U_room k i₁ i₂ \ (Z_bad ∪ S_A2.closedCarrier) := fun y hy =>
    ⟨(hT2_UZ 0 hy).1, fun h => h.elim (hT2_UZ 0 hy).2 (Set.disjoint_left.mp hS0_disj_S1 (Or.inl hy))⟩
  obtain ⟨U_A1, hUA1_open, hUA1_cpt, hT0_sub_UA1, hUA1_cl_sub_all⟩ :=
    fplus06c3a_exists_precompact_open (m2_04c1_isCompact_carrier (T_ext2 0))
      ((R.hUroom_open k i₁ i₂).sdiff (hZbad_cl.union S_A2.isCompact_closedCarrier.isClosed)) hT0_sub_open
  -- Step 3: Carve embedded planar patch `(b_F, F_patch, z_patch)` centered at `u_c(sin (α_h 0))`!
  have hs0_le : |Real.sin (α_h 0)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_h 0)).trans (by norm_num)
  let u_c : Euc2 := extMeridHitPt TM.ε_ext TM.Λ_c TM.ρ_ext (Real.sin (α_h 0))
  obtain ⟨huc_lo, huc_hi, huc_eq, huc_uniq, huc_tr⟩ := TM.hDext_hits (Real.sin (α_h 0)) hs0_le
  have hD0_core_eq : ∀ w : ClosedD2, (D_ext2 0).disc.core w =
      TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0_le)⟩) := fun w => by
    change (D_ext2 0).disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hD2_fr 0, fplus06c3a_subCap_framing_apply TM.D_ext (hα_h 0) hρ_h0 hρ_h32]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp))
  let K_patch_avoid : Set M := closure U_A1 ∪ S_A2.closedCarrier ∪ Z_Sraw_all
  have hKpa_cl : IsClosed K_patch_avoid :=
    (isClosed_closure.union S_A2.isCompact_closedCarrier.isClosed).union hZSraw_cl
  let U_patch_amb : Set M := R.U_room k i₁ i₂ ∩ T6.Φ '' T6.W
  have hUpatch_o : IsOpen U_patch_amb := (R.hUroom_open k i₁ i₂).inter T6.openV
  have hUpatch_obs : Disjoint U_patch_amb OG.obstacleWExt :=
    (R.hUroom_obs k i₁ i₂).mono_left inter_subset_left
  have huc_in_Up : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈ U_patch_amb \ K_patch_avoid := by
    have hEq : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) =
        (D_ext2 0).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hD0_core_eq, huc_eq]
    have hD0_mem : (D_ext2 0).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ range (D_ext2 0).disc.framing :=
      (D_ext2 0).disc.range_core_subset (mem_range_self _)
    have hTM_mem : (D_ext2 0).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ range TM.D_ext.disc.framing :=
      hD2_rng 0 hD0_mem
    have huc_r3 : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈ T6.baseCarrier := by
      have hcol := TM.hSB_collar_r3 u_c (by linarith only [huc_lo, TM.hδB'4]) huc_hi.le
      rw [hcol.2.2]
      have hsrc : _ ∈ S3.sites.planeChartSource := fplus06c3a_rem2_sub_chart S3 (hcol.2.1 huc_hi).2
      have hmem_s : S3.sites.planeInclusion _ ∈ S3.sites.surface :=
        (S3.sites.planeInclusion_mem_surface_iff hsrc).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hcol.2.1 huc_hi).1).le)
      have hr3_T : S3.image ⊆ T6.tower.support := by
        have h1 : S3.image ⊆ (dec.h₂ i₁ i₂.1).support :=
          congrArg Tower.support (dec.eq₃ i₁ i₂.1) ▸ (dec.r₃ i₁ i₂.1).body.trans (Tower.stage _)
        have h2 : (dec.h₂ i₁ i₂.1).support ⊆ (dec.h₁ i₁).support :=
          congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂.1
        have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
          congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
        exact (h1.trans h2).trans h3
      exact Or.inl ⟨_, Or.inl (hr3_T (mem_image_of_mem _ hmem_s)), rfl⟩
    refine ⟨⟨(TM.hDext_clean (hEq ▸ hTM_mem)).1.2, (TM.hDext_clean (hEq ▸ hTM_mem)).1.1⟩, fun hbad => ?_⟩
    rcases hbad with (hU1 | hS2) | hSr
    · exact (hUA1_cl_sub_all hU1).2 (Or.inl (Or.inl (Or.inl huc_r3)))
    · exact Set.disjoint_left.mp hS0_disj_S1 (Or.inr (hEq ▸ hD0_mem)) hS2
    · rcases mem_iUnion.mp hSr with ⟨⟨l, j₁⟩, hyS⟩
      exact Set.disjoint_left.mp (R.hTM_disj_Sraw k i₁ i₂ l j₁) (Or.inr (hEq ▸ hTM_mem)) hyS
  have hAnn_open : IsOpen {u : Euc2 | 1 - TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAnn_dom : ∀ u : Euc2, 1 - TM.δ_B' < ‖u‖ → ‖u‖ < 1 → euc2ProdToEuc4 (u, 0) ∈ TM.S_B.baseOpenDom := by
    intro u hlo hhi
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hhi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact TM.S_B.base_subset_dom ⟨p_u, fun l => by
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter TM.S_B.genus_pos l hlt.le
      linarith [TM.hδB'4, TM.hδB8], rfl⟩
  let U_patch_dom : Set Euc2 :=
    {u : Euc2 | 1 - TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} ∩
      (fun u : Euc2 => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) ⁻¹' (U_patch_amb \ K_patch_avoid)
  have hUpdom_o : IsOpen U_patch_dom := by
    have hcont : ContinuousOn (fun u : Euc2 => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0)))
        {u : Euc2 | 1 - TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
      TM.S_B.contMDiffOn_baseMap.continuousOn.comp
        (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun u hu => hAnn_dom u hu.1 hu.2)
    exact hcont.isOpen_inter_preimage hAnn_open (hUpatch_o.sdiff hKpa_cl)
  obtain ⟨r_open, hropen0, hropen_sub⟩ := Metric.isOpen_iff.mp hUpdom_o u_c ⟨⟨huc_lo, huc_hi⟩, huc_in_Up⟩
  let r_c : ℝ := r_open / 3
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_sub : closedBall u_c (2 * r_c) ⊆ U_patch_dom :=
    (closedBall_subset_ball (by dsimp [r_c]; linarith)).trans hropen_sub
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_sub hu).1.1; linarith [TM.hδB'4, TM.hδB8]
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_sub hu).1.2
  obtain ⟨b_F, F_patch, _, _, _, hF_inj, hF_bij, hF_rng_sub, _, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar TM.S_B hrc0 hBall_lo hBall_hi
      U_patch_amb hUpatch_o hUpatch_obs K_patch_avoid hKpa_cl (fun u hu => (hBall_sub hu).2)
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
        inv_mul_cancel₀ hu]
    (1 - TM.ρ_tor * (1 + TM.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith [mem_closedBall_zero_iff.mp x.2]
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ (S3.parametrization (S3.sites.planeInclusion (z_patch x))) := fun x => by
    have hmem := hBall_sub (hu_in_ball x)
    have hu_pos : 0 < ‖u_c + r_c • x.1‖ := by linarith [hBall_lo _ (hu_in_ball x)]
    have hcol := TM.hSB_collar_r3 (u_c + r_c • x.1) (by linarith [hmem.1.1, TM.hδB'4]) hmem.1.2.le
    have hzp : z_patch x = (1 - TM.ρ_tor * (1 + TM.Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne'])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_pos.ne']
    rw [hzp, hF_core x]; exact ⟨hcol.2.1 hmem.1.2, hcol.2.2⟩
  have hz_cont : Continuous z_patch := by
    have hne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add ((continuous_const : Continuous fun _ : ClosedD2 => r_c).smul continuous_subtype_val)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - TM.ρ_tor * (1 + TM.Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hne x)])⟩)).val := funext fun x => by
      dsimp only [z_patch, zOf]; rw [dite_eq_right (hne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous TM.hlam0 TM.hlam1.le).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have hF : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    exact (Prod.mk.inj (hF_inj hF)).1
  have hz_open : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} =
        zOf '' ((fun x : Euc2 => u_c + r_c • x) '' OpenD2) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨u_c + r_c • x.1, ⟨x.1, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, ball_subset_closedBall hx⟩, hx, rfl⟩
    rw [hEq]
    have hAff_o : IsOpen ((fun x : Euc2 => u_c + r_c • x) '' OpenD2) := by
      have hpre : (fun x : Euc2 => u_c + r_c • x) '' OpenD2 =
          (fun u : Euc2 => r_c⁻¹ • (u - u_c)) ⁻¹' OpenD2 := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩; change r_c⁻¹ • ((u_c + r_c • x) - u_c) ∈ OpenD2
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrc0.ne', one_smul]; exact hx
        · intro hu; refine ⟨r_c⁻¹ • (u - u_c), hu, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
      rw [hpre]
      exact isOpen_ball.preimage (continuous_const.smul (continuous_id.sub continuous_const))
    refine TM.huInv_open _ hAff_o fun u hu => ?_
    rcases hu with ⟨x, hx, rfl⟩
    have hmem := hBall_sub (hu_in_ball ⟨x, ball_subset_closedBall hx⟩)
    exact ⟨by linarith [hmem.1.1, TM.hδB'4], hmem.1.2⟩
  -- Guard ball `ball (z_patch 0) r_g` strictly inside `z_patch '' OpenD2`!
  let z0 : ℂ := z_patch ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨r_g0, hrg0_pos, hrg0_sub⟩ := Metric.isOpen_iff.mp hz_open z0
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self zero_lt_one, rfl⟩
  let r_g : ℝ := r_g0 / 2
  have hrg_pos : 0 < r_g := half_pos hrg0_pos
  have hBall_rg_sub : closedBall z0 r_g ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} :=
    (closedBall_subset_ball (by dsimp [r_g]; linarith)).trans hrg0_sub
  -- Step 4: Shrink slot #0 `(T_ext2 0, D_ext2 0)` normally so `D_A1 ∩ r₃ ⊆ ball z0 r_g`, then raise `2 → 3`!
  have hBrg_src : ball z0 r_g ⊆ S3.sites.planeChartSource := fun z hz => by
    rcases hBall_rg_sub (ball_subset_closedBall hz) with ⟨x, _, rfl⟩
    exact fplus06c3a_rem2_sub_chart S3 (hz_props x).1.2
  have hUbrg_o : IsOpen (S3.sites.planeInclusion '' ball z0 r_g) :=
    (S3.sites.diffeoOn_planeInclusion.mono hBrg_src).image isOpen_ball
  let K_r3_rem : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' ball z0 r_g))
  have hKr3rem_cl : IsClosed K_r3_rem :=
    ((S3.sites.isCompact_surface.diff hUbrg_o).image_of_continuousOn
      (S3.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans env.hr₃_W)) |>.isClosed
  have hD0_core_in : range (D_ext2 0).disc.core ⊆ K_r3_remᶜ := by
    rintro _ ⟨w, rfl⟩ ⟨_, ⟨a, ⟨ha_s, ha_n⟩, rfl⟩, hEq⟩
    have hSB : TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0_le)⟩) ∈
        TM.S_B.toThickened.coreSurface :=
      TM.hDext_r3_to_SB _ (mem_range_self _) (hD0_core_eq w ▸ hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    have hw0 := (huc_uniq w _ hSB rfl).1
    have hpt : (D_ext2 0).disc.core w = T6.Φ (S3.parametrization (S3.sites.planeInclusion z0)) := by
      rw [hw0, hD0_core_eq, huc_eq, ← (hz_props ⟨0, mem_closedBall_self zero_le_one⟩).2, hF_core]
      simp
    have hz0_s : S3.sites.planeInclusion z0 ∈ S3.sites.surface :=
      (S3.sites.planeInclusion_mem_surface_iff (hBrg_src (mem_ball_self hrg_pos))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hz_props ⟨0, mem_closedBall_self zero_le_one⟩).1.1).le)
    have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz0_s
      (T6.injective (env.hr₃_W (mem_image_of_mem _ ha_s)) (env.hr₃_W (mem_image_of_mem _ hz0_s)) (hEq.trans hpt))
    exact ha_n ⟨z0, mem_ball_self hrg_pos, ha_eq.symm⟩
  obtain ⟨ρ', hρ'0, hρ'32, b_A1, T_A1_2, D_A1, _, _, _, _, hTA1_2_car, hDA1_rngV, hDA1_open, hDA1_inj_fn, hDA1_fr⟩ :=
    p1bStep3_p181_slot_shrink_into_open TM.D_ext (hα_h 0) hρ_h0 hρ_h32 (T_ext2 0) (D_ext2 0)
      (hD2_inj 0) (hD2_fr 0) hKr3rem_cl.isOpen_compl hD0_core_in zero_lt_one
  have hDA1_rng_D0 : range D_A1.disc.framing ⊆ range (D_ext2 0).disc.framing :=
    hDA1_rngV.trans inter_subset_left
  have hDA1_rng_TM : range D_A1.disc.framing ⊆ range TM.D_ext.disc.framing :=
    hDA1_rng_D0.trans (hD2_rng 0)
  have hDA1_open_disj_TA1_2 : Disjoint (D_A1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T_A1_2.carrier :=
    (hD2_open_T2 0).mono hDA1_open hTA1_2_car
  -- Raise `T_A1_2` (`2 → 3`) strictly inside `U_A1 \ range D_A1.disc.framing`!
  have hU_raise_o : IsOpen (U_A1 \ range D_A1.disc.framing) :=
    hUA1_open.sdiff (isCompact_range D_A1.disc.framing.continuous).isClosed
  have hU_raise_obs : Disjoint (U_A1 \ range D_A1.disc.framing) OG.obstacleWExt :=
    (R.hUroom_obs k i₁ i₂).mono_left (sdiff_subset.trans (subset_closure.trans (hUA1_cl_sub_all.trans sdiff_subset)))
  have hTA1_2_sdiff : T_A1_2.carrier \ range b_A1.map ⊆ U_A1 \ range D_A1.disc.framing := fun y ⟨hyT, hynb⟩ => by
    refine ⟨hT0_sub_UA1 (hTA1_2_car hyT), fun hyD => ?_⟩
    rcases hyD with ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp hDA1_open_disj_TA1_2 ⟨p, hp, rfl⟩ hyT
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact hynb ⟨pa, (D_A1.disc.agrees_boundary pa).symm⟩
  obtain ⟨T_A1, hTA1_sdiff⟩ :=
    p1bStep3_uniEng_raise_height2_to_height3_local P.orient T_A1_2
      (U_A1 \ range D_A1.disc.framing) hU_raise_o hU_raise_obs hTA1_2_sdiff
  have hbA1_sub_UA1 : range b_A1.map ⊆ U_A1 :=
    (SmoothModelGrope4D.bdry_subset_bodyCarrier T_A1_2).trans
      ((subset_union_left.trans hTA1_2_car).trans hT0_sub_UA1)
  have hTA1_sub_UA1 : T_A1.carrier ⊆ U_A1 := fun y hy => by
    by_cases h : y ∈ range b_A1.map
    · exact hbA1_sub_UA1 h
    · exact (hTA1_sdiff ⟨hy, h⟩).1
  have hTA1_inter_D : T_A1.bodyCarrier ∩ range D_A1.disc.framing = range b_A1.map := by
    ext y; constructor
    · rintro ⟨hyB, hyD⟩
      by_contra hynb
      exact (hTA1_sdiff ⟨Or.inl hyB, hynb⟩).2 hyD
    · intro hyb
      refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier T_A1 hyb, ?_⟩
      rcases hyb with ⟨pa, rfl⟩
      exact ⟨pa.1, D_A1.disc.agrees_boundary pa⟩
  have hTA1_open_disj_D : Disjoint T_A1.openCapsCarrier (range D_A1.disc.framing) := by
    rw [Set.disjoint_left]; intro y hyO hyD
    have hyC : y ∈ T_A1.carrier := Or.inr (step1_grope_openCaps_sub_caps T_A1 hyO)
    have hynb : y ∉ range b_A1.map := fun hb =>
      Set.disjoint_left.mp (m2_04c1_openCaps_disj_body T_A1) hyO (SmoothModelGrope4D.bdry_subset_bodyCarrier T_A1 hb)
    exact (hTA1_sdiff ⟨hyC, hynb⟩).2 hyD
  -- Step 5: Open rooms `O_F` (around `F_patch`) and `V_ext` (around `D_A1`), plus exact hit & transversality!
  let O_F : Set M := U_patch_amb \ K_patch_avoid
  have hOF_open : IsOpen O_F := hUpatch_o.sdiff hKpa_cl
  have hUA1_disj_OF : Disjoint U_A1 O_F :=
    Set.disjoint_left.mpr fun _ hyU hyO => hyO.2 (Or.inl (Or.inl (subset_closure hyU)))
  let V_ext : Set M := U_patch_amb \ S_A2.closedCarrier
  have hVext_open : IsOpen V_ext := hUpatch_o.sdiff S_A2.isCompact_closedCarrier.isClosed
  have hDA1_sub_Vext : range D_A1.disc.framing ⊆ V_ext := fun y hy =>
    ⟨⟨(TM.hDext_clean (hDA1_rng_TM hy)).1.2, (TM.hDext_clean (hDA1_rng_TM hy)).1.1⟩,
     Set.disjoint_left.mp hS0_disj_S1 (Or.inr (hDA1_rng_D0 hy))⟩
  have hρeff0 : 0 < ρ_h * ρ' := mul_pos hρ_h0 hρ'0
  have hρeff32 : ρ_h * ρ' ≤ 1 / 32 := by nlinarith only [hρ_h0, hρ_h32, hρ'0, hρ'32]
  have hDA1_core_eq : ∀ w : ClosedD2, D_A1.disc.core w =
      TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0_le)⟩) := fun w => by
    change D_A1.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hDA1_fr, fplus06c3a_subCap_framing_apply TM.D_ext (hα_h 0) hρeff0 hρeff32]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp))
  have hHit₀ : D_A1.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (0, 0)) := by
    rw [hDA1_core_eq, huc_eq]
    have h1 : F_patch.extMap (euc2ProdToEuc4 (0, 0)) = F_patch.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
      F_patch.extMap_eq (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h1, hF_core]; simp
  have hUniq₀ : ∀ x : ClosedD2, D_A1.disc.core x ∈ range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    rintro x ⟨w, hw⟩
    have hSB : TM.D_ext.disc.framing (x, ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0_le)⟩) ∈
        TM.S_B.toThickened.coreSurface := by
      rw [← hDA1_core_eq x, ← hw, hF_core w]
      let p_w : StandardHandle :=
        (⟨u_c + r_c • w.1, mem_closedBall_zero_iff.mpr (hBall_hi _ (hu_in_ball w)).le⟩,
         ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [TM.S_B.coreSurface_eq]; left
      refine ⟨handleToEuc4 p_w, ⟨p_w, ⟨fun l => ?_, rfl⟩, rfl⟩, rfl⟩
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter TM.S_B.genus_pos l hlt.le
      linarith [hBall_lo _ (hu_in_ball w)]
    exact (huc_uniq x _ hSB rfl).1
  have hTr₀ : IsManifoldTransverseAt 4 (discCoreMap4D D_A1.disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0 := by
    have hSB_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (fun u : Euc2 => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c :=
      (TM.S_B.contMDiffOn_baseMap.contMDiffAt
        (TM.S_B.isOpen_baseOpenDom.mem_nhds (hAnn_dom u_c huc_lo huc_hi))).comp u_c
        ((contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt)
    refine fplus06c3a_transv_congr_affine hrc0 huc_tr hSB_cd ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one : (0 : ℝ) < 1))] with x hx
      let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
      rw [discCoreMap4D_eq_core xC, hDA1_core_eq xC, TM.hDext_formula]
      rfl
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 6 / 5))] with u hu
      exact hF_cm u (mem_ball_zero_iff.mp hu)
  have hDA1_r3_in_rg : range D_A1.disc.framing ∩ T6.Φ '' S3.image ⊆
      T6.Φ '' (S3.parametrization '' (S3.sites.planeInclusion '' ball z0 r_g)) := by
    rintro y ⟨hyD, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
    by_contra hnot
    exact (hDA1_rngV hyD).2 ⟨S3.parametrization a, ⟨a, ⟨ha_s, fun ha_b =>
      hnot ⟨S3.parametrization a, ⟨a, ha_b, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
  refine ⟨{
    S_A2 := S_A2, U_A1 := U_A1, V_ext := V_ext, O_F := O_F
    b_A1 := b_A1, T_A1 := T_A1, D_A1 := D_A1
    b_F := b_F, F_patch := F_patch, z_patch := z_patch, r_g := r_g
    hUA1_open := hUA1_open, hUA1_cpt := hUA1_cpt
    hUA1_cl_sub := hUA1_cl_sub_all.trans (sdiff_subset_sdiff Subset.rfl
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    hVext_open := hVext_open, hVext_sub := sdiff_subset
    hOF_open := hOF_open, hOF_sub := sdiff_subset
    hUA1_disj_OF := hUA1_disj_OF
    hTA1_sub_UA1 := hTA1_sub_UA1, hDA1_sub_Vext := hDA1_sub_Vext
    hTA1_inter_D := hTA1_inter_D, hTA1_open_disj_D := hTA1_open_disj_D
    hDA1_inj := hDA1_inj_fn.injOn, hDA1_rng_TM := hDA1_rng_TM
    hF_inj := hF_inj, hF_bij := hF_bij, hF_sub_OF := hF_rng_sub
    hz_cont := hz_cont, hz_inj := hz_inj, hz_open := hz_open, hz_props := hz_props
    hHit₀ := hHit₀, hUniq₀ := hUniq₀, hTr₀ := hTr₀
    hrg_pos := hrg_pos, hBall_rg_sub := hBall_rg_sub, hDA1_r3_in_rg := hDA1_r3_in_rg
    hSA2_disj_A1 := Disjoint.union_right (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ hS hU => (hUA1_cl_sub_all hU).2 (Or.inr hS))
      (hS0_disj_S1.symm.mono_right (hDA1_rng_D0.trans subset_union_right)))
      (Set.disjoint_left.mpr fun _ hS hF => (hF_rng_sub hF).2 (Or.inl (Or.inr hS)))
    hSA2_disj_Sraw := hSA2_disj_Sraw, hSA2_disj_cap7 := hSA2_disj_cap7
    hUA1_cl_disj_Sraw := fun l j₁ => Set.disjoint_left.mpr fun _ hU hS =>
      (hUA1_cl_sub_all hU).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, j₁⟩, hS⟩))))
    hUA1_cl_disj_cap7 := fun l t => Set.disjoint_left.mpr fun _ hU hC =>
      (hUA1_cl_sub_all hU).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, t⟩, hC⟩)))
    hDA1_disj_Sraw := fun l j₁ => (R.hTM_disj_Sraw k i₁ i₂ l j₁).mono_left (hDA1_rng_TM.trans subset_union_right)
    hDA1_disj_cap7 := fun l t => (R.hTM_disj_cap7 k i₁ i₂ l t).mono_left (hDA1_rng_TM.trans subset_union_right)
    hDA1_disj_base_nonR3 := Set.disjoint_left.mpr fun _ hyD hB =>
      (TM.hDext_clean (hDA1_rng_TM hyD)).2 (Or.inl (R.hKtot_base_sub k i₁ i₂ hB))
    hDA1_disj_h3ax := Set.disjoint_left.mpr fun _ hyD hH =>
      (TM.hDext_clean (hDA1_rng_TM hyD)).2 (Or.inl (Or.inl (R.hKtot_h3ax_sub k i₁ i₂ hH))) }⟩

end RichP1AndSplit

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_split_richP1_handle
