import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07C2a_SubGropeFactory4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D

/-!
# Pillar 1B Direct V2 Step 3A — Route B 07C2:
# Single-Handle Resolution (`(-)`-Side Stage-6 Replacement + Height-3 Exterior `(+)`-Dual)
(`OAI_SwarmP1BDirect_Step3A_RouteB_07C2_ResolveSingleHandle4D`)

Modular single-handle Prop. 18.1 Half-1 resolution on a guarded `B : UniEngStage2BaseLiftPkg`:
- Calls `RouteB_07C1` (`routeB07C1_resolve_outlets`, `routeB07C1_SB_collar_and_r3_partition`,
  `routeB07C1_SB_off_core`) and `RouteB_07C2a` (`routeB07C2_body5_props`,
  `routeB07C2_Zcore_disj_proj`, `routeB07C2_subGropeFactory`),
- Runs `04A2A.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory` (`a = 2, a_out = 1`),
- Raises `T_ext_h2` (`2 → 3`) via `02B.p1bStep3_uniEng_raise_height2_to_height3_local`,
- Shrinks `V_priv` off `T_ext.carrier ∪ range D_ext.disc.framing`, returning
  **`RouteB07C2ResolvedHandlePkg`** ready for `CdxS1_14`/`CdxUltra3A_44` and `RouteB_07A`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RouteB07C2ResolveSingleHandle

attribute [local irreducible] SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.shrinkOuterCollar

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Output Package Structure -/

set_option genInjectivity false in
/-- Bundled single-handle resolution output for Prop. 18.1 Step 1 (`P1_rich`). -/
structure RouteB07C2ResolvedHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room U_minus K_avoid_tor Z_Sraw_core : Set M)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace)
    (K_priv : Set complexTwoSpace) where
  V_priv : RouteB07C1MinusIdx dec i₁ i₂ → Set M
  stage_new : RouteB07C1MinusIdx dec i₁ i₂ → TowerStage .partiallyCapped
  W_new : RouteB07C1MinusIdx dec i₁ i₂ → Set complexTwoSpace
  Φ_new : RouteB07C1MinusIdx dec i₁ i₂ → complexTwoSpace → M
  D_st : ∀ q : RouteB07C1MinusIdx dec i₁ i₂, (stage_new q).Outlet → ambientSelfMap
  -- Height-3 exterior `(+)`-dual data:
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  Λ_c : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  δ_B : ℝ
  ε_ext : ℝ
  δ_B' : ℝ
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  T_ext : SmoothModelGrope4D b_ext 3
  D_ext : SmoothCap4D b_ext
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hρtor0 : 0 < ρ_tor
  hρtor4 : ρ_tor < 1 / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hρext0 : 0 < ρ_ext
  hρext32 : ρ_ext ≤ 1 / 32
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hε0 : 0 < ε_ext
  hδB'0 : 0 < δ_B'
  hδB'4 : δ_B' ≤ δ_B / 4
  hεΛ : ε_ext / Λ_c ≤ δ_B'
  hText_car_clean : T_ext.carrier ⊆ U_room \
    ((K_avoid_tor ∪ Z_Sraw_core ∪
      (T6.Φ '' routeB07C1_h2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
        (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map
  hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing)
  hDext_injOn : InjOn D_ext.disc.framing univ
  hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \
    ((K_avoid_tor ∪ Z_Sraw_core ∪
      (T6.Φ '' routeB07C1_h2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
        (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening)
  hDext_disj_Kpriv : Disjoint (Set.range D_ext.disc.framing) (T6.Φ '' K_priv)
  hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing,
    y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
    let sC : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩
    let u_h : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
    1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, sC) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (w : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      D_ext.disc.framing (w, sC) = y → w = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h
  hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith [hδB8, hu_lo]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  hSB_core_clean : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \
      (K_avoid_tor ∪ Z_Sraw_core ∪
        (T6.Φ '' routeB07C1_h2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
          (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)
  hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
  -- Private `V_priv` & replacement Stage-6 chart-gluing properties:
  hVpriv_open : ∀ q, IsOpen (V_priv q)
  hVpriv_sub_Uminus : ∀ q, V_priv q ⊆ U_minus
  hVpriv_disj_r345 : ∀ q, Disjoint (V_priv q)
    (T6.Φ '' routeB07C1_h2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂))
  hVpriv_disj_r2 : ∀ q, Disjoint (V_priv q) (T6.Φ '' (dec.r₂ i₁).surface.image)
  hVpriv_disj_r3 : ∀ q, Disjoint (V_priv q) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hVpriv_disj_TM : ∀ q, Disjoint (V_priv q) (T_ext.carrier ∪ Set.range D_ext.disc.framing)
  hVpriv_pw : Pairwise fun q₁ q₂ => Disjoint (V_priv q₁) (V_priv q₂)
  hWn_open : ∀ q, IsOpen (W_new q)
  hSn_sub_W : ∀ q, (stage_new q).support ⊆ W_new q
  hSn_int_U : ∀ q, (stage_new q).interiorSupport ⊆ U_priv q.1 q.2.1 q.2.2
  hΦn_cd : ∀ q, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new q) (W_new q)
  hΦn_inj : ∀ q, InjOn (Φ_new q) (W_new q)
  hΦn_bij : ∀ q, ∀ y ∈ W_new q, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new q y) ∘ Φ_new q) y)
  hΦn_Uminus : ∀ q, Φ_new q '' W_new q ⊆ U_minus
  hΦn_int_V : ∀ q, Φ_new q '' (stage_new q).interiorSupport ⊆ V_priv q
  hΦn_germ : ∀ q, Φ_new q =ᶠ[𝓝ˢ ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) q.1 q.2.1).outletCircle q.2.2).support] T6.Φ
  hSn_germ : ∀ q, SameBoundaryGerm (stage_new q).surface.attachingBoundary.chart
    ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) q.1 q.2.1).outletCircle q.2.2).chart
  hDst_dif : ∀ q o, DiffeoOn (D_st q o) (zeroSlice closedUnitDisk)
  hDst_germ : ∀ q o, SameBoundaryGerm (D_st q o) ((stage_new q).outletCircle o).chart
  hDst_in_U : ∀ q o, D_st q o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv q.1 q.2.1 q.2.2
  hDst_avoid : ∀ q o, Disjoint (D_st q o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new q).support
  hDst_pw : ∀ q, Pairwise fun o₁ o₂ =>
    Disjoint (D_st q o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st q o₂ '' zeroSlice (ball (0 : ℂ) 1))

/-! ## Section 2 — `S_B` Core Cleanliness Helper -/

private lemma routeB07C2_SB_core_clean
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (hZSraw_disj_r3 : Disjoint Z_Sraw_core (T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    {δ_B' : ℝ} (hδB'4 : δ_B' ≤ B.δ_B / 4)
    (hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - B.δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith [B.hδB8, hu_lo]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
      B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let Z_core := Z_Sraw_core ∪ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪ ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
    ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
      B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \ (K_avoid_tor ∪ Z_core) := by
  intro i₂d Z_core u hu_lo hu_hi
  let r₂ := dec.r₂ i₁; let r₃ := dec.r₃ i₁ i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hρtor4 : B.ρ_tor < 1 / 4 := lt_of_le_of_lt B.hρtor_le (by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨hbody5_sub, _, hZnew_split, _⟩ := routeB07C2_body5_props B O
  have hu_loB : 1 - B.δ_B / 4 ≤ ‖u‖ := by linarith [hδB'4]
  obtain ⟨hz_pd, _, hcol⟩ := hSB_collar_r3 u hu_loB hu_hi.le
  have hy_SB : B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ B.S_B.toThickened.thickening := by
    rw [B.S_B.thickening_eq]; left
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp_punc : p_u ∈ puncturedDiscBase B.S_B.toThickened.genus B.S_B.genus_pos := fun l => by
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter B.S_B.genus_pos l hlt.le; linarith [B.hδB8]
    exact ⟨handleToEuc4 p_u, ⟨p_u, hp_punc, rfl⟩, rfl⟩
  rw [hcol] at hy_SB ⊢
  set z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
    (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
      ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [B.hδB8]), inv_mul_cancel₀ (by linarith [B.hδB8])])⟩)).val
  have hamp_le2 : 1 + B.Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith [B.hΛc0, B.hΛc2, B.hδB8]
  have h1m_pos : 0 < 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by nlinarith [B.hρtor_pos, hρtor4]
  have hz_norm : ‖z_u‖ = 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by
    dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
  have hz_gt_far : 1 - B.ε_far < ‖z_u‖ := by rw [hz_norm]; nlinarith [B.hρtor_eq, B.hρ_far_lt, B.hρtor_pos]
  have hz_lt1 : ‖z_u‖ < 1 := by
    have hpos : 0 < 1 + B.Λ_c * (1 - ‖u‖) := by nlinarith [B.hΛc0, hu_hi]
    rw [hz_norm]; nlinarith [B.hρtor_pos, hpos]
  have hch := (B.hr3_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
  have hwn : ‖((i₂.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ 2 * B.ρ_tor := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |i₂.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
      cases i₂.1.2
      · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z_u‖)]
      · simp only [TorusFactor.signedDistance, neg_sub]
        rw [abs_of_nonpos (by linarith : ‖z_u‖ - 1 ≤ 0)]; ring
    rw [this, hz_norm]; nlinarith [B.hρtor_pos]
  have hmem_nK := B.hρnK_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
    ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u),
      axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩
  have hpt_W : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ T6.W :=
    hr₃_W ⟨r₃.surface.sites.planeInclusion z_u, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩
  have hpt_room : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) ∈ U_room := by
    rw [hch, HandleSites.outletChart_base]; exact hmem_nK.2.1
  refine ⟨⟨⟨_, hpt_W, rfl⟩, hpt_room⟩, fun hbad => ?_⟩
  have hint : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ (dec.h₂ i₁ i₂).interiorSupport := by
    refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨_, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hb => ?_⟩
    rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
    rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
    have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) =
        r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) := by
      have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
    have heq_p := r₃.surface.embeddingOn_parametrization.injOn
      (r₃.surface.sites.plane_mem_surface (B.hr3_band_sub_chart w.1 (by linarith [B.hεfar_pos]) hw1.le).1)
      (r₃.surface.sites.plane_mem_surface hz_pd) hpl
    have heq_z := r₃.surface.sites.diffeoOn_planeInclusion.injOn
      (r₃.surface.sites.puncturedDisk_subset_chart (B.hr3_band_sub_chart w.1 (by linarith [B.hεfar_pos]) hw1.le).1)
      (r₃.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
    rw [← heq_z, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
  have hnot_b5 : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) ∉ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d := by
    rintro ⟨x, hx, hEq⟩
    have hzx := T6.injective (hh2d_W (hbody5_sub hx)) hpt_W hEq
    exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) hint (hzx ▸ hbody5_sub hx)
  rcases hbad with hK | (((hSraw | hb5) | hr2) | hNew)
  · rw [hch, HandleSites.outletChart_base] at hK; exact hmem_nK.2.2 hK
  · exact Set.disjoint_left.mp hZSraw_disj_r3 hSraw ⟨_, ⟨_, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩, rfl⟩
  · exact hnot_b5 hb5
  · rcases hr2 with ⟨x, hx, hEq⟩
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hint ((T6.injective (hr₂_W hx) hpt_W hEq) ▸ r₂.body hx)
  · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
    rcases hZnew_split q hq with hV | hb5
    · exact (B.hVroom_sub (B.e_out.symm q.1) ((O.hRaw_props q).2.1 hV).1).2 (Or.inl (Or.inl (Or.inr hy_SB)))
    · exact hnot_b5 hb5

/-! ## Section 3 — Main Single-Handle Resolver Theorem -/

set_option maxHeartbeats 2000000 in
/-- **Modular Single-Handle Resolver (`routeB07C2_resolve_single_handle`)**:
Takes a guarded `B : UniEngStage2BaseLiftPkg` (as produced by `CdxUltra3A_38.cdxUltra3A_graftReadyLifts`)
and produces `RouteB07C2ResolvedHandlePkg` (replacement balanced `(-)`-side Stage-6 stages + height-3
exterior `(+)`-dual `(T_ext, D_ext)`). -/
theorem routeB07C2_resolve_single_handle
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (hUroom_o : IsOpen U_room)
    (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hUminus_sub : U_minus ⊆ U_room)
    (hUminus_h2d : T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ U_minus)
    (hKtor_cl : IsClosed K_avoid_tor)
    (hKtor_disj_Uminus : Disjoint K_avoid_tor U_minus)
    (hZSraw_cl : IsClosed Z_Sraw_core)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    (hZSraw_disj_r3 : Disjoint Z_Sraw_core (T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    (hKpriv_cpt : IsCompact K_priv)
    (hKpriv_sub_W : K_priv ⊆ T6.W)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace)
    (hUpriv_o : ∀ i₃ i₄ i₅, IsOpen (U_priv i₃ i₄ i₅))
    (hUpriv_disj_r45 : ∀ i₃ i₄ i₅, Disjoint (U_priv i₃ i₄ i₅)
      ((dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).support ∪
        ⋃ i₄', (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄').support))
    (hUpriv_pw : ∀ i₃, Pairwise fun q₁ q₂ : (Σ i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet,
        (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) =>
      Disjoint (U_priv i₃ q₁.1 q₁.2) (U_priv i₃ q₂.1 q₂.2))
    (D_parent : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → ambientSelfMap)
    (hDpar_dif : ∀ i₃ i₄ i₅, DiffeoOn (D_parent i₃ i₄ i₅) (zeroSlice closedUnitDisk))
    (hDpar_germ : ∀ i₃ i₄ i₅, SameBoundaryGerm (D_parent i₃ i₄ i₅)
      ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).outletCircle i₅).chart)
    (hDpar_in_Upriv : ∀ i₃ i₄ i₅, D_parent i₃ i₄ i₅ '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv i₃ i₄ i₅) :
    Nonempty (RouteB07C2ResolvedHandlePkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core U_priv K_priv) := by
  classical
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₃d := dec.r₃ i₁ i₂d
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hρtor4 : B.ρ_tor < 1 / 4 := lt_of_le_of_lt B.hρtor_le (by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- Step 1: Outlets + collar + `r₃` partition via `RouteB_07C1`:
  obtain ⟨O⟩ := routeB07C1_resolve_outlets B hUroom_obs hUminus_sub hUminus_h2d hKtor_cl hKtor_disj_Uminus
    hZSraw_cl hZSraw_disj_Uminus U_priv hUpriv_o hUpriv_disj_r45 hUpriv_pw D_parent hDpar_dif hDpar_germ hDpar_in_Upriv
  obtain ⟨R3_in, hR3in_cl, hR3in_disj_tor, hr3_partition, hSB_collar_r3, huInv_open⟩ :=
    routeB07C1_SB_collar_and_r3_partition B
  obtain ⟨hbody5_sub, hbody5_cpt, _, hBody5_split⟩ := routeB07C2_body5_props B O
  -- Step 2: Build `E_caps_sh`, `Z_core`, `V_amb`, `A_avoid` and call `04A2A`!
  let Idx3 := Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus
  let E_caps_sh : Set M := ⋃ x : Idx3, (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier
  let E_open_sh : Set M := ⋃ x : Idx3, (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier
  have hEcaps_cpt : IsCompact E_caps_sh := isCompact_iUnion fun x =>
    (SmoothModelGrope4D.isCompact_capsCarrier (O.out x).chNeg_h1).union
      (SmoothModelGrope4D.isCompact_capsCarrier (O.out x).chPos_h1)
  have hEopen_sub_caps : E_open_sh ⊆ E_caps_sh := iUnion_mono fun x =>
    union_subset_union (step1_grope_openCaps_sub_caps (O.out x).chNeg_h1) (step1_grope_openCaps_sub_caps (O.out x).chPos_h1)
  have hEcaps_in_Vroom : ∀ y ∈ E_caps_sh, ∃ x : Idx3, y ∈ B.V_room x := by
    intro y hyE; rcases mem_iUnion.mp hyE with ⟨x, hyN | hyP⟩
    · refine ⟨x, ?_⟩
      let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
      let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
      by_cases hyb : y ∈ Set.range bN.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x)
          routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier _ hyb)))
      · exact ((O.out x).hNeg_car ⟨Or.inr hyN, hyb⟩).1.1
    · refine ⟨x, ?_⟩
      let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
      let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
      by_cases hyb : y ∈ Set.range bP.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x)
          routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier _ hyb)))
      · exact ((O.out x).hPos_car ⟨Or.inr hyP, hyb⟩).1.1
  have hEcaps_sub_Uminus : E_caps_sh ⊆ U_minus := fun _ hy => by
    obtain ⟨x, hx⟩ := hEcaps_in_Vroom _ hy; exact (B.hVroom_sub x hx).1
  have hEcaps_disj_S2 : Disjoint E_caps_sh B.S₂'.toThickened.thickening :=
    Set.disjoint_left.mpr fun _ hy hS => by
      obtain ⟨x, hx⟩ := hEcaps_in_Vroom _ hy; exact (B.hVroom_sub x hx).2 (Or.inl (Or.inl (Or.inl (Or.inr hS))))
  have hEcaps_disj_R3 : Disjoint E_caps_sh (T6.Φ '' r₃.surface.image) :=
    Set.disjoint_left.mpr fun _ hy hr3 => by
      obtain ⟨x, hx⟩ := hEcaps_in_Vroom _ hy; exact (B.hVroom_sub x hx).2 (Or.inr hr3)
  let Z_newStage6 : Set M := ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
  have hZnew_cpt : IsCompact Z_newStage6 := by
    have : Finite r₃d.Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
    have : Finite (RouteB07C1MinusIdx dec i₁ i₂) := inferInstance
    exact isCompact_iUnion fun q => (O.stage_new q).compact_support.image_of_continuousOn
      ((O.hRaw_props q).2.2.2.2.2.1.continuousOn.mono (O.hRaw_props q).2.2.2.1)
  let Z_core : Set M := Z_Sraw_core ∪ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪ T6.Φ '' r₂.surface.image ∪ Z_newStage6
  have hZcore_cl : IsClosed Z_core :=
    ((hZSraw_cl.union (hbody5_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono (hbody5_sub.trans hh2d_W))).isClosed).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W)).isClosed).union hZnew_cpt.isClosed
  let V_amb : Set M := (T6.Φ '' T6.W ∩ U_room) \ (E_caps_sh ∪ R3_in)
  have hVamb_o : IsOpen V_amb := (T6.openV.inter hUroom_o).sdiff (hEcaps_cpt.isClosed.union hR3in_cl)
  have hVamb_tor : B.S₂'.torusMap B.j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ B.S₂'.toThickened.thickening := by rw [B.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨B.j', hy⟩)
    exact ⟨(B.hS2'_tor_room hy).1, fun h => h.elim (fun hE => Set.disjoint_left.mp hEcaps_disj_S2 hE hS)
      (fun hR => Set.disjoint_left.mp hR3in_disj_tor hR hy)⟩
  let A_avoid : Set M := K_avoid_tor ∪ (⋃ o : r₃d.Outlet, T6.Φ '' (dec.h₃ i₁ i₂d o).support) ∪ T6.Φ '' K_priv
  have hAavoid_cl : IsClosed A_avoid := by
    have : Finite r₃d.Outlet := inferInstance
    exact (hKtor_cl.union (isClosed_iUnion_of_finite fun o =>
      ((dec.h₃ i₁ i₂d o).compact_support.image_of_continuousOn
        (T6.smooth.continuousOn.mono ((dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ o).trans hh2d_W))).isClosed)).union
      (hKpriv_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hKpriv_sub_W)).isClosed
  have hAavoid_tor : Disjoint A_avoid (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D) := by
    have htor_sub : B.S₂'.torusMap B.j' '' modelPuncturedTorus4D ⊆ B.S₂'.toThickened.thickening := fun y hy => by
      rw [B.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨B.j', hy⟩)
    exact Disjoint.union_left (Disjoint.union_left (Set.disjoint_right.mpr fun _ hy => (B.hS2'_tor_room hy).2)
      (disjoint_iUnion_left.mpr fun o => (B.hS2_disj_h3all o).symm.mono_right htor_sub))
      (B.hS2_disj_Kpriv.symm.mono_right htor_sub)
  obtain ⟨ε_ext, δ_B', b_ext, T_ext_h2, D_ext, hε0, _, _, hδB'0, hδB'4, hεΛ_half,
      hTh2_body_sub, hTh2_caps_sub, _, hTh2_body_Z, hTh2_caps_Z,
      hTh2_disj_S2, hTh2_disj_SB, hTh2_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory (a := 2) (a_out := 1)
      B.S₂' B.j' B.G_A B.S_B
      B.hδA0 B.hδA8 B.hΛc0 B.hΛc2 B.hδB0 B.hδB8 B.hΛc0 B.hΛc2 B.hGA_col B.hSB_col
      B.hGA_inter_S2 B.hSB_inter_S2 B.hGA_disj_SB
      (ε_max := 1 / 8) (by norm_num) routeB07C1_αExt_pos le_rfl routeB07C1_ρExt_pos routeB07C1_ρExt_le_sin8
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left (sdiff_subset.trans inter_subset_left))
      E_caps_sh E_open_sh (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (hEopen_sub_caps ho)))
      A_avoid hAavoid_cl hAavoid_tor Z_core hZcore_cl (routeB07C2_Zcore_disj_proj B O)
      (fun {c} hc0 hc => routeB07C2_subGropeFactory B hZSraw_disj_Uminus O (c := c) hc0 hc)
  -- Step 3: Raise `T_ext_h2` from height `2 → 3` via `02B` inside `U_raise`!
  have hTh2_car_clean : T_ext_h2.carrier ⊆ U_room \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    rintro y (hb | hc)
    · have hR : y ∈ U_room := by
        rcases hTh2_body_sub hb with hGA | ⟨hV, _⟩
        · exact B.hGA_room (Or.inl hGA)
        · exact hV.1.2
      have hnK : y ∉ K_avoid_tor := by
        rcases hTh2_body_sub hb with hGA | ⟨_, hnot⟩
        · exact Set.disjoint_left.mp B.hGA_car_nK (Or.inl hGA)
        · exact fun h => hnot (Or.inl (Or.inr (Or.inl (Or.inl h))))
      have hnZ : y ∉ Z_core := Set.disjoint_left.mp hTh2_body_Z hb
      have hnS2 : y ∉ B.S₂'.toThickened.thickening := Set.disjoint_left.mp hTh2_disj_S2 hb
      have hnR3 : y ∉ T6.Φ '' r₃.surface.image := fun hr3 => by
        rcases hr3_partition hr3 with (hR3 | hS2) | hSB
        · rcases hTh2_body_sub hb with hGA | ⟨hV, _⟩
          · exact Set.disjoint_left.mp B.hGA_car_disj_r3 (Or.inl hGA) hr3
          · exact hV.2 (Or.inr hR3)
        · exact hnS2 hS2
        · exact Set.disjoint_left.mp hTh2_disj_SB hb (B.S_B.toThickened.coreSurface_subset hSB)
      exact ⟨hR, fun h => h.elim (fun h1 => h1.elim (fun h2 => h2.elim hnK hnZ) hnS2) hnR3⟩
    · have hE := hTh2_caps_sub hc
      exact ⟨hUminus_sub (hEcaps_sub_Uminus hE), fun h => h.elim (fun h1 => h1.elim
        (fun h2 => h2.elim (Set.disjoint_left.mp hKtor_disj_Uminus · (hEcaps_sub_Uminus hE))
          (Set.disjoint_left.mp hTh2_caps_Z hc))
        (Set.disjoint_left.mp hEcaps_disj_S2 hE))
        (Set.disjoint_left.mp hEcaps_disj_R3 hE)⟩
  let U_raise : Set M := U_room \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image ∪ Set.range D_ext.disc.framing)
  have hUraise_o : IsOpen U_raise := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace StandardHandle := inferInstance
    exact hUroom_o.sdiff (((((hKtor_cl.union hZcore_cl).union B.S₂'.toThickened.isCompact_thickening.isClosed).union
      (r₃.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed))
  have hTh2_raise : T_ext_h2.carrier \ Set.range b_ext.map ⊆ U_raise := fun y ⟨hyC, hynb⟩ => by
    have hcl := hTh2_car_clean hyC
    refine ⟨hcl.1, fun h => h.elim hcl.2 fun hD => ?_⟩
    rcases hyC with hb | hc
    · exact hynb (hTh2_inter_D ▸ ⟨hb, hD⟩)
    · exact (hDext_sub hD).1.2 (Or.inl (hTh2_caps_sub hc))
  obtain ⟨T_ext, hText_raise⟩ :=
    p1bStep3_uniEng_raise_height2_to_height3_local P.orient T_ext_h2 U_raise hUraise_o
      (hUroom_obs.mono_left sdiff_subset) hTh2_raise
  have hText_car_clean_core : T_ext.carrier ⊆ U_room \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := fun y hy => by
    by_cases hyb : y ∈ Set.range b_ext.map
    · exact hTh2_car_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext_h2 hyb))
    · have hr := hText_raise ⟨hy, hyb⟩; exact ⟨hr.1, fun h => hr.2 (Or.inl h)⟩
  have hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext)
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D_ext.disc.agrees_boundary p⟩))
    rintro y ⟨hyB, hyD⟩; by_contra hynb
    exact (hText_raise ⟨Or.inl hyB, hynb⟩).2 (Or.inr hyD)
  have hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing) := by
    rw [Set.disjoint_left]; intro y hyC hyD
    exact (hText_raise ⟨Or.inr hyC, Set.disjoint_left.mp (routeB07C1_height3_caps_disj_bdy T_ext) hyC⟩).2 (Or.inr hyD)
  have hDext_clean_core : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening) := fun y hy => by
    have h1 := hDext_sub hy
    exact ⟨h1.1.1, fun h => h.elim (fun h2 => h2.elim (fun hK => h1.2 (Or.inl (Or.inr (Or.inl (Or.inl hK))))) (Set.disjoint_left.mp hDext_Z hy))
      (fun hS => h1.2 (Or.inl (Or.inl hS)))⟩
  have hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image → y ∈ B.S_B.toThickened.coreSurface := by
    intro y hD hr3
    rcases hr3_partition hr3 with (hR3 | hS2) | hSB
    · exact ((hDext_sub hD).1.2 (Or.inr hR3)).elim
    · exact ((hDext_sub hD).2 (Or.inl (Or.inl hS2))).elim
    · exact hSB
  have hSB_core_clean_core := routeB07C2_SB_core_clean B hZSraw_disj_r3 O hδB'4 hSB_collar_r3
  -- Step 4: Shrink `V_priv` off `T_ext.carrier ∪ range D_ext.disc.framing` and pack!
  let V_priv (q : RouteB07C1MinusIdx dec i₁ i₂) : Set M := O.V_priv_raw q \ (T_ext.carrier ∪ Set.range D_ext.disc.framing)
  have hText_Dext_cl : IsClosed (T_ext.carrier ∪ Set.range D_ext.disc.framing) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace StandardHandle := inferInstance
    exact ((SmoothModelGrope4D.isCompact_bodyCarrier T_ext).union
      (SmoothModelGrope4D.isCompact_capsCarrier T_ext)).isClosed.union (isCompact_range D_ext.disc.framing.continuous).isClosed
  have hZcore_eq : K_avoid_tor ∪ Z_Sraw_core ∪
      (T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪ (⋃ q, O.Φ_new q '' (O.stage_new q).support) ∪ T6.Φ '' r₂.surface.image) =
      K_avoid_tor ∪ Z_core := by
    ext y; simp only [Z_core, Z_newStage6, mem_union]; tauto
  exact ⟨{
    V_priv := V_priv
    stage_new := O.stage_new, W_new := O.W_new, Φ_new := O.Φ_new, D_st := O.D_st
    b₂' := B.b₂', S₂' := B.S₂', j' := B.j', S_B := B.S_B
    Λ_c := B.Λ_c, ρ_tor := B.ρ_tor, lam_tor := B.lam_tor, α_ext := routeB07C1_αExt, ρ_ext := routeB07C1_ρExt
    δ_B := B.δ_B, ε_ext := ε_ext, δ_B' := δ_B'
    b_ext := b_ext, T_ext := T_ext, D_ext := D_ext
    hΛc0 := B.hΛc0, hΛc2 := B.hΛc2, hρtor0 := B.hρtor_pos, hρtor4 := hρtor4
    hlam0 := B.hlam0, hlam1 := B.hlam1, hρext0 := routeB07C1_ρExt_pos, hρext32 := routeB07C1_ρExt_le32
    hδB0 := B.hδB0, hδB8 := B.hδB8, hε0 := hε0, hδB'0 := hδB'0, hδB'4 := hδB'4
    hεΛ := by linarith
    hText_car_clean := by rwa [hZcore_eq]
    hText_inter_D := hText_inter_D
    hText_caps_disj_D := hText_caps_disj_D
    hDext_injOn := hDext_injOn
    hDext_clean := by rwa [hZcore_eq]
    hDext_disj_Kpriv := Set.disjoint_left.mpr fun _ hy hK => (hDext_sub hy).2 (Or.inl (Or.inr (Or.inr hK)))
    hDext_r3_to_SB := hDext_r3_to_SB
    hDext_formula := hDext_formula
    hDext_hits := hDext_hits
    hSB_collar_r3 := hSB_collar_r3
    hSB_core_clean := fun u hlo hhi => by have h := hSB_core_clean_core u hlo hhi; rwa [← hZcore_eq] at h
    huInv_open := huInv_open
    hOff_core := routeB07C1_SB_off_core B hδB'4
    hVpriv_open := fun q => (O.hRaw_props q).1.sdiff hText_Dext_cl
    hVpriv_sub_Uminus := fun q => sdiff_subset.trans ((O.hRaw_props q).2.1.trans (sdiff_subset.trans ((B.hVroom_sub _).trans sdiff_subset)))
    hVpriv_disj_r345 := fun q => by
      rw [Set.disjoint_left]; rintro y hyV ⟨z, hz, rfl⟩
      have hyVr : T6.Φ z ∈ B.V_room (B.e_out.symm q.1) := ((O.hRaw_props q).2.1 hyV.1).1
      rcases hBody5_split (B.e_out.symm q.1) hz with hr3d | h45 | ⟨x', hne', hx'⟩
      · exact (B.hVroom_sub _ hyVr).2 (Or.inl (Or.inl (Or.inl (Or.inl hr3d))))
      · rw [B.e_out.apply_symm_apply] at h45; exact ((O.hRaw_props q).2.1 hyV.1).2 (Or.inr h45)
      · exact Set.disjoint_left.mp (B.hVroom_pw hne') hx' hyVr
    hVpriv_disj_r2 := fun q => Set.disjoint_left.mpr fun _ hyV hr2 =>
      (B.hVroom_sub _ ((O.hRaw_props q).2.1 hyV.1).1).2 (Or.inl (Or.inr hr2))
    hVpriv_disj_r3 := fun q => Set.disjoint_left.mpr fun _ hyV hr3 =>
      (B.hVroom_sub _ ((O.hRaw_props q).2.1 hyV.1).1).2 (Or.inr hr3)
    hVpriv_disj_TM := fun q => Set.disjoint_left.mpr fun _ hyV hTM => hyV.2 hTM
    hVpriv_pw := fun _ _ hne => (O.hVraw_pw hne).mono sdiff_subset sdiff_subset
    hWn_open := fun q => (O.hRaw_props q).2.2.1
    hSn_sub_W := fun q => (O.hRaw_props q).2.2.2.1
    hSn_int_U := fun q => (O.hRaw_props q).2.2.2.2.1
    hΦn_cd := fun q => (O.hRaw_props q).2.2.2.2.2.1
    hΦn_inj := fun q => (O.hRaw_props q).2.2.2.2.2.2.1
    hΦn_bij := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.1
    hΦn_Uminus := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.1.trans ((B.hVroom_sub _).trans sdiff_subset)
    hΦn_int_V := fun q y hy => by
      refine ⟨(O.hRaw_props q).2.2.2.2.2.2.2.2.2.1 hy, fun hTM => ?_⟩
      have hyZ : y ∈ Z_core := Or.inr (mem_iUnion.mpr ⟨q, by rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, (O.stage_new q).nostrict hz, rfl⟩⟩)
      rcases hTM with hT | hD
      · exact (hText_car_clean_core hT).2 (Or.inl (Or.inl (Or.inr hyZ)))
      · exact (hDext_clean_core hD).2 (Or.inl (Or.inr hyZ))
    hΦn_germ := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.1
    hSn_germ := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.1
    hDst_dif := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_germ := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_in_U := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_avoid := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_pw := fun q => (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  }⟩

end RouteB07C2ResolveSingleHandle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB07C2_resolve_single_handle
