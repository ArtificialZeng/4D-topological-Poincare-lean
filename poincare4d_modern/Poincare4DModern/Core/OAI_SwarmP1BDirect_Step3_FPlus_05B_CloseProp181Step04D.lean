import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_04B_ModeIITowerLifts4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_05A_Height4ContractAndBaseRest4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C1_Step0PatchAndDual4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D

/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Closure of BKKPR Prop. 18.1 Step 0
(`OAI_SwarmP1BDirect_Step3_FPlus_05B_CloseProp181Step04D`)

Closes the literal BKKPR Proposition 18.1 Step 0 sublemma
**`P1BStep3Prop181_Step0_PrecontractDuals`** (from `Step3_Sub1DClose_02_Prop181Interface4D.lean`)
unconditionally with zero `sorry`, zero `admit`, and only the standard 3 Lean axioms:

1. **`fplus_step0_build_stage2_dualSphere`**: for each `(k, i₁)`, builds a single balanced immersed
   Stage-2 dual 2-sphere `S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` inside the open `(1, 4)`
   mixed-chain room around `anchor k`, avoiding foreign `baseCarrier`, avoiding `Z_cap7_all` and all
   `h₂` on `mvfClosedCarrier`, and avoiding all `(-)`-side Stage-2 children `(dec.h₂ l j₁ i₂⁻).support`,
   by combining:
   - Obstacles (`routeB_step0_obstacles` + `fplus_stage1_baseRest_props`),
   - Stage-1 `S₁` (`fplus_stage_polarBoundary` + `p1bStep3_oaiStage_to_smoothModelSurface`),
   - Height-4 Mode-II core-avoiding `G_A` (`fplus_lift_stage1_child_modeII_extCollar_coreAvoid`),
   - `extCollar` Stage-2 `S_B` (`p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`),
   - `p1bStep3A_exterior_TMinus_coreAvoid` (`a = 3`) with `K_colL` placed in `Z_core` (avoided by
     `K_proj` via `fplus_Kproj_disj_of_openNbhd_circle` and `p1bStep3A_Kproj_disj_r3Dual`),
   - Compiled dual-sphere packager `routeB_step0_package_dualSphere` (`RouteB_04C1`).
2. **`fplus_prop181_step0_precontractDuals_uncond : P1BStep3Prop181_Step0_PrecontractDuals`**:
   plugs `fplus_step0_build_stage2_dualSphere` into compiled `routeB_prop181_step0_of_Sraw`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Prop181Step0Closure

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Small Tower, Swap, and Collar Helpers -/

private lemma fplus_dec_r1_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T) :
    dec.r₁.support ⊆ T.support := fun _ hx => by
  rw [dec.eq₁]; exact Tower.stage dec.h₁ hx

private lemma fplus_dec_h1_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T) (j₁ : dec.r₁.Outlet) :
    (dec.h₁ j₁).support ⊆ T.support := fun _ hx => by
  rw [dec.eq₁]; exact Tower.child_subset dec.h₁ j₁ hx

private lemma fplus_dec_r2_sub_h1 {T : Tower} (dec : SixLevelTowerDecomp T) (j₁ : dec.r₁.Outlet) :
    (dec.r₂ j₁).support ⊆ (dec.h₁ j₁).support := fun _ hx => by
  rw [dec.eq₂ j₁]; exact Tower.stage (dec.h₂ j₁) hx

private lemma fplus_dec_h2_sub_h1 {T : Tower} (dec : SixLevelTowerDecomp T) (j₁ : dec.r₁.Outlet)
    (i₂ : (dec.r₂ j₁).Outlet) :
    (dec.h₂ j₁ i₂).support ⊆ (dec.h₁ j₁).support := fun _ hx => by
  rw [dec.eq₂ j₁]; exact Tower.child_subset (dec.h₂ j₁) i₂ hx

private lemma fplus_dec_h1_att_sub_support {T : Tower} (dec : SixLevelTowerDecomp T) (j₁ : dec.r₁.Outlet) :
    (dec.h₁ j₁).attachingBoundary.support ⊆ (dec.h₁ j₁).support := by
  rw [dec.eq₂ j₁, Tower.attachingBoundary]
  exact ((dec.r₂ j₁).surface.attachingBoundary_subset_image.trans (dec.r₂ j₁).body).trans
    (Tower.stage (dec.h₂ j₁))

omit [SecondCountableTopology M] in
private lemma fplus_step0_grope_openCaps_subset_caps {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _C => image_subset_range _ _
  | _ + 1, _, G =>
      union_subset_union
        (iUnion_mono fun j => fplus_step0_grope_openCaps_subset_caps (G.childA j))
        (iUnion_mono fun j => fplus_step0_grope_openCaps_subset_caps (G.childB j))

private def fplus_stageSwapPair {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (f : TorusFactor) :
    Σ b' : FramedDiskBoundary M K, SmoothModelSurfaceStage4D b' :=
  match f with
  | .second => ⟨b, S⟩
  | .first => ⟨b.p1bStep3A_negV, S.p1bStep3A_swapAB⟩

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_genus {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (f : TorusFactor) :
    (fplus_stageSwapPair S f).2.toThickened.genus = S.toThickened.genus := by
  cases f <;> rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_thickening {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (f : TorusFactor) :
    (fplus_stageSwapPair S f).2.toThickened.thickening = S.toThickened.thickening := by
  cases f <;> rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_torusImg {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (f : TorusFactor) (j : Fin S.toThickened.genus) :
    (fplus_stageSwapPair S f).2.torusMap (j.cast (fplus_stageSwapPair_genus S f).symm) '' modelPuncturedTorus4D =
      S.torusMap j '' modelPuncturedTorus4D := by
  cases f
  · change (S.torusMap j ∘ p1bStep3A_torusSwapInv) '' modelPuncturedTorus4D = _
    rw [Set.image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
  · rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_basisA_first {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .first) (j : Fin S.toThickened.genus) :
    ((fplus_stageSwapPair S f).2.toThickened.basisA
      (j.cast (fplus_stageSwapPair_genus S f).symm)).map = (S.toThickened.basisB j).map := by
  subst hf; rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_basisA_second {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .second) (j : Fin S.toThickened.genus) :
    ((fplus_stageSwapPair S f).2.toThickened.basisA
      (j.cast (fplus_stageSwapPair_genus S f).symm)).map = (S.toThickened.basisA j).map := by
  subst hf; rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_basisB_first {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .first) (j : Fin S.toThickened.genus) :
    ((fplus_stageSwapPair S f).2.toThickened.basisB
      (j.cast (fplus_stageSwapPair_genus S f).symm)).map = (S.toThickened.basisA j).map := by
  subst hf; rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_basisB_second {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .second) (j : Fin S.toThickened.genus) :
    ((fplus_stageSwapPair S f).2.toThickened.basisB
      (j.cast (fplus_stageSwapPair_genus S f).symm)).map = (S.toThickened.basisB j).map := by
  subst hf; rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_torusMap_swap_first {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .first) (j : Fin S.toThickened.genus) :
    (fplus_stageSwapPair S f).2.torusMap (j.cast (fplus_stageSwapPair_genus S f).symm) =
      S.p1bStep3A_swapAB.torusMap j := by
  subst hf; rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_torusMap_inv_first {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .first) (j : Fin S.toThickened.genus) (z : Euc4) :
    (fplus_stageSwapPair S f).2.torusMap (j.cast (fplus_stageSwapPair_genus S f).symm) z =
      S.torusMap j (p1bStep3A_torusSwapInv z) := by
  subst hf; rfl

omit [SecondCountableTopology M] in
private lemma fplus_stageSwapPair_torusMap_second {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {f : TorusFactor} (hf : f = .second) (j : Fin S.toThickened.genus) :
    (fplus_stageSwapPair S f).2.torusMap (j.cast (fplus_stageSwapPair_genus S f).symm) =
      S.torusMap j := by
  subst hf; rfl

private lemma fplus_step0_polarCollarMap_re (η ρ sgn : ℝ) (z : Euc4) :
    (p1bStep3_polarCollarMap η ρ sgn z).2.re = (ρ / 8) * (euc4ToEuc2Prod z).2 0 := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
  · rw [p1bStep3_polarCollarMap_eq_inner hle]
  · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]

private lemma fplus_step0_extPolarCollarMap_re (η δ ρ Λ sgn : ℝ) (z : Euc4) :
    (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z).2.re = (ρ / 8) * (euc4ToEuc2Prod z).2 0 := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2
  · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]; exact fplus_step0_polarCollarMap_re η ρ sgn z
  · unfold p1bStep3A_extPolarCollarMap; rw [ite_eq_right hle]

/-! ## Section 2 — Single Stage-2 Balanced Dual Sphere (`fplus_step0_build_stage2_dualSphere`) -/

set_option maxHeartbeats 4000000 in
/-- **Step-0 Single Stage-2 Balanced Dual Sphere (`fplus_step0_build_stage2_dualSphere`)**:
For any `k : OG.κ` and `i₁ : (S0.dec k).r₁.Outlet`, builds a balanced immersed Stage-2 dual
2-sphere `S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` inside the `(1, 4)` mixed-chain
room around `anchor k`, satisfying all 5 inputs of `routeB_prop181_step0_of_Sraw`! -/
theorem fplus_step0_build_stage2_dualSphere
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    ∃ S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁,
      (∀ l, k ≠ l → Disjoint S.closedCarrier (C1.T6 l).baseCarrier) ∧
      (∀ l t, Disjoint S.mvfClosedCarrier (range (S0.cap7_gp l t).disc.disc.core)) ∧
      (∀ i₁' i₂, Disjoint S.mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support)) ∧
      (∀ x ∈ S.closedCarrier,
        P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ l j₁ i₂, (S0.dec l).isPlus2 i₂ = false →
        Disjoint S.closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support)) := by
  classical
  let T6 := C1.T6 k
  let dec := S0.dec k
  let i₁d : dec.r₁.Outlet := fplus_dualStage1Outlet dec i₁
  have hi₁_ne : i₁d ≠ i₁ := fplus_dualStage1Outlet_ne dec i₁
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let r₂d := dec.r₂ i₁d
  have hr₁_W : r₁.surface.image ⊆ T6.W := (r₁.body.trans (Tower.stage dec.h₁)).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    r₂.body.trans ((dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁)).trans ((Tower.child_subset dec.h₁ i₁).trans hs₁))
  have hh₁d_W : (dec.h₁ i₁d).support ⊆ T6.W := (Tower.child_subset dec.h₁ i₁d).trans hs₁
  -- Step 1: Obstacles (`routeB_step0_obstacles` + `fplus_stage1_baseRest_props`).
  let Z_forBase : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier
  let Z_cap7_all : Set M := ⋃ a : Σ l : OG.κ, (C1.T6 l).tower.Terminal,
    range (S0.cap7_gp a.1 a.2).disc.disc.core
  let K_rest₁ : Set M := fplus_stage1_baseRest T6 dec i₁
  let K_colL : Set M := T6.Φ '' T6.L ∪ range T6.collar.collarMap
  let K_h2_all : Set M := ⋃ (i₁' : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁').Outlet),
    T6.Φ '' (dec.h₂ i₁' i₂).support
  let Room0 : Set M := {x : M | P1BStep3MixedChain r ε 1 4 x
    (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}
  let V_ext : Set M := Room0 \ (OG.obstacleWExt ∪ Z_forBase ∪ K_colL ∪ K_rest₁ ∪
    T6.Φ '' (r₁.surface.image ∪ r₂.surface.image))
  obtain ⟨hZfor_cl, hZcap_cl, hKcolL_cl, hKh2_cl, hRoom0_o, hVext_o, hZfor_disj_base,
      hZcap_disj_r1, _, hKh2_r1, _, hKcolL_disj_h1d, hKcolL_disj_h1,
      hCap_core_Vext, hCap_open_h1d⟩ := routeB_step0_obstacles C1 hCol S0 k i₁
  obtain ⟨hKrest_cl, hKrest_disj_tor, hKrest_disj_h1d, hBase_cover⟩ :=
    fplus_stage1_baseRest_props T6 dec i₁
  let A_avoid : Set M := K_rest₁ ∪ Z_forBase ∪ Z_cap7_all ∪ K_h2_all
  have hA_cl : IsClosed A_avoid := ((hKrest_cl.union hZfor_cl).union hZcap_cl).union hKh2_cl
  let K_out_A : Set M := K_rest₁ ∪ K_colL ∪ Z_forBase
  have hKoutA_cl : IsClosed K_out_A := (hKrest_cl.union hKcolL_cl).union hZfor_cl
  have hKoutA_disj_h1d : Disjoint K_out_A (T6.Φ '' (dec.h₁ i₁d).support) :=
    Disjoint.union_left (Disjoint.union_left hKrest_disj_h1d hKcolL_disj_h1d)
      (hZfor_disj_base.mono_right ((image_mono (fplus_dec_h1_sub_tower dec i₁d)).trans
        ((image_mono subset_union_left).trans subset_union_left)))
  have hKtor_sub_r1 : r₁.surface.chart ''
      ((r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      r₁.surface.image := by
    rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨_, r₁.surface.sites.torus_mem_surface i₁.1.1.2 t ht, rfl⟩
  have hA_disj_tor : Disjoint A_avoid (T6.Φ '' (r₁.surface.chart ''
      ((r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) :=
    Disjoint.union_left
      (Disjoint.union_left (Disjoint.union_left hKrest_disj_tor
        (hZfor_disj_base.mono_right ((image_mono (hKtor_sub_r1.trans (r₁.body.trans (fplus_dec_r1_sub_tower dec)))).trans
          ((image_mono subset_union_left).trans subset_union_left))))
        (hZcap_disj_r1.mono_right (image_mono hKtor_sub_r1)))
      (hKh2_r1.mono_right (image_mono hKtor_sub_r1))
  -- Circle-avoidance of `K_colL` by `K_proj` (`FPlus_05A`):
  have hKcolL_disj_CA : Disjoint K_colL (T6.Φ '' (r₁.surface.chart ''
      ((r₁.surface.sites.torusInclusion i₁.1.1.1 ''
        Set.range (p1bStep3_swapFactor i₁.1.2).coordinateCircle) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    refine hKcolL_disj_h1d.mono_right (image_mono ?_)
    rintro _ ⟨⟨s, w⟩, ⟨⟨_, ⟨ζ, rfl⟩, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hmem : r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1
        ((p1bStep3_swapFactor i₁.1.2).coordinateCircle ζ), 0) ∈ (r₁.outletCircle i₁d).support := by
      rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle]
      exact ⟨ζ, by rw [FramedSurface.circle_outgoingBoundary]; rfl⟩
    rw [← (ha₁.entry i₁d).framedCircle_image_eq] at hmem
    exact fplus_dec_h1_att_sub_support dec i₁d hmem
  obtain ⟨α_col_max, ρ_col_max, hαcol0, hαcol16, hρcol0, _, hKproj_colL⟩ :=
    fplus_Kproj_disj_of_openNbhd_circle (K := OG.obstacleWExt) r₁.surface T6.openW T6.smooth hr₁_W
      i₁.1.1 i₁.1.2 hKcolL_cl hKcolL_disj_CA
  -- Step 2: Side-separated child boxes for `r₁`, `U_box_A := U_c0 i₁d ∩ Φ⁻¹'(K_out_Aᶜ)`, germs & tubes.
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₁ T6.openW hs₁ T6.openW (Tower.nostrict _ |>.trans hs₁)
  let U_box_A : Set complexTwoSpace := U_c0 i₁d ∩ T6.Φ ⁻¹' K_out_Aᶜ
  have hUboxA_o : IsOpen U_box_A :=
    (T6.smooth.continuousOn.mono (hUc0_W i₁d)).isOpen_inter_preimage (hUc0_o i₁d) hKoutA_cl.isOpen_compl
  have hUboxA_W : U_box_A ⊆ T6.W := inter_subset_left.trans (hUc0_W i₁d)
  have hUboxA_int : (dec.h₁ i₁d).interiorSupport ⊆ U_box_A := fun x hx =>
    ⟨hUc0_int i₁d hx, fun hK => Set.disjoint_left.mp hKoutA_disj_h1d hK ⟨x, (dec.h₁ i₁d).nostrict hx, rfl⟩⟩
  let W_noA : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' A_avoidᶜ
  have hWnoA_o : IsOpen W_noA := T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hA_cl.isOpen_compl
  have hgerm_d : SameBoundaryGerm (dec.h₁ i₁d).attachingBoundary.chart (r₁.outletCircle i₁d).chart := ha₁.entry i₁d
  have hgerm_s : SameBoundaryGerm r₂.surface.attachingBoundary.chart (r₁.outletCircle i₁).chart := by
    have h := ha₁.entry i₁; rwa [dec.eq₂ i₁, Tower.attachingBoundary] at h
  obtain ⟨V_gd, hVgd_nhds, hVgd_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_d
  obtain ⟨V_gd', hVgd'_o, hVgd'_sub, hVgd'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgd_nhds
  obtain ⟨ε_gd, hεgd_pos, hεgd_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgd'_o hVgd'_sub
  obtain ⟨V_gs, hVgs_nhds, hVgs_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_s
  obtain ⟨V_gs', hVgs'_o, hVgs'_sub, hVgs'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgs_nhds
  obtain ⟨ε_gs, hεgs_pos, hεgs_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgs'_o hVgs'_sub
  obtain ⟨e_bd, hbd_src, _, hbd_eq⟩ :=
    (dec.h₁ i₁d).attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hObd_open : IsOpen (e_bd.source ∩ (dec.h₁ i₁d).attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' K_out_Aᶜ)) := by
    have h1 : IsOpen (T6.W ∩ T6.Φ ⁻¹' K_out_Aᶜ) :=
      T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKoutA_cl.isOpen_compl
    exact (hbd_eq ▸ e_bd.continuousOn).isOpen_inter_preimage e_bd.open_source h1
  have hObd_sub : attachingCircle ⊆
      e_bd.source ∩ (dec.h₁ i₁d).attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' K_out_Aᶜ) := fun w hw =>
    ⟨hbd_src hw, hh₁d_W (fplus_dec_h1_att_sub_support dec i₁d ⟨w, hw, rfl⟩), fun hK =>
      Set.disjoint_left.mp hKoutA_disj_h1d hK ⟨_, fplus_dec_h1_att_sub_support dec i₁d ⟨w, hw, rfl⟩, rfl⟩⟩
  obtain ⟨ε_outA, hεoutA_pos, hεoutA_thick⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open hObd_open hObd_sub
  obtain ⟨η₁0, hη₁0_pos, hη₁0_half, hη₁0_sites⟩ := p1bStep3_sites_exists_eta r₁.surface.sites
  let η₁ : ℝ := η₁0 / 2
  have hη₁_pos : 0 < η₁ := half_pos hη₁0_pos
  have hη₁_half : η₁ < 1 / 2 := by dsimp [η₁]; linarith
  have hη₁_sites : ∀ p ∈ r₁.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₁ :=
    fun p hp => by dsimp [η₁]; linarith [hη₁0_sites p hp]
  obtain ⟨η₂, hη₂_pos, hη₂_half, hη₂_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  obtain ⟨η₂d, hη₂d_pos, hη₂d_half, hη₂d_sites⟩ := p1bStep3_sites_exists_eta r₂d.surface.sites
  obtain ⟨ρ_bdy1, hρbdy1_pos, hb1_build⟩ :=
    fplus_stage_polarBoundary (K := OG.obstacleWExt) r₁.surface T6.openW T6.smooth T6.injective
      hr₁_W hW_obs hη₁_pos hη₁_half
  obtain ⟨ρ_surf1, ρ_tube1, hρsurf1_pos, hρtube1_pos, hSurf1⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₁.surface
      (by obtain ⟨x⟩ := dec.ne₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₁_W hW_obs hη₁_pos hη₁_half hη₁_sites
  obtain ⟨e_r1, U_surf1, _, _, ρ_tube0, _, _, he_eq1, _, hsurf1_sub, hρt0_pos, htube1_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₁.surface T6.openW hr₁_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- `A_avoid`-clear tube around handle torus `i₁.1.1` of `r₁`:
  let K_tor : Set r₁.surface.sites.ambientSurface := r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₁.surface.sites.diffeoOn_torusInclusion i₁.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : K_tor ⊆ r₁.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₁.surface.sites.torus_mem_surface i₁.1.1.2 t ht
  have hKtor_WnoA : r₁.surface.chart '' (K_tor ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_noA := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₁_W ⟨s, hKtor_sub hs, rfl⟩, fun hA =>
      Set.disjoint_left.mp hA_disj_tor hA ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_nA, hρnA_pos, hρnA_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W hKtor_cpt hKtor_sub hWnoA_o hKtor_WnoA
  -- Uniform `η_c, δ_c, Λ_c` for height-4 `G_A` (on `dec.h₁ i₁d`) and `S_B` (on `r₂.surface`):
  let S_etac : Finset ℝ :=
    {1 / 4, η₂ / 2, η₂d / 2, ρ_tube1 / 2, ρ_tube0 / 2, 4 * ρ_side, 2 * ε_gd, 2 * ε_gs, 2 * ε_outA}
  have hSetac_ne : S_etac.Nonempty := by simp [S_etac]
  let η_c : ℝ := S_etac.min' hSetac_ne
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_etac, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  have hηc_le : ∀ x ∈ S_etac, η_c ≤ x := fun x hx => Finset.min'_le S_etac x hx
  have hηc_4 : η_c ≤ 1 / 4 := hηc_le (1 / 4) (by simp [S_etac])
  have hηc_η2 : η_c ≤ η₂ / 2 := hηc_le (η₂ / 2) (by simp [S_etac])
  have hηc_η2d : η_c ≤ η₂d / 2 := hηc_le (η₂d / 2) (by simp [S_etac])
  have hηc_tube1 : η_c ≤ ρ_tube1 / 2 := hηc_le (ρ_tube1 / 2) (by simp [S_etac])
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := hηc_le (ρ_tube0 / 2) (by simp [S_etac])
  have hηc_side : η_c ≤ 4 * ρ_side := hηc_le (4 * ρ_side) (by simp [S_etac])
  have hηc_egd : η_c ≤ 2 * ε_gd := hηc_le (2 * ε_gd) (by simp [S_etac])
  have hηc_egs : η_c ≤ 2 * ε_gs := hηc_le (2 * ε_gs) (by simp [S_etac])
  have hηc_eoutA : η_c ≤ 2 * ε_outA := hηc_le (2 * ε_outA) (by simp [S_etac])
  have hηc_sites2 : ∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₂_sites p hp]
  have hηc_sites2d : ∀ p ∈ r₂d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₂d_sites p hp]
  let δ_c : ℝ := η_c / 8
  have hδc0 : 0 < δ_c := by positivity
  have hδc_η : δ_c ≤ η_c / 8 := le_rfl
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp [δ_c]; linarith
  let Λ_c : ℝ := 1 / 4
  have hΛ_def : Λ_c = 1 / 4 := rfl
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  -- Step 3: Obtain height-4 Mode-II `G_A` builder (`FPlus_04B`) and `S_B` builder (`RouteB_03A`).
  obtain ⟨E_caps, _, ρ_d_max, K_bd, _, hEcaps_cl, _, hEcaps_Vext, _, _,
      hρd_pos, hKbd_cpt, hKbd_sub, _, _, hGA_build⟩ :=
    fplus_lift_stage1_child_modeII_extCollar_coreAvoid T6 dec i₁d hUboxA_o hUboxA_W hUboxA_int
      (S0.cap7_gp k) hVext_o hCap_core_Vext hCap_open_h1d hηc0 (by linarith) hηc_sites2d
      hδc0 hδc_η hΛc0 hΛc2
  obtain ⟨e_r2, U_surf2, ρ_s_max, ρ_tube2, he_eq2, hsurf2_sub, htube2_sub, hρs_pos, hρt2_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hηc0 (by linarith) hηc_sites2 hδc0 hδc_η hΛc0 hΛc2
  -- Separate `E_caps`, `K_bd`, `K_bs0`, `R2_far`, `K_hd_in` from `r₁.surface`!
  have hEcaps_disj_r1 : Disjoint E_caps (T6.Φ '' r₁.surface.image) :=
    Set.disjoint_left.mpr fun _ hE hr1 => (hEcaps_Vext hE).2 (Or.inr (image_mono subset_union_left hr1))
  have hr1_in_noE : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      T6.W ∩ T6.Φ ⁻¹' E_capsᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₁_W ⟨s, hs, rfl⟩, fun hE => Set.disjoint_left.mp hEcaps_disj_r1 hE ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_nE, hρnE_pos, hρnE_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      r₁.surface.sites.isCompact_surface Subset.rfl
      (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hEcaps_cl.isOpen_compl) hr1_in_noE
  obtain ⟨hKs2_cpt, hKs2_sub, hKs2_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₂.surface hηc0 (by linarith) hηc_sites2
  let K_bs0 : Set complexTwoSpace := r₂.surface.chart ''
    ((r₂.surface.sites.planeInclusion '' (r₂.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
      ⋃ p ∈ r₂.surface.sites.sites, r₂.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKbs0_cpt : IsCompact K_bs0 :=
    (hKs2_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₂.surface.diffeoOn.cont.mono fun _ h => ⟨hKs2_sub h.1, h.2⟩)
  have hKbs0_Uc : K_bs0 ⊆ U_c0 i₁ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact hUc0_int i₁ ⟨(dec.eq₂ i₁ ▸ Tower.stage _) (r₂.body ⟨s, hKs2_sub hs, rfl⟩), fun hb =>
      Set.disjoint_left.mp hKs2_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ (by simpa [dec.eq₂ i₁] using hb)⟩
  obtain ⟨O_bs, hObs_o, hKbs0_Obs, hObs_cl_cpt, hObs_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKbs0_cpt (hUc0_o i₁) hKbs0_Uc
  obtain ⟨ρ_Obs, hρObs_pos, hρObs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKs2_cpt hKs2_sub hObs_o hKbs0_Obs
  obtain ⟨ρ_sbd, hρsbd_pos, hSep_d⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hKbd_cpt
      ((hUc0_disj i₁d).mono (hKbd_sub.trans inter_subset_left) r₁.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hObs_cl_cpt
      ((hUc0_disj i₁).mono hObs_cl_sub r₁.body)
  let ε_far : ℝ := min (ε_gs / 2) (min (η₂ / 2) (min (ρ_tube1 / 2) (1 / 4)))
  have hεfar_pos : 0 < ε_far :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hεfar_gs : ε_far ≤ ε_gs / 2 := min_le_left _ _
  have hεfar_η2 : ε_far ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεfar_t1 : ε_far ≤ ρ_tube1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
      z ∈ r₂.surface.sites.puncturedDisk ∧
      (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk 2)) ∧
      r₂.surface.parametrization (r₂.surface.sites.planeInclusion z) =
        r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 (z, 0)) := by
    intro z hz_lo hz_hi
    have hz_rem : ∀ (rad : ℝ), rad ≤ 2 → z ∈ r₂.surface.sites.remainingPlane (closedDisk rad) := by
      intro rad hrad
      rw [r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
      have h1 : ‖z - p.center‖ ≤ rad * p.radius := by
        rw [closedDisk_mem] at hmem
        have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
          change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
          ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
        exact hmem
      have h2 := hη₂_sites p hp
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      have h4 : rad * p.radius ≤ 2 * p.radius := mul_le_mul_of_nonneg_right hrad p.radius_pos.le
      linarith
    have hz_pd : z ∈ r₂.surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hz_hi, by
        rw [HandleSites.puncturedPlane, r₂.surface.sites.remainingPlane_iff]
        intro p hp hmem
        exact r₂.surface.sites.remainingPlane_iff.mp (hz_rem 1 (by norm_num)) p hp
          (closedDisk_mem.mpr (mem_ball_zero_iff.mp hmem).le)⟩
    refine ⟨hz_pd, fun hlt => ⟨mem_ball_zero_iff.mpr hlt, hz_rem 2 le_rfl⟩, ?_⟩
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_V : (z, (0 : ℂ)) ∈ V_gs := hVgs'_mem (hεgs_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        linarith⟩))
    have hEq := hVgs_eq (z, 0) hz_V
    rw [TowerStage.outletCircle, r₁.surface.outgoingBoundary_eq i₁.1, r₁.freeFactorUntwisted i₁.1 i₁.2] at hEq
    exact hEq
  let O_band_far : Set r₂.surface.sites.ambientSurface :=
    r₂.surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObf_open : IsOpen O_band_far := by
    have hsub_ch : {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₂.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₂_sites p hp, p.radius_pos]
    exact (r₂.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R2_far_c : Set complexTwoSpace := r₂.surface.parametrization '' (r₂.surface.sites.surface \ O_band_far)
  have hR2far_cpt : IsCompact R2_far_c :=
    (r₂.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₂.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR2far_disj_r1 : Disjoint R2_far_c r₁.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hy1
    have hy_int : r₂.surface.parametrization x ∈ (dec.h₁ i₁).interiorSupport := by
      refine ⟨(dec.eq₂ i₁ ▸ Tower.stage _) (r₂.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₂ i₁, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₂.surface.parametrization (r₂.surface.sites.planeInclusion w.1) = r₂.surface.parametrization x := by
        have h0 : r₂.surface.chart (r₂.surface.sites.planeInclusion w.1, w.2) = r₂.surface.parametrization x := hEq
        rwa [hw2] at h0
      have hx_eq := r₂.surface.embeddingOn_parametrization.injOn
        (r₂.surface.sites.plane_mem_surface (hr2_band_sub_chart w.1 (by linarith) hw1.le).1) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hy_int (r₁.body hy1)
  obtain ⟨ρ_r2far, hρr2far_pos, hSep_r2far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hR2far_cpt hR2far_disj_r1
  let δ_sp : ℝ := min (ε_gd / 2) (min (η₂d / 2) (ρ_tube0 / 2))
  have hδsp0 : 0 < δ_sp := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    fplus_towerSupport_split (ha₁.sub i₁d) hδsp0
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hKhdin_cpt
      ((ha₁.interior_disjoint i₁d).mono hKhdin_int r₁.body)
  -- Step 4: Choose `ρ_base > 0` below ALL thresholds, build `b₁`, `S₁`, `S₁'`, `j'`.
  let R_list : Finset ℝ :=
    {ρ_bdy1, ρ_surf1, 1 / (2 * Real.pi), 8 * ρ_col_max, δ_pt, ρ_tube1 / 2, ρ_tube0 / 2, ρ_tube2,
     ρ_side, ρ_nA / 2, ρ_nE / 2, 8 * ρ_d_max, 8 * ρ_s_max, 4 * ρ_Obs,
     ρ_sbd, ρ_sbs, ρ_r2far, ρ_hdin, 2 * ε_far, ε_gd / 2, ε_gs / 2, ε_outA / 2}
  have hR_ne : R_list.Nonempty := by simp [R_list]
  let ρ_max : ℝ := R_list.min' hR_ne
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_list, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | positivity | linarith
  let ρ_base : ℝ := ρ_max / 2
  have hρ0 : 0 < ρ_base := half_pos hρmax_pos
  have hρ_lt_mem : ∀ x ∈ R_list, ρ_base < x := fun x hx => by
    have : ρ_max ≤ x := Finset.min'_le R_list x hx; dsimp only [ρ_base]; linarith
  have hρ_bdy1 : ρ_base < ρ_bdy1 := hρ_lt_mem ρ_bdy1 (by simp [R_list])
  have hρ_surf1 : ρ_base < ρ_surf1 := hρ_lt_mem ρ_surf1 (by simp [R_list])
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := hρ_lt_mem (1 / (2 * Real.pi)) (by simp [R_list])
  have hρ_col : ρ_base < 8 * ρ_col_max := hρ_lt_mem (8 * ρ_col_max) (by simp [R_list])
  have hρ_pt : ρ_base < δ_pt := hρ_lt_mem δ_pt (by simp [R_list])
  have hρ_tube1 : ρ_base < ρ_tube1 / 2 := hρ_lt_mem (ρ_tube1 / 2) (by simp [R_list])
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := hρ_lt_mem (ρ_tube0 / 2) (by simp [R_list])
  have hρ_tube2 : ρ_base < ρ_tube2 := hρ_lt_mem ρ_tube2 (by simp [R_list])
  have hρ_side : ρ_base < ρ_side := hρ_lt_mem ρ_side (by simp [R_list])
  have hρ_nA : ρ_base < ρ_nA / 2 := hρ_lt_mem (ρ_nA / 2) (by simp [R_list])
  have hρ_nE : ρ_base < ρ_nE / 2 := hρ_lt_mem (ρ_nE / 2) (by simp [R_list])
  have hρ_d_lt : ρ_base < 8 * ρ_d_max := hρ_lt_mem (8 * ρ_d_max) (by simp [R_list])
  have hρ_s_lt : ρ_base < 8 * ρ_s_max := hρ_lt_mem (8 * ρ_s_max) (by simp [R_list])
  have hρ_Obs_lt : ρ_base < 4 * ρ_Obs := hρ_lt_mem (4 * ρ_Obs) (by simp [R_list])
  have hρ_sbd_lt : ρ_base < ρ_sbd := hρ_lt_mem ρ_sbd (by simp [R_list])
  have hρ_sbs_lt : ρ_base < ρ_sbs := hρ_lt_mem ρ_sbs (by simp [R_list])
  have hρ_r2far_lt : ρ_base < ρ_r2far := hρ_lt_mem ρ_r2far (by simp [R_list])
  have hρ_hdin_lt : ρ_base < ρ_hdin := hρ_lt_mem ρ_hdin (by simp [R_list])
  have hρ_far_lt : ρ_base < 2 * ε_far := hρ_lt_mem (2 * ε_far) (by simp [R_list])
  have hρ_egd_lt : ρ_base < ε_gd / 2 := hρ_lt_mem (ε_gd / 2) (by simp [R_list])
  have hρ_egs_lt : ρ_base < ε_gs / 2 := hρ_lt_mem (ε_gs / 2) (by simp [R_list])
  have hρ_eoutA_lt : ρ_base < ε_outA / 2 := hρ_lt_mem (ε_outA / 2) (by simp [R_list])
  let ρ_tor : ℝ := ρ_base / 8
  have hρtor_def : ρ_tor = ρ_base / 8 := rfl
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨b₁, hb1_eq⟩ := hb1_build hρ0 hρ_bdy1
  obtain ⟨e₁, S₁, hG₁, hS1_W, hS1_tube, _, _, hS1_torNorm, hS1_basis, hS1_torEq, _, _⟩ :=
    hSurf1 ρ_base hρ0 hρ_surf1 (b := b₁) (TW := id) contDiff_id
      (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb1_eq
  let j₀ := e₁.symm i₁.1.1
  let j : Fin S₁.toThickened.genus := j₀.cast hG₁.symm
  have hej : e₁ j₀ = i₁.1.1 := e₁.apply_symm_apply i₁.1.1
  have hS1_torEq' : ∀ z : Euc4, S₁.torusMap j z =
      T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))) :=
    fun z => by rw [hS1_torEq j₀, hej]
  let S₁_pair := fplus_stageSwapPair S₁ i₁.1.2
  let b₁' : FramedDiskBoundary M OG.obstacleWExt := S₁_pair.1
  let S₁' : SmoothModelSurfaceStage4D b₁' := S₁_pair.2
  have hS1'_genus : S₁'.toThickened.genus = S₁.toThickened.genus := fplus_stageSwapPair_genus S₁ i₁.1.2
  let j' : Fin S₁'.toThickened.genus := j.cast hS1'_genus.symm
  have hS1'_thick : S₁'.toThickened.thickening = S₁.toThickened.thickening := fplus_stageSwapPair_thickening S₁ i₁.1.2
  have hS1'_tor_img : S₁'.torusMap j' '' modelPuncturedTorus4D = S₁.torusMap j '' modelPuncturedTorus4D :=
    fplus_stageSwapPair_torusImg S₁ i₁.1.2 j
  have hS1'_tor_nA : Disjoint A_avoid (S₁'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [hS1'_tor_img, Set.disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ hA
    rw [hS1_torEq j₀, hej] at hA
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    let tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ.1 φ.1 v.1)
    have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    have htw2 : ‖tw.2‖ ≤ ρ_tor := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      simp only [p1bStep3_normalSign, one_mul, Complex.eta]
      rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
      nlinarith only [hρtor_pos, mem_closedBall_zero_iff.mp v.2]
    exact (hρnA_sub ⟨(r₁.surface.sites.torusInclusion i₁.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp only; linarith only [htw2, hρ_nA, hρtor_def, hρ0])⟩, rfl⟩).2 hA
  have hEcaps_disj_S1 : Disjoint E_caps S₁'.toThickened.thickening := by
    rw [hS1'_thick, Set.disjoint_left]; intro y hE hyS
    rcases hS1_tube hyS with ⟨z', hz', hEq⟩
    have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_nE)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith only [hρ_nE, hρ0])))
    exact (hρnE_sub (hsub hz')).2 (hEq ▸ hE)
  -- Step 5: Build height-4 `G_A : SmoothModelGrope4D (S₁'.basisA j') 4` and `S_B : SmoothModelSurfaceStage4D (S₁'.basisB j')`!
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  have hOut1_eq (o : r₁.Outlet) :
      (r₁.outletCircle o).chart = r₁.surface.chart ∘ r₁.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₁.surface.outgoingBoundary_eq, r₁.freeFactorUntwisted o.1 o.2]
  let sgn_d : ℝ := match i₁.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₁.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by cases h : i₁.1.2 <;> simp [sgn_d, h]
  have hsgn_s : |sgn_s| = 1 := by cases h : i₁.1.2 <;> simp [sgn_s, h]
  have hExtCol_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o : r₁.Outlet := if isSelf then i₁ else i₁d
      let sg : ℝ := if isSelf then sgn_s else sgn_d
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sg (TW_n (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      ((if isSelf then r₂.surface.attachingBoundary.chart w_pol else (dec.h₁ i₁d).attachingBoundary.chart w_pol) =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube1 ∧ ‖out.2‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) ∧
      (isSelf = false → T6.Φ ((dec.h₁ i₁d).attachingBoundary.chart w_pol) ∉ K_out_A) := by
    intro isSelf p hge o sg w_pol out
    have hu_lo : 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ := by
      rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hp := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsg o.1.2 hu_lo hu_hi hv_le
    have hdist_ac : ∀ (ε_g : ℝ), η_c / 8 + 4 * ρ_tor < ε_g → w_pol ∈ Metric.thickening ε_g attachingCircle := by
      intro ε_g hlt
      have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w_pol.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hp.2.2.2.2.1])]
      constructor <;> linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
    have hgerm_eq : (if isSelf then r₂.surface.attachingBoundary.chart w_pol
        else (dec.h₁ i₁d).attachingBoundary.chart w_pol) =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2) := by
      cases isSelf
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgd_eq w_pol (hVgd'_mem (hεgd_thick (hdist_ac ε_gd (by linarith only [hηc_egd, hρ_egd_lt, hρtor_def, hεgd_pos]))))
        rw [hV, hOut1_eq i₁d]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, i₁d, fplus_dualStage1Outlet]; rfl
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgs_eq w_pol (hVgs'_mem (hεgs_thick (hdist_ac ε_gs (by linarith only [hηc_egs, hρ_egs_lt, hρtor_def, hεgs_pos]))))
        rw [hV, hOut1_eq i₁]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, hδpt o.1.2 _ _ (lt_of_le_of_lt hp.2.2.2.1 (by linarith only [hρ_pt, hρtor_def, hρ0])),
      by linarith only [hp.2.2.1, hηc_side, hρ_side, hρtor_def],
      by linarith only [hp.2.2.1, hηc_tube1, hρ_tube1, hρtor_def, hρtube1_pos],
      by linarith only [hp.2.2.1, hηc_tube0, hρ_tube0, hρtor_def, hρt0_pos],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt),
      fun _ => (hεoutA_thick (hdist_ac ε_outA (by linarith only [hηc_eoutA, hρ_eoutA_lt, hρtor_def, hεoutA_pos]))).2.2⟩
  have hbA_match : ∀ p : attachingRegion,
      (S₁'.toThickened.basisA j').map p =
        T6.Φ (r₂d.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_props false p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq_g
    rw [dec.eq₂ i₁d, Tower.attachingBoundary] at hEq_g
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]
    rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_4]) p]
    cases hf : i₁.1.2
    · have h1 := (hS1_basis j₀ η_c hηc0 p).2
      have hbas : (S₁'.toThickened.basisA j').map p = (S₁.toThickened.basisB j).map p :=
        congrFun (fplus_stageSwapPair_basisA_first S₁ hf j) p
      rw [hbas, h1, hej]; simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, lam_tor, ρ_tor]; rfl
    · have h1 := (hS1_basis j₀ η_c hηc0 p).1
      have hbas : (S₁'.toThickened.basisA j').map p = (S₁.toThickened.basisA j).map p :=
        congrFun (fplus_stageSwapPair_basisA_second S₁ hf j) p
      rw [hbas, h1, hej]; simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, lam_tor, ρ_tor]; rfl
  have hbB_match : ∀ p : attachingRegion,
      (S₁'.toThickened.basisB j').map p =
        T6.Φ (r₂.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_props true p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    simp only [↓reduceIte] at hEq_g
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]
    rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_4]) p]
    cases hf : i₁.1.2
    · have h1 := (hS1_basis j₀ η_c hηc0 p).1
      have hbas : (S₁'.toThickened.basisB j').map p = (S₁.toThickened.basisA j).map p :=
        congrFun (fplus_stageSwapPair_basisB_first S₁ hf j) p
      rw [hbas, h1, hej]; simp [hf, sgn_s, HandleSites.outletChart, lam_tor, ρ_tor]; rfl
    · have h1 := (hS1_basis j₀ η_c hηc0 p).2
      have hbas : (S₁'.toThickened.basisB j').map p = (S₁.toThickened.basisB j).map p :=
        congrFun (fplus_stageSwapPair_basisB_second S₁ hf j) p
      rw [hbas, h1, hej]; simp [hf, sgn_s, HandleSites.outletChart, lam_tor, ρ_tor]; rfl
  obtain ⟨G_A, η_colA, hηcolA0, hηcolA_le, hGA_col_raw, hGA_W, hGA_body, hGA_caps, _, hGA_cut, hGA_rot_avoid⟩ :=
    hGA_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcolB0, hηcolB_le, hSB_col_raw⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  let δ_A : ℝ := 4 * η_colA
  let δ_B : ℝ := 4 * η_colB
  have hδA0 : 0 < δ_A := by dsimp [δ_A]; positivity
  have hδA8 : δ_A ≤ 1 / 8 := by dsimp [δ_A]; linarith
  have hδB0 : 0 < δ_B := by dsimp [δ_B]; positivity
  have hδB8 : δ_B ≤ 1 / 8 := by dsimp [δ_B]; linarith
  have hS1'_ext_match : ∀ (side : Bool) (p : StandardHandle), 1 - δ_c / 4 ≤ ‖(p.1 : Euc2)‖ →
      S₁'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
        T6.Φ ((if side then r₂.surface.attachingBoundary.chart else r₂d.surface.attachingBoundary.chart)
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (if side then sgn_s else sgn_d) (TW_n (handleToEuc4 p)))) := by
    intro side p hge
    have hp_lo : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hp1_le : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ = 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
      rw [collarLinMap_norm_fst (by simpa [handleToEuc4] using show (0 : ℝ) < ‖(p.1 : Euc2)‖ by linarith only [hge, hδc8])
        (by simpa [handleToEuc4] using show (0 : ℝ) < 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) by rw [hΛ_def]; linarith only [hge, hδc8, hp1_le]),
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ := by
      rw [hcl_norm, hΛ_def]; linarith only [hge, hδc8, hp1_le]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ < 2 := by
      rw [hcl_norm, hΛ_def]; linarith only [hge, hδc8, hp1_le]
    have hgerm := (hExtCol_props side p (by dsimp [δ_c] at hge; linarith only [hge, hηc0])).1
    have hgerm' : (if side then r₂.surface.attachingBoundary.chart else r₂d.surface.attachingBoundary.chart)
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (if side then sgn_s else sgn_d) (TW_n (handleToEuc4 p))) =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1
          ((if side then i₁ else i₁d).1.2.outletCoordinates
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (if side then sgn_s else sgn_d) (TW_n (handleToEuc4 p)))).1,
          ((if side then i₁ else i₁d).1.2.outletCoordinates
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (if side then sgn_s else sgn_d) (TW_n (handleToEuc4 p)))).2) := by
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte] at hgerm ⊢
        simpa [dec.eq₂ i₁d, Tower.attachingBoundary] using hgerm
      · simp only [↓reduceIte] at hgerm ⊢
        exact hgerm
    rw [hgerm']
    cases hf : i₁.1.2
    · have hswap : S₁'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
          S₁.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_c (handleToEuc4 p))) := by
        rw [congrFun (fplus_stageSwapPair_torusMap_swap_first S₁ hf j) _]
        exact S₁.p1bStep3A_swapAB_torusMap_extBasis j side hcl_lo hcl_hi
      rw [hswap, hS1_torEq',
        p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith only [hηc_4]) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) (!side) hp_lo hp_hi hv0 hv1]
      cases side <;> (simp [sgn_s, sgn_d, i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor]; rfl)
    · rw [congrFun (fplus_stageSwapPair_torusMap_second S₁ hf j) _, hS1_torEq',
        p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith only [hηc_4]) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) side hp_lo hp_hi hv0 hv1]
      cases side <;> (simp [sgn_s, sgn_d, i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor]; rfl)
  have hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S₁'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hGA_col_raw p (by dsimp [δ_A] at hge; linarith), hS1'_ext_match false p (by dsimp [δ_A] at hge; linarith)]
    rfl
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hSB_col_raw p (by dsimp [δ_B] at hge; linarith), hS1'_ext_match true p (by dsimp [δ_B] at hge; linarith)]
    rfl
  -- Step 6: Verify `hGA_inter_S1`, `hSB_inter_S1`, `hGA_disj_SB`, `hGA_caps_disj_S1`, `hGA_openCaps_disj`, `hGA_disj_KoutA`, `hGA_car_disj_r2`.
  have hGA_inter_S1 : G_A.bodyCarrier ∩ S₁'.toThickened.thickening = Set.range (S₁'.toThickened.basisA j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_A) (S₁'.toThickened.basisA_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS1'_thick] at hy_S
    rcases hGA_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS1_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube1_sub ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUboxA_W (hKbd_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht1, _, _, _, hexit, _⟩ := hExtCol_props false p hge
        simp only [Bool.false_eq_true, ↓reduceIte] at heq ht ht1 hexit
        rw [dec.eq₂ i₁d, Tower.attachingBoundary] at heq
        rw [heq] at hy_S
        have hle := hS1_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht1
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbA_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hSB_twoZone_clean : ∀ y ∈ S_B.toThickened.thickening,
      y ∈ T6.Φ '' closure O_bs ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ (r₂.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p)))) := fun y hy => by
    rcases hSB_twoZone y hy with ⟨z, hz, rfl⟩ | hcol
    · left; refine ⟨z, subset_closure (hρObs_sub ?_), rfl⟩
      exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hz
    · exact Or.inr hcol
  have hSB_inter_S1 : S_B.toThickened.thickening ∩ S₁'.toThickened.thickening = Set.range (S₁'.toThickened.basisB j').map := by
    apply Subset.antisymm _ (subset_inter S_B.toThickened.bdry_subset (S₁'.toThickened.basisB_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS1'_thick] at hy_S
    rcases hSB_twoZone_clean y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS1_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube1_sub ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₁ (hObs_cl_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_s hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht1, _, _, _, hexit, _⟩ := hExtCol_props true p hge
        simp only [↓reduceIte] at heq ht ht1 hexit
        rw [heq] at hy_S
        have hle := hS1_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht1
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · have hzx := T6.injective (hUboxA_W (hKbd_sub hz₁)) (hUc0_W i₁ (hObs_cl_sub hz₂)) hEq.symm
        exact Set.disjoint_left.mp (hUc0_pw hi₁_ne) (hKbd_sub hz₁).1 (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _, _⟩ := hExtCol_props true p₂ hge₂
        simp only [↓reduceIte] at heq ht hside ht0 hpos hneg
        have hz2W : r₂.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂))) ∈ T6.W := by
          rw [heq]; exact (htube1_sub ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective (hUboxA_W (hKbd_sub hz₁)) hz2W hEq
        rw [heq] at hzx
        exact hUc0_side i₁d i₁ hi₁_ne _ _ ht hside.le hpos hneg (hzx ▸ (hKbd_sub hz₁).1)
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _, _⟩ := hExtCol_props false p₁ hge₁
        simp only [Bool.false_eq_true, ↓reduceIte] at heq ht hside ht0 hpos hneg
        rw [dec.eq₂ i₁d, Tower.attachingBoundary] at heq
        have hz1W : r₂d.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁))) ∈ T6.W := by
          rw [heq]; exact (htube1_sub ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective hz1W (hUc0_W i₁ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₁ i₁d hi₁_ne.symm _ _ ht hside.le hpos hneg (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _, _⟩ := hExtCol_props false p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _, _⟩ := hExtCol_props true p₂ hge₂
        simp only [Bool.false_eq_true, ↓reduceIte] at heq₁ ht₁ ht0₁ hpos₁ hneg₁ heq₂ ht₂ ht0₂ hpos₂ hneg₂
        rw [dec.eq₂ i₁d, Tower.attachingBoundary] at heq₁
        let out₁ := i₁d.1.2.outletCoordinates (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁)))
        let out₂ := i₁.1.2.outletCoordinates (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂)))
        have hs1 := htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 out₁.1, out₁.2) ∈ U_surf1 ×ˢ ball 0 ρ_tube0 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩)
        have hs2 := htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 out₂.1, out₂.2) ∈ U_surf1 ×ˢ ball 0 ρ_tube0 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩)
        have hzx := T6.injective (heq₁.symm ▸ hs1.2) (heq₂.symm ▸ hs2.2) hEq
        rw [heq₁, heq₂] at hzx
        have hpair := e_r1.injOn hs1.1 hs2.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact hzx)
        have hre := congrArg (fun q : r₁.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₁.1.2
        · have h1 := hneg₁ (by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf])
          have h2 := hpos₂ hf
          linarith
        · have h1 := hpos₁ (by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf])
          have h2 := hneg₂ hf
          linarith
  have hGA_caps_disj_S1 : Disjoint G_A.capsCarrier S₁'.toThickened.thickening := by
    refine Disjoint.mono_left hGA_caps (Disjoint.union_left ?_ hEcaps_disj_S1)
    rw [hS1'_thick, Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyS
    have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    rcases hS1_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ T6.W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube1_sub ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hzx := T6.injective (hUboxA_W (hKbd_sub hz)) hz'W hEq.symm
    exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
  have hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₁'.toThickened.thickening ∪ G_A.bodyCarrier) :=
    Disjoint.union_right (hGA_caps_disj_S1.mono_left (fplus_step0_grope_openCaps_subset_caps G_A))
      (step1_grope_openCaps_disj_body G_A)
  have hGA_disj_KoutA : Disjoint G_A.carrier K_out_A := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hy with hb | hc
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact (hKbd_sub hz).2 hK
      · have hnot := (hExtCol_props false p hge).2.2.2.2.2.2.2.2 rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hnot
        rw [dec.eq₂ i₁d, Tower.attachingBoundary] at hnot
        exact hnot hK
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hE
      · exact (hKbd_sub hz).2 hK
      · rcases hK with (hR | hCL) | hF
        · exact (hEcaps_Vext hE).2 (Or.inl (Or.inr hR))
        · exact (hEcaps_Vext hE).2 (Or.inl (Or.inl (Or.inr hCL)))
        · exact (hEcaps_Vext hE).2 (Or.inl (Or.inl (Or.inl (Or.inr hF))))
  have hGA_car_disj_r2 : Disjoint G_A.carrier (T6.Φ '' r₂.surface.image) := by
    have hr2_sub_h1 : r₂.surface.image ⊆ U_c0 i₁ ∪ r₁.surface.image := fun x hx => by
      by_cases hA : x ∈ (dec.h₁ i₁).attachingBoundary.support
      · exact Or.inr (r₁.surface.outgoingBoundary_subset_interior i₁.1 ((ha₁.entry i₁).framedCircle_image_eq ▸ hA)).1
      · exact Or.inl (hUc0_int i₁ ⟨(dec.eq₂ i₁ ▸ Tower.stage _) (r₂.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    rcases hy with hb | hc
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · have hzx := T6.injective (hUboxA_W (hKbd_sub hz)) (hr₂_W hx) hEqx.symm
        rcases hr2_sub_h1 (hzx ▸ hx) with hU1 | hR1
        · exact Set.disjoint_left.mp (hUc0_pw hi₁_ne) (hKbd_sub hz).1 hU1
        · exact Set.disjoint_left.mp (hUc0_disj i₁d) (hKbd_sub hz).1 (r₁.body hR1)
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _, _⟩ := hExtCol_props false p hge
        simp only [Bool.false_eq_true, ↓reduceIte] at heq ht hside ht0 hpos hneg
        rw [dec.eq₂ i₁d, Tower.attachingBoundary] at heq
        let out₁ := i₁d.1.2.outletCoordinates (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))
        have hs1 := htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 out₁.1, out₁.2) ∈ U_surf1 ×ˢ ball 0 ρ_tube0 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩)
        have hzx := T6.injective (heq.symm ▸ hs1.2) (hr₂_W hx) hEqx.symm
        rw [heq] at hzx
        rcases hr2_sub_h1 (hzx ▸ hx) with hU1 | ⟨s, hs, hEqs⟩
        · exact hUc0_side i₁ i₁d hi₁_ne.symm _ _ ht hside.le hpos hneg hU1
        · have hs2 := htube1_sub (show (s, (0 : ℂ)) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube0 from
            ⟨hsurf1_sub hs, mem_ball_self hρt0_pos⟩)
          have hpair := e_r1.injOn hs1.1 hs2.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact hEqs.symm)
          have hw0 : (i₁d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
          cases hf : i₁d.1.2
          · have := hpos hf; rw [hw0] at this; simp at this
          · have := hneg hf; rw [hw0] at this; simp at this
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hE
      · have hzx := T6.injective (hUboxA_W (hKbd_sub hz)) (hr₂_W hx) hEqx.symm
        rcases hr2_sub_h1 (hzx ▸ hx) with hU1 | hR1
        · exact Set.disjoint_left.mp (hUc0_pw hi₁_ne) (hKbd_sub hz).1 hU1
        · exact Set.disjoint_left.mp (hUc0_disj i₁d) (hKbd_sub hz).1 (r₁.body hR1)
      · exact (hEcaps_Vext hE).2 (Or.inr (image_mono subset_union_right ⟨x, hx, hEqx⟩))
  -- Step 7: 3-piece partition of `T6.Φ '' r₂.surface.image` (`R2_in ∪ S₁'.thickening ∪ S_B.coreSurface`)!
  have hSB_collar_r2 : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₂.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hfac_lo : 1 ≤ 1 + Λ_c * (1 - ‖u‖) := by rw [hΛ_def]; linarith only [hu_hi]
    have hfac_hi : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by rw [hΛ_def]; linarith only [hu_lo, hδB8]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have hρ4 : ρ_tor < 1 / 4 := by
        have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have h16 : (1 : ℝ) / (16 * Real.pi) ≤ 1 / 32 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hpi2])
        linarith only [hρtor_le, h16]
      nlinarith only [hρ4, hρtor_pos, hfac_hi]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]
      nlinarith only [hρtor_def, hρ_far_lt, hρ0, hfac_hi]
    have hz_le1 : ‖z_u‖ ≤ 1 := by
      rw [hz_norm]; nlinarith only [hρtor_pos, hfac_lo]
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := hr2_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun _ => hz_rem (by rw [hz_norm]; nlinarith only [hρtor_pos, hfac_lo]), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := hSB_col p_u hu_lo
    change S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core hρtor_pos hρtor_le hΛc0 hΛc2 i₁.1.2 (by linarith only [hu_lo, hδB8]) hu_hi
    have htor : S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
            (match i₁.1.2 with
              | .second => extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))
              | .first => torusSwapAB4D (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))))))) := by
      cases hf : i₁.1.2
      · have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - Λ_c * (1 - ‖u‖) := by
          rw [collarLinMap_norm_fst (by simpa using hu_pos)
            (by simpa using show (0 : ℝ) < 1 - Λ_c * (1 - ‖u‖) by rw [hΛ_def]; linarith only [hu_lo, hu_hi, hδB8]),
            euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) =
            S₁.torusMap j (extBasisModel4D false (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) := by
          rw [congrFun (fplus_stageSwapPair_torusMap_swap_first S₁ hf j) _]
          exact S₁.p1bStep3A_swapAB_torusMap_extBasis j true
            (by rw [hcl_n, hΛ_def]; linarith only [hu_lo, hu_hi, hδB8])
            (by rw [hcl_n, hΛ_def]; linarith only [hu_lo, hu_hi, hδB8])
        rw [h1, ← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core hΛc0 hΛc2 (by linarith only [hu_lo, hδB8]) hu_hi, hS1_torEq']
      · rw [congrFun (fplus_stageSwapPair_torusMap_second S₁ hf j) _, hS1_torEq']
    rw [htor]
    exact (congrArg (fun q => T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id q))) hcore).trans
      (by simp [HandleSites.outletChart, rotateNormal_one, z_u, lam_tor])
  obtain ⟨uInv, _, _, huInv_surj, _⟩ :=
    p1bStep3A_polarCollar_homeo_props hρtor_pos hρtor_le hΛc0 hΛc2 hδB0 hδB8
  let δ_band : ℝ := ρ_tor * (1 + Λ_c * (δ_B / 4))
  have hδb_lt_far : δ_band < ε_far := by
    dsimp only [δ_band, ρ_tor]
    nlinarith only [hρ_far_lt, hρ0, hΛc0, hΛc2, hδB0, hδB8]
  let O_band_in : Set r₂.surface.sites.ambientSurface :=
    r₂.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₂.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₂_sites p hp, p.radius_pos]
    exact (r₂.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R2_in_c : Set complexTwoSpace := r₂.surface.parametrization '' (r₂.surface.sites.surface \ O_band_in)
  have hR2in_cpt_c : IsCompact R2_in_c :=
    (r₂.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₂.surface.continuousOn_parametrization.mono sdiff_subset)
  let R2_in : Set M := T6.Φ '' R2_in_c
  have hR2in_cl : IsClosed R2_in :=
    (hR2in_cpt_c.image_of_continuousOn (T6.smooth.continuousOn.mono (by
      rintro _ ⟨x, hx, rfl⟩; exact hr₂_W ⟨x, hx.1, rfl⟩))).isClosed
  have hR2in_disj_tor : Disjoint R2_in (S₁'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S1 : T6.Φ (r₂.surface.parametrization x) ∈ S₁.toThickened.thickening := by
      rw [← hS1'_thick, S₁'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy_tor⟩)
    by_cases hx_far : x ∈ O_band_far
    · rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₂.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [hη₂_sites p hp, p.radius_pos])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt; exact hx_nO ⟨z, ⟨hgt, by linarith⟩, rfl⟩
      have hch := (hr2_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S1
      have hgen_pt : i₁.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₁.1.2 (radialDirection z))
      have hnorm_w : ‖((i₁.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₁.1.2
        · simp only [TorusFactor.signedDistance, id_eq]; exact abs_of_nonneg (by linarith only [hz_le1])
        · simp only [TorusFactor.signedDistance, abs_neg]; exact abs_of_nonneg (by linarith only [hz_le1])
      have hlt_tube : ‖((i₁.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube1 := by rw [hnorm_w]; linarith
      have hle_tor := hS1_torNorm j₀ _ _ hgen_pt (by simpa [hej, HandleSites.generatingCircle] using hy_S1) hlt_tube
      rw [hnorm_w] at hle_tor
      have hgt_tor : ρ_tor < δ_band := by dsimp [δ_band]; nlinarith only [hρtor_pos, hΛc0, hδB0]
      linarith
    · have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r2far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS1_tube hy_S1 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube1_sub ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hr₂_W ⟨x, hx_s, rfl⟩) hz'W hEq'.symm
      exact Set.disjoint_left.mp hSep_r2far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ (hzx ▸ hsub hz')
  have hr2_partition : T6.Φ '' r₂.surface.image ⊆ R2_in ∪ S₁'.toThickened.thickening ∪ S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₂.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [hη₂_sites p hp, p.radius_pos])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      by_cases hz_tor : 1 - ρ_tor ≤ ‖z‖
      · left; right; rw [hS1'_thick, S₁.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus hρtor_pos hρtor_le i₁.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [hS1_torEq', (hr2_band_sub_chart z (by linarith only [hz_lo, hδb_lt_far]) hz_le1).2.2]
        rw [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, hz_eq]; rfl
      · push Not at hz_tor; right
        obtain ⟨hu_lo, hu_hi, hu_eq⟩ := huInv_surj z hz_lo hz_tor
        let u := uInv z
        have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
        have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
        have hu_ne0 : u ≠ 0 := norm_ne_zero_iff.mp hu_ne
        have hcol := (hSB_collar_r2 u hu_lo.le hu_hi.le).2.2
        have hzu : (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_ne])⟩)).val = z := by
          dsimp only [lam_tor, u]; simpa [dite_eq_right (show uInv z ≠ 0 from hu_ne0)] using hu_eq
        rw [hzu] at hcol
        rw [← hcol, S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 8: Build `Z_core := K_colL ∪ T6.Φ '' (r₁.surface.image ∪ (dec.h₁ i₁d).support)` and call `p1bStep3A_exterior_TMinus_coreAvoid` (`a = 3`)!
  let Z_core : Set M := K_colL ∪ T6.Φ '' (r₁.surface.image ∪ (dec.h₁ i₁d).support)
  have hZcore_cl : IsClosed Z_core :=
    hKcolL_cl.union (((r₁.surface.isCompact_image.union (dec.h₁ i₁d).compact_support).image_of_continuousOn
      (T6.smooth.continuousOn.mono (union_subset hr₁_W hh₁d_W))).isClosed)
  let α_ext : ℝ := min (gropeShiftBound 4) α_col_max
  have hαext0 : 0 < α_ext := lt_min (by dsimp [gropeShiftBound]; positivity) hαcol0
  have hαext_gb : α_ext ≤ gropeShiftBound 4 := min_le_left _ _
  have hαext_col : α_ext ≤ α_col_max := min_le_right _ _
  have hαext16 : α_ext ≤ 1 / 16 := hαext_col.trans hαcol16
  let ρ_ext : ℝ := min (Real.sin α_ext / 8) (1 / 32)
  have hρext0 : 0 < ρ_ext := by
    have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
    exact lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num)
  have hZcore_disj_proj : Disjoint Z_core
      (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    have hCol_proj := hKproj_colL S₁ j hρtor_pos (by dsimp [ρ_tor]; linarith)
      (fun z => by rw [hS1_torEq j₀, hej]) hαext0 hαext_col hρext0 (min_le_left _ _)
    have hRdual_split : ∀ y ∈ T6.Φ '' r₂d.surface.image,
        y ∉ S₁.toThickened.thickening ∨
        ∃ z_d : ℂ, 1 - ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
          y = T6.Φ (r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 (p1bStep3_swapFactor i₁.1.2) 1 (z_d, 0))) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxb : x ∈ (dec.h₁ i₁d).support := by rw [dec.eq₂ i₁d]; exact Tower.stage _ (r₂d.body hx)
      rcases hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · left; intro hyS
        have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS1_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube1_sub ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
        have hzx := T6.injective (hh₁d_W hxb) hz'W hEq'.symm
        exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
      · right
        have h1 : 1 - ε_gd / 2 < ‖z_d‖ := by linarith [min_le_left (ε_gd / 2) (min (η₂d / 2) (ρ_tube0 / 2))]
        have h2 : 1 - ρ_tube0 < ‖z_d‖ := by
          linarith [(min_le_right (ε_gd / 2) (min (η₂d / 2) (ρ_tube0 / 2))).trans (min_le_right _ _)]
        have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
        have hz_V : (z_d, (0 : ℂ)) ∈ V_gd := hVgd'_mem (hεgd_thick (Metric.mem_thickening_iff.mpr
          ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
              rw [sub_smul, one_smul, scale_radialDirection z_d]
            rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
            linarith⟩))
        have hEq2 := hVgd_eq (z_d, 0) hz_V
        rw [hOut1_eq i₁d] at hEq2
        exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
    have hKproj_r2d := p1bStep3A_Kproj_disj_r3Dual r₁.surface r₂d.surface T6.injective
      he_eq1 hsurf1_sub htube1_sub i₁.1.1 i₁.1.2 S₁ j hρtor_pos hρtor_le
      (by dsimp [ρ_tor]; linarith) (fun z => by rw [hS1_torEq j₀, hej]) hRdual_split
      hαext0 hαext16 hρext0 (min_le_left _ _)
    have hKproj_info : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        S₁'.torusMap j' (extRadUnitProj (modelLinkingAnnulus4D α_ext ρ_ext z)) ∈ S₁.toThickened.thickening ∧
        ∃ t_w : twoTorus, t_w ∈ puncturedTorus ∧ ∃ w_c : ℂ, ‖w_c‖ = ρ_tor ∧
          S₁'.torusMap j' (extRadUnitProj (modelLinkingAnnulus4D α_ext ρ_ext z)) =
            T6.Φ (r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 t_w, w_c)) := by
      intro z hz1 hz2 hzv
      let u := (euc4ToEuc2Prod z).1
      let v := (euc4ToEuc2Prod z).2
      let θ : Euc2 := ‖u‖⁻¹ • u
      let s : ℝ := 2 * (‖u‖ - 1)
      let φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α_ext + ρ_ext * v 1)
      let ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ_ext * v 0
      have hu_pos : 0 < ‖u‖ := by linarith only [hz1]
      have hθ1 : ‖θ‖ = 1 := by
        dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hw_eq := p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 (min_le_left _ _) hz1 hz2 hzv
      have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
      have hφ_small : |φ_ang| < 1 := by
        have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp only [s]; linarith only [hz1], by dsimp only [s]; linarith only [hz2]⟩
        have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 2 := by
          calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
            _ = |Real.sin α_ext| + ρ_ext * |v 1| := by rw [abs_mul, abs_of_pos hρext0]
            _ ≤ 2 := by
              have hsin1 := Real.abs_sin_le_one α_ext
              have hρle : ρ_ext ≤ 1 / 32 := min_le_right (Real.sin α_ext / 8) (1 / 32)
              nlinarith only [hsin1, hρext0, hρle, hv1, abs_nonneg (v 1)]
        dsimp only [φ_ang]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith only [hs_abs, hsum, abs_nonneg s, abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
      have hφ_pt : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩,
          ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
        change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2
        have hcos : 1 / 2 ≤ Real.cos φ_ang := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := φ_ang)
          have hsq : φ_ang ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg φ_ang, hφ_small]
          linarith only [h1, hsq]
        have hx : (rotAngle2D φ_ang torusAntiE0) 0 ≤ -(1 / 2) := by
          rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]; linarith only [hcos]
        have hd : (1 : ℝ) ≤ ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2 := by
          rw [euc2_norm_sq_expand]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          nlinarith only [hx, sq_nonneg ((rotAngle2D φ_ang torusAntiE0) 1)]
        nlinarith only [hd, sq_nonneg ‖θ - torusBaseE0‖]
      have hw_mpt : torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) ∈
          modelPuncturedTorus4D :=
        ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩),
          ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩), ⟨hφ_pt, trivial⟩, rfl⟩
      cases hf : i₁.1.2
      · have hsw_mpt : p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α_ext ρ_ext z)) ∈
            modelPuncturedTorus4D := by
          rw [← p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]; exact ⟨_, hw_eq ▸ hw_mpt, rfl⟩
        have hEqS := fplus_stageSwapPair_torusMap_inv_first S₁ hf j (extRadUnitProj (modelLinkingAnnulus4D α_ext ρ_ext z))
        refine ⟨by rw [hEqS, S₁.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hsw_mpt, rfl⟩), ?_⟩
        rw [hEqS, hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by rw [hψ1]; norm_num),
          hS1_torEq']
        have hneg0 : |(-(rotAngle2D ψ_ang torusBaseE0)) 0| < 2 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 0)
          rw [norm_neg, hψ1] at this; linarith only [this]
        have hneg1 : |(-(rotAngle2D ψ_ang torusBaseE0)) 1| < 2 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 1)
          rw [norm_neg, hψ1] at this; linarith only [this]
        have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
            (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).1 ∈ puncturedTorus := by
          rcases hsw_mpt with ⟨⟨q, v'⟩, ⟨hq_m, -⟩, hEq_sw⟩
          rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by rw [hψ1]; norm_num)] at hEq_sw
          rw [← hEq_sw]; exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_m v'
        refine ⟨_, hpt_w, _, ?_, rfl⟩
        change ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).2‖ = ρ_tor
        rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hφ1 hθ1 hneg0 hneg1]
        simp only [p1bStep3_normalSign, one_mul]
        change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0))‖ = ρ_tor
        rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, euc2ToComplex_A9.norm_map, norm_neg, hψ1, mul_one]
      · have hEqS := congrFun (fplus_stageSwapPair_torusMap_second S₁ hf j) (extRadUnitProj (modelLinkingAnnulus4D α_ext ρ_ext z))
        refine ⟨by rw [hEqS, S₁.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hw_eq ▸ hw_mpt, rfl⟩), ?_⟩
        rw [hEqS, hw_eq, hS1_torEq']
        have hv0' : |(rotAngle2D ψ_ang torusBaseE0) 0| < 2 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 0)
          rw [hψ1] at this; linarith only [this]
        have hv1' : |(rotAngle2D ψ_ang torusBaseE0) 1| < 2 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 1)
          rw [hψ1] at this; linarith only [this]
        have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
            (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).1 ∈ puncturedTorus := by
          rcases hw_mpt with ⟨⟨q, v'⟩, ⟨hq_m, -⟩, hEq_w⟩
          rw [← hEq_w]; exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_m v'
        refine ⟨_, hpt_w, _, ?_, rfl⟩
        change ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).2‖ = ρ_tor
        rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hθ1 hφ1 hv0' hv1']
        simp only [p1bStep3_normalSign, one_mul]
        change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0)‖ = ρ_tor
        rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, euc2ToComplex_A9.norm_map, hψ1, mul_one]
    have hCol_proj' : Disjoint K_colL
        (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
      change Disjoint K_colL
        ((fplus_stageSwapPair S₁ i₁.1.2).2.torusMap (j.cast (fplus_stageSwapPair_genus S₁ i₁.1.2).symm) ''
          ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
            {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      clear hKproj_colL
      revert hCol_proj hKcolL_disj_CA
      generalize i₁.1.2 = f
      intro _ h; cases f <;> exact h
    have hKproj_r2d' : Disjoint (T6.Φ '' r₂d.surface.image)
        (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
      change Disjoint (T6.Φ '' r₂d.surface.image)
        ((fplus_stageSwapPair S₁ i₁.1.2).2.torusMap (j.cast (fplus_stageSwapPair_genus S₁ i₁.1.2).symm) ''
          ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
            {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      revert hKproj_r2d hRdual_split
      generalize i₁.1.2 = f
      intro _ h; cases f <;> exact h
    refine Disjoint.union_left hCol_proj' ?_
    rw [image_union]
    refine Disjoint.union_left ?_ ?_
    · rw [Set.disjoint_left]
      rintro y ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
      obtain ⟨_, t_w, htw_pt, w_c, hwc_n, hEq_w⟩ := hKproj_info z hz1 hz2 hzv
      have hsrc1 := htube1_sub (show (s, (0 : ℂ)) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube0 from
        ⟨hsurf1_sub hs, mem_ball_self hρt0_pos⟩)
      have hsrc2 := htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 t_w, w_c) ∈ U_surf1 ×ˢ ball 0 ρ_tube0 from
        ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ htw_pt),
          mem_ball_zero_iff.mpr (by rw [hwc_n]; linarith only [hρ_tube0, hρtor_def, hρ0])⟩)
      have hch := T6.injective hsrc2.2 hsrc1.2 (hEq_w.symm.trans hEq)
      have hpair := e_r1.injOn hsrc2.1 hsrc1.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact hch)
      have hw0 : w_c = 0 := congrArg Prod.snd hpair
      rw [hw0, norm_zero] at hwc_n; linarith only [hwc_n, hρtor_pos]
    · rw [Set.disjoint_left]
      rintro y ⟨x, hx, rfl⟩ ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
      obtain ⟨hyS, _⟩ := hKproj_info z hz1 hz2 hzv
      rcases hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, rfl⟩
      · have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith only [hρ_hdin_lt, hρ0])))
        rcases hS1_tube (hEq ▸ hyS) with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube1_sub ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρ_tube0, hρ0])⟩).2
        have hzx := T6.injective (hh₁d_W hx) hz'W hEq'.symm
        exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
      · have hzd_pd : z_d ∈ r₂d.surface.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr hhi, r₂d.surface.sites.mem_puncturedPlane_iff.mpr fun q hq => ?_⟩
          exact q.not_mem_openDisk_iff.mp fun hmem => by
            rcases q.openDisk_subset_closedDisk hmem with ⟨u, hu, rfl⟩
            have h1 : ‖q.parametrize u‖ ≤ ‖q.center‖ + 2 * q.radius := by
              calc ‖q.center + q.radius • u‖ ≤ ‖q.center‖ + ‖q.radius • u‖ := norm_add_le _ _
                _ = ‖q.center‖ + q.radius * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg q.radius_pos.le]
                _ ≤ ‖q.center‖ + 2 * q.radius := by nlinarith only [mem_closedUnitDisk_iff.mp hu, q.radius_pos]
            have hδ_le : δ_sp ≤ η₂d / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith only [hη₂d_sites q hq, h1, hδ_le, hlo, hη₂d_pos]
        have hmem_rd : (dec.h₁ i₁d).attachingBoundary.chart (z_d, 0) ∈ r₂d.surface.image := by
          rw [dec.eq₂ i₁d, Tower.attachingBoundary]
          exact ⟨r₂d.surface.sites.planeInclusion z_d, r₂d.surface.sites.plane_mem_surface hzd_pd, rfl⟩
        exact Set.disjoint_left.mp hKproj_r2d' ⟨_, hmem_rd, rfl⟩
          ⟨_, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
  have hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 4)
      (hρs : ρ_ext ≤ |Real.sin β| / 8),
      have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
      Disjoint ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier Z_core := by
    intro c hc0 hc β hβ0 hβ hρs hρ32
    obtain ⟨hrot_h1d, hrot_sub⟩ := hGA_rot_avoid hc0 hc hβ0 hβ hρext0 hρs
    have hrot_GA : ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier ⊆ G_A.carrier :=
      hrot_sub.trans (union_subset_union (hGA_cut hc0 hc).2 Subset.rfl)
    refine Disjoint.union_right
      (hGA_disj_KoutA.mono hrot_GA (subset_union_right.trans subset_union_left)) ?_
    rw [image_union]
    refine Disjoint.union_right ?_ hrot_h1d
    rw [Set.disjoint_left]; intro y hy ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    rcases hrot_GA hy with hb | hc'
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · have hzx := T6.injective (hUboxA_W (hKbd_sub hz)) (hr₁_W ⟨s, hs, rfl⟩) hEq_s.symm
        exact Set.disjoint_left.mp (hUc0_disj i₁d) (hKbd_sub hz).1 (r₁.body (hzx ▸ ⟨s, hs, rfl⟩))
      · obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _, _⟩ := hExtCol_props false p hge
        simp only [Bool.false_eq_true, ↓reduceIte] at heq ht ht0 hpos hneg
        rw [dec.eq₂ i₁d, Tower.attachingBoundary] at heq
        let out₁ := i₁d.1.2.outletCoordinates (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))
        have hs1 := htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 out₁.1, out₁.2) ∈ U_surf1 ×ˢ ball 0 ρ_tube0 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩)
        have hs2 := htube1_sub (show (s, (0 : ℂ)) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube0 from
          ⟨hsurf1_sub hs, mem_ball_self hρt0_pos⟩)
        have h1 := T6.injective (heq.symm ▸ hs1.2) hs2.2 hEq_s.symm
        rw [heq] at h1
        have h2 := e_r1.injOn hs1.1 hs2.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact h1)
        have hw0 : (i₁d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd h2
        cases hf : i₁d.1.2
        · have := hpos hf; rw [hw0] at this; simp at this
        · have := hneg hf; rw [hw0] at this; simp at this
    · rcases hGA_caps hc' with ⟨z, hz, rfl⟩ | hE
      · have hzx := T6.injective (hUboxA_W (hKbd_sub hz)) (hr₁_W ⟨s, hs, rfl⟩) hEq_s.symm
        exact Set.disjoint_left.mp (hUc0_disj i₁d) (hKbd_sub hz).1 (r₁.body (hzx ▸ ⟨s, hs, rfl⟩))
      · exact Set.disjoint_left.mp hEcaps_disj_r1 hE ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
  let V_amb : Set M := (T6.Φ '' T6.W) \ (G_A.capsCarrier ∪ R2_in)
  have hVamb_o : IsOpen V_amb :=
    T6.openV.sdiff ((SmoothModelGrope4D.isCompact_capsCarrier G_A).isClosed.union hR2in_cl)
  have hVamb_tor : S₁'.torusMap j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ S₁'.toThickened.thickening := by rw [S₁'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)
    refine ⟨hS1_W (hS1'_thick ▸ hS), ?_⟩
    rintro (hGA | hR2)
    · exact Set.disjoint_left.mp hGA_caps_disj_S1 hGA hS
    · exact Set.disjoint_left.mp hR2in_disj_tor hR2 hy
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext, hε0, _, _, hδB'0, hδB'4, hεΛ,
      hText_body_sub, hText_caps_sub, _, hText_body_Z, hText_caps_Z,
      hText_disj_S1, hText_disj_SB, hText_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid (a := 3) S₁' j' G_A S_B
      hδA0 hδA8 hΛc0 hΛc2 hδB0 hδB8 hΛc0 hΛc2 hGA_col hSB_col
      hGA_inter_S1 hSB_inter_S1 hGA_disj_SB hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 hαext_gb hρext0 (min_le_left _ _)
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (fplus_step0_grope_openCaps_subset_caps G_A ho)))
      A_avoid hA_cl hS1'_tor_nA Z_core hZcore_cl hZcore_disj_proj hZcore_rot_disj
  -- Step 9: Assemble inputs and invoke compiled `routeB_step0_package_dualSphere` (`RouteB_04C1`)!
  have hU_in_Room0 : T6.Φ '' T6.W ⊆ Room0 := fun _ hx =>
    p1bStep3_mixedChain_mono (Nat.zero_le 1) (by omega)
      (p1bStep3_mixedChain_of_mem_H5U T6 (T6.image_sub hx))
  have hFor_sub_A : Z_forBase ⊆ A_avoid :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hBase_cov : T6.baseCarrier ⊆ A_avoid ∪ Z_core ∪ T6.Φ '' r₂.surface.image := by
    intro y hy
    rcases hBase_cover hy with ((hRest | hColL) | hR1h1d) | hr2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hRest))))
    · exact Or.inl (Or.inr (Or.inl hColL))
    · exact Or.inl (Or.inr (Or.inr hR1h1d))
    · exact Or.inr hr2
  have hText_car_clean : T_ext.carrier ⊆ (Room0 \ OG.obstacleWExt) \ (T6.baseCarrier ∪ Z_forBase) := by
    rintro y (hb | hc)
    · have hRoom : y ∈ Room0 \ OG.obstacleWExt := by
        have hW : y ∈ T6.Φ '' T6.W := by
          rcases hText_body_sub hb with hGA | ⟨hV, _⟩
          · exact hGA_W hGA
          · exact hV.1
        exact ⟨hU_in_Room0 hW, Set.disjoint_left.mp hW_obs hW⟩
      refine ⟨hRoom, fun hbad => ?_⟩
      rcases hbad with hbase | hfor
      · rcases hBase_cover hbase with ((hRest | hColL) | hR1h1d) | hR2
        · rcases hText_body_sub hb with hGA | ⟨_, hnot⟩
          · exact Set.disjoint_left.mp hGA_disj_KoutA (Or.inl hGA) (Or.inl (Or.inl hRest))
          · exact hnot (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hRest)))))
        · exact Set.disjoint_left.mp hText_body_Z hb (Or.inl hColL)
        · exact Set.disjoint_left.mp hText_body_Z hb (Or.inr hR1h1d)
        · rcases hr2_partition hR2 with (hR2in | hS1m) | hSBm
          · rcases hText_body_sub hb with hGA | ⟨hV, _⟩
            · exact Set.disjoint_left.mp hGA_car_disj_r2 (Or.inl hGA) hR2
            · exact hV.2 (Or.inr hR2in)
          · exact Set.disjoint_left.mp hText_disj_S1 hb hS1m
          · exact Set.disjoint_left.mp hText_disj_SB hb (S_B.toThickened.coreSurface_subset hSBm)
      · rcases hText_body_sub hb with hGA | ⟨_, hnot⟩
        · exact Set.disjoint_left.mp hGA_disj_KoutA (Or.inl hGA) (Or.inr hfor)
        · exact hnot (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hfor)))))
    · have hGA := hText_caps_sub hc
      have hRoom : y ∈ Room0 \ OG.obstacleWExt := by
        rcases hGA_caps hGA with ⟨z, hz, rfl⟩ | hE
        · have hW : T6.Φ z ∈ T6.Φ '' T6.W := ⟨z, hUboxA_W (hKbd_sub hz), rfl⟩
          exact ⟨hU_in_Room0 hW, Set.disjoint_left.mp hW_obs hW⟩
        · exact ⟨(hEcaps_Vext hE).1, fun hObs => (hEcaps_Vext hE).2 (Or.inl (Or.inl (Or.inl (Or.inl hObs))))⟩
      refine ⟨hRoom, fun hbad => ?_⟩
      rcases hbad with hbase | hfor
      · rcases hBase_cover hbase with ((hRest | hColL) | hR1h1d) | hR2
        · exact Set.disjoint_left.mp hGA_disj_KoutA (Or.inr hGA) (Or.inl (Or.inl hRest))
        · exact Set.disjoint_left.mp hText_caps_Z hc (Or.inl hColL)
        · exact Set.disjoint_left.mp hText_caps_Z hc (Or.inr hR1h1d)
        · exact Set.disjoint_left.mp hGA_car_disj_r2 (Or.inr hGA) hR2
      · exact Set.disjoint_left.mp hGA_disj_KoutA (Or.inr hGA) (Or.inr hfor)
  have hbext_clean : Set.range b_ext.map ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core ∪ T6.Φ '' r₂.surface.image) := by
    intro y hy
    have hD : y ∈ Set.range D_ext.disc.framing := (hText_inter_D ▸ hy).2
    have hT : y ∈ T_ext.bodyCarrier := SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext hy
    have hsubD := hDext_sub hD
    refine ⟨hsubD.1.1, fun hbad => ?_⟩
    rcases hbad with (hA | hZ) | hR2
    · exact hsubD.2 (Or.inl (Or.inr hA))
    · exact Set.disjoint_left.mp hDext_Z hD hZ
    · exact (hText_car_clean (Or.inl hT)).2 (Or.inl
        ((image_mono (r₂.body.trans ((fplus_dec_r2_sub_h1 dec i₁).trans
          (fplus_dec_h1_sub_tower dec i₁)))).trans
          ((image_mono subset_union_left).trans subset_union_left) hR2))
  have hDext_inj : Function.Injective D_ext.disc.framing := fun p₁ p₂ h => hDext_injOn (mem_univ _) (mem_univ _) h
  have hDext_sub_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core) := fun y hy => by
    have hsub := hDext_sub hy
    exact ⟨hsub.1.1, fun h => h.elim (fun hA => hsub.2 (Or.inl (Or.inr hA))) (Set.disjoint_left.mp hDext_Z hy)⟩
  have hText_openCaps_disj_D : Disjoint T_ext.openCapsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ ho hD =>
      (hDext_sub hD).1.2 (Or.inl (hText_caps_sub (fplus_step0_grope_openCaps_subset_caps T_ext ho)))
  have hSB_collar_pkg : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ < 1 →
      let lam := 2 * Real.pi * ρ_tor
      let hu_ne : ‖u‖ ≠ 0 := by linarith only [hu_lo, hδB8]
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hu_lo, hδB8]),
          inv_mul_cancel₀ hu_ne]
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₂.surface.sites.puncturedDisk ∧
      z_u ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core) := by
    intro u hu_lo hu_hi lam hu_ne hdir z_u
    obtain ⟨hz_pd, hz_rem2_fn, hcol⟩ := hSB_collar_r2 u hu_lo hu_hi.le
    have hz_rem2 := hz_rem2_fn hu_hi
    have hz_rem34 : z_u ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
      refine ⟨hz_rem2.1, ?_⟩
      rw [r₂.surface.sites.remainingPlane_iff]
      intro p hp hm
      exact r₂.surface.sites.remainingPlane_iff.mp hz_rem2.2 p hp
        (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
    have hfac_lo : 1 ≤ 1 + Λ_c * (1 - ‖u‖) := by rw [hΛ_def]; linarith only [hu_hi]
    have hfac_hi : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by rw [hΛ_def]; linarith only [hu_lo, hδB8]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have hρ4 : ρ_tor < 1 / 4 := by
        have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have h16 : (1 : ℝ) / (16 * Real.pi) ≤ 1 / 32 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hpi2])
        linarith only [hρtor_le, h16]
      nlinarith only [hρ4, hρtor_pos, hfac_hi]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]; nlinarith only [hρtor_def, hρ_far_lt, hρ0, hfac_hi]
    have hz_lt1 : ‖z_u‖ < 1 := by rw [hz_norm]; nlinarith only [hρtor_pos, hfac_lo]
    have hpt_W : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) ∈ T6.W :=
      hr₂_W ⟨r₂.surface.sites.planeInclusion z_u, r₂.surface.sites.plane_mem_surface hz_pd, rfl⟩
    refine ⟨hz_pd, hz_rem34, hcol, ?_⟩
    rw [hcol]
    refine ⟨⟨_, hpt_W, rfl⟩, fun hbad => ?_⟩
    rcases hbad with hA | hZ
    · have hch := (hr2_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
      rw [hch, HandleSites.outletChart_base] at hA
      have hwn : ‖((i₁.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ 2 * ρ_nA := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |i₁.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
          cases i₁.1.2
          · simp only [TorusFactor.signedDistance, id_eq]; exact abs_of_nonneg (by linarith only [hz_lt1])
          · simp only [TorusFactor.signedDistance, abs_neg]; exact abs_of_nonneg (by linarith only [hz_lt1])
        rw [this, hz_norm]; nlinarith only [hρ_nA, hρ0, hρtor_def, hfac_hi]
      exact (hρnA_sub ⟨(r₁.surface.sites.generatingCircle i₁.1.1.1 i₁.1.2 (radialDirection z_u), _),
        ⟨⟨i₁.1.2.coordinateCircle (radialDirection z_u),
          axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩).2 hA
    · have hint : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) ∈ (dec.h₁ i₁).interiorSupport := by
        refine ⟨fplus_dec_r2_sub_h1 dec i₁ (r₂.body ⟨_, r₂.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hb => ?_⟩
        rw [dec.eq₂ i₁, Tower.attachingBoundary] at hb
        rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hpl : r₂.surface.parametrization (r₂.surface.sites.planeInclusion w.1) =
            r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) := by
          have h0 : r₂.surface.chart (r₂.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
        have heq_p := r₂.surface.embeddingOn_parametrization.injOn
          (r₂.surface.sites.plane_mem_surface (hr2_band_sub_chart w.1 (by linarith only [hw1, hεfar_pos]) hw1.le).1)
          (r₂.surface.sites.plane_mem_surface hz_pd) hpl
        have heq_z := r₂.surface.sites.diffeoOn_planeInclusion.injOn
          (r₂.surface.sites.puncturedDisk_subset_chart (hr2_band_sub_chart w.1 (by linarith only [hw1, hεfar_pos]) hw1.le).1)
          (r₂.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
        have hz_eq_w : w.1 = z_u := heq_z
        rw [← hz_eq_w, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
      rcases hZ with hCL | ⟨x, hx, hEq⟩
      · exact Set.disjoint_left.mp hKcolL_disj_h1 hCL ⟨_, (dec.h₁ i₁).nostrict hint, rfl⟩
      · rcases hx with hr1 | hh1d
        · have hzx := T6.injective (hr₁_W hr1) hpt_W hEq
          exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hint (hzx ▸ r₁.body hr1)
        · have hzx := T6.injective (hh₁d_W hh1d) hpt_W hEq
          exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hi₁_ne.symm) hint (hzx ▸ hh1d)
  have hSB_base_iff : ∀ u v : Euc2, 1 - δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      S_B.baseMap (euc2ProdToEuc4 (u, v)) ∈ T6.Φ '' r₂.surface.image → v = 0 := by
    intro u v hu_lo hu_hi hv_le hmem
    let p_uv : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
    have hsb := hSB_col_raw p_uv (by dsimp only [δ_B] at hu_lo; linarith only [hu_lo])
    change S_B.baseMap (euc2ProdToEuc4 (u, v)) = _ at hsb
    rw [hsb] at hmem
    let q := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (euc2ProdToEuc4 (u, v)))
    have hu_lo_η : 1 - η_c / 8 ≤ ‖u‖ := by
      dsimp only [δ_B] at hu_lo; linarith only [hu_lo, hηcolB_le, hδc_η, hηc0]
    have hpr := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_4]) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsgn_s i₁.1.2 (z := TW_n (euc2ProdToEuc4 (u, v)))
      (by rw [hTWn_norm, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_lo_η)
      (by rw [hTWn_norm, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_hi.le)
      (by rw [hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le)
    have hq_pd : q.1 ∈ r₂.surface.sites.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr hpr.2.2.2.2.1, r₂.surface.sites.mem_puncturedPlane_iff.mpr fun p hp => ?_⟩
      exact p.not_mem_openDisk_iff.mp fun hm => by
        rcases p.openDisk_subset_closedDisk hm with ⟨w, hw, hEq⟩
        have h1 : ‖q.1‖ ≤ ‖p.center‖ + 2 * p.radius := by
          rw [← hEq]; calc ‖p.center + p.radius • w‖ ≤ ‖p.center‖ + ‖p.radius • w‖ := norm_add_le _ _
            _ = ‖p.center‖ + p.radius * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le]
            _ ≤ ‖p.center‖ + 2 * p.radius := by nlinarith only [mem_closedUnitDisk_iff.mp hw, p.radius_pos]
        linarith only [hη₂_sites p hp, h1, hpr.2.2.2.2.2.1, hηc_η2, hρ_far_lt, hεfar_η2, hρtor_def, hρ0]
    rcases hmem with ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    have hsrc1 := htube2_sub (show (r₂.surface.sites.planeInclusion q.1, q.2) ∈ U_surf2 ×ˢ ball 0 ρ_tube2 from
      ⟨hsurf2_sub (r₂.surface.sites.plane_mem_surface hq_pd),
        mem_ball_zero_iff.mpr (by linarith only [hpr.2.2.2.2.2.2.1, hρ_tube2, hρtor_def, hρ0])⟩)
    have hsrc2 := htube2_sub (show (s, (0 : ℂ)) ∈ U_surf2 ×ˢ ball (0 : ℂ) ρ_tube2 from
      ⟨hsurf2_sub hs, mem_ball_self hρt2_pos⟩)
    have hq_ch : r₂.surface.attachingBoundary.chart q =
        r₂.surface.chart (r₂.surface.sites.planeInclusion q.1, q.2) := rfl
    have hxx := T6.injective (hr₂_W ⟨s, hs, rfl⟩) (hq_ch ▸ hsrc1.2) hEq
    have hq2 : q.2 = 0 := ((Prod.mk.inj (e_r2.injOn hsrc2.1 hsrc1.1
      (by rw [congrFun he_eq2, congrFun he_eq2]; exact hxx.trans hq_ch))).2).symm
    have hre0 : q.2.re = 0 := by rw [hq2]; rfl
    have him0 : q.2.im = 0 := by rw [hq2]; rfl
    rw [fplus_step0_extPolarCollarMap_re, hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4] at hre0
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hre0).resolve_left (by positivity)
    have hv1_bd : |(euc4ToEuc2Prod (TW_n (euc2ProdToEuc4 (u, v)))).2 1| ≤ 3 / 2 := by
      rw [hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le).trans (by norm_num)
    have hv1 : v 1 = 0 := by
      have h := (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hηc0 hδc0 hρtor_pos hΛc0 hΛc2 hsgn_s
        (by rw [hTWn_norm, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu_hi]) hv1_bd).mp him0
      rwa [hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4] at h
    ext i; fin_cases i <;> simp [hv0, hv1]
  have hDext_hit :
      let u_c := extMeridHitPt ε_ext Λ_c ρ_ext 0
      D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∧
      (∀ x : ClosedD2, D_ext.disc.core x ∈ T6.Φ '' r₂.surface.image → (x : Euc2) = 0) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D_ext.disc)
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_c := by
    have hraw := hDext_hits 0 (by norm_num)
    have hv0_eq : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc2) = 0 := by ext i; fin_cases i <;> simp
    have h0_sub : (⟨WithLp.toLp 2 ![(0 : ℝ), 0], mem_closedBall_zero_iff.mpr (by rw [hv0_eq, norm_zero]; exact zero_le_one)⟩ : ClosedD2) =
        ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv0_eq
    have hhit0 : D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext 0, 0)) := by
      have h1 := hraw.2.2.1; rwa [h0_sub] at h1
    refine ⟨hhit0, fun w hw => ?_, ?_⟩
    · have hD_mem : D_ext.disc.core w ∈ Set.range D_ext.disc.framing := D_ext.disc.range_core_subset (mem_range_self w)
      have hSB_mem : D_ext.disc.core w ∈ S_B.toThickened.coreSurface := by
        rcases hr2_partition hw with (hR2 | hS1) | hSB
        · exact ((hDext_sub hD_mem).1.2 (Or.inr hR2)).elim
        · exact ((hDext_sub hD_mem).2 (Or.inl (Or.inl hS1))).elim
        · exact hSB
      have hHit := hraw.2.2.2.1 w (D_ext.disc.core w) hSB_mem (congrArg D_ext.disc.framing (Prod.ext rfl h0_sub))
      exact congrArg Subtype.val hHit.1
    · intro hEq
      have hEv : discCoreMap4D D_ext.disc =ᶠ[𝓝 (0 : Euc2)]
          fun x : Euc2 => S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![(0 : ℝ), 0])))) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
        let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
        rw [discCoreMap4D_eq_core D_ext.disc xC,
          show D_ext.disc.core xC = D_ext.disc.framing (xC, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
          hDext_formula, hv0_eq]; rfl
      have hspan := hraw.2.2.2.2 (hEv.self_of_nhds.symm.trans hEq)
      have hch : (chartAt Euc4 (discCoreMap4D D_ext.disc 0) ∘ discCoreMap4D D_ext.disc) =ᶠ[𝓝 (0 : Euc2)]
          (chartAt Euc4 (discCoreMap4D D_ext.disc 0) ∘
            fun x : Euc2 => S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
              (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![(0 : ℝ), 0]))))) :=
        hEv.fun_comp _
      change LinearMap.range _ ⊔ LinearMap.range _ = ⊤
      rw [hch.fderiv_eq, hEv.self_of_nhds]
      exact hspan
  obtain ⟨S, hS_room, hS_for, hS_mvf⟩ :=
    routeB_step0_package_dualSphere T6 dec i₁ hA_cl hZcore_cl hZfor_cl hRoom0_o
      hFor_sub_A hU_in_Room0 hBase_cov S_B
      hρtor_pos hρtor_le hΛc0 hΛc2 hδB0 hδB8 hδB'0 hδB'4 hε0 hεΛ
      hSB_collar_pkg hSB_base_iff T_ext D_ext
      hDext_inj hDext_sub_clean hText_inter_D hText_openCaps_disj_D hText_car_clean hbext_clean hDext_hit
  have hS_for_out : ∀ l, k ≠ l → Disjoint S.closedCarrier (C1.T6 l).baseCarrier := fun l hne =>
    hS_for.mono_right (subset_iUnion (fun a : {a : OG.κ // a ≠ k} => (C1.T6 a.1).baseCarrier) ⟨l, hne.symm⟩)
  have hS_cap7_out : ∀ l t, Disjoint S.mvfClosedCarrier (range (S0.cap7_gp l t).disc.disc.core) := fun l t =>
    hS_mvf.mono_right ((subset_iUnion (fun a : Σ l' : OG.κ, (C1.T6 l').tower.Terminal =>
      range (S0.cap7_gp a.1 a.2).disc.disc.core) ⟨l, t⟩).trans (subset_union_right.trans subset_union_left))
  have hS_h2_out : ∀ i₁' i₂, Disjoint S.mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support) := fun i₁' i₂ =>
    hS_mvf.mono_right ((subset_iUnion₂ (s := fun j₁ j₂ => T6.Φ '' (dec.h₂ j₁ j₂).support) i₁' i₂).trans subset_union_right)
  refine ⟨S, hS_for_out, hS_cap7_out, hS_h2_out, fun x hx => hS_room hx, fun l j₁ i₂ _ => ?_⟩
  by_cases hkl : k = l
  · subst hkl
    have hh2_base : (C1.T6 k).Φ '' ((S0.dec k).h₂ j₁ i₂).support ⊆ (C1.T6 k).baseCarrier :=
      (image_mono ((fplus_dec_h2_sub_h1 dec j₁ i₂).trans
        (fplus_dec_h1_sub_tower dec j₁))).trans
        ((image_mono subset_union_left).trans subset_union_left)
    refine Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left
          ((S.Δ_clV_disj_base.mono_left subset_union_left).mono_right hh2_base)
          ((hS_h2_out j₁ i₂).mono_left (subset_union_left.trans subset_union_left)))
        ((hS_h2_out j₁ i₂).mono_left (subset_union_right.trans subset_union_left)))
      ((hS_h2_out j₁ i₂).mono_left subset_union_right)
  · have hh2_base : (C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support ⊆ (C1.T6 l).baseCarrier :=
      (image_mono ((fplus_dec_h2_sub_h1 (S0.dec l) j₁ i₂).trans
        (fplus_dec_h1_sub_tower (S0.dec l) j₁))).trans
        ((image_mono subset_union_left).trans subset_union_left)
    exact (hS_for_out l hkl).mono_right hh2_base

/-! ## Section 3 — Unconditional Closure of `P1BStep3Prop181_Step0_PrecontractDuals` -/

/-- **Unconditional Closure of BKKPR Prop. 18.1 Step 0 (`fplus_prop181_step0_precontractDuals_uncond`)**:
Proves literal `P1BStep3Prop181_Step0_PrecontractDuals` unconditionally for every problem instance! -/
theorem fplus_prop181_step0_precontractDuals_uncond :
    P1BStep3Prop181_Step0_PrecontractDuals := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0
  choose S_raw hSraw_for hSraw_MVF_cap7 hSraw_MVF_h2 hSraw_mixed hSraw_disj_minus using
    fun k (i₁ : (S0.dec k).r₁.Outlet) => fplus_step0_build_stage2_dualSphere C1 hCol S0 k i₁
  exact routeB_prop181_step0_of_Sraw C1 hCol S0 S_raw
    hSraw_for hSraw_MVF_cap7 hSraw_MVF_h2 hSraw_mixed hSraw_disj_minus

end Prop181Step0Closure

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_step0_build_stage2_dualSphere
#print axioms Poincare4DModern.Core.fplus_prop181_step0_precontractDuals_uncond
