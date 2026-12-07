import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P2Slide_01_GlobalPushAndCollar4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_27_RichCoreToFrameClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_34_NormalFitAllRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_27_PushDownExactAnnuli4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_29_RichLocalityBudget4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_53_BufferedRooms4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — Rich Push-Slide Bridge 2 (`P2Slide_02`)
(`OAI_SwarmP1BDirect_Step3_P2Slide_02_CutPushClear4D`)

Modular two-stage cut → push/slide → core-to-frame clearance pipeline:
1. **`P2SlidePushedInnerData`** & **`p2Slide_02_build_pushedInner`**:
   - Fresh protected unembedding `C₀` avoiding `Z_rest ∪ Z_ext ∪ Z_Sclean` (`CdxS2P2_13/16`),
   - Outer-annulus cut + static protection `Z_cut` (`CdxUltra3A_42`),
   - Buffered precompact handle rooms `U_in, R` (`CdxUltra3A_53`) + normal fit `I_fit` (`CdxS2P2_34`),
   - Global pristine-room push-down & slide directly onto `P1.F_patch` (`P2Slide_01`).
2. **`P2SlideClearedInnerData`** & **`p2Slide_02_build_clearedInner`**:
   - Core-to-frame strict inner-patch clearance (`CdxS2P2_27`) producing `a_rad` and `I_cl`
     ready for `CdxS2P2_28` radial inner-cap gluing.

Zero banned tokens, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

section CutPushClear

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- Helper: every point of `range (P1.F_patch h).core` lies on the Stage-3 surface `r₃ h`. -/
theorem p2Slide_Fpatch_core_mem_r3
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) (u : ClosedD2) :
    (P1.F_patch h).core u ∈
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  rw [(P1.hz_props h u).2]
  have hz := (P1.hz_props h u).1
  have hsrc : P1.z_patch h u ∈ S.sites.planeChartSource :=
    fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2)
  exact mem_image_of_mem _ (mem_image_of_mem _
    ((S.sites.planeInclusion_mem_surface_iff hsrc).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))

/-- Post-push-slide inner cap family packaged cleanly before core-to-frame thinning. -/
structure P2SlidePushedInnerData
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁) where
  b₀ : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt
  C₀ : ∀ a, SmoothCap4D (b₀ a)
  sc₀ : CdxUltra3APlusTerm P1 → ℝ
  rs₀ : CdxUltra3APlusTerm P1 → ℝ
  hsc₀ : ∀ a, 0 < sc₀ a ∧ sc₀ a ≤ 1 / 32
  hrs₀ : ∀ a, 1 / 2 ≤ rs₀ a ∧ rs₀ a < 1
  hC₀inj : ∀ a, Injective (C₀ a).disc.framing
  hC₀pw : Pairwise fun a c => Disjoint (range (C₀ a).disc.framing) (range (C₀ c).disc.framing)
  hC₀S : ∀ a l i, Disjoint (range (C₀ a).disc.framing) (S_clean l i).closedCarrier
  hC₀UA1 : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁),
    Disjoint (range (C₀ a).disc.framing) (closure (P1.U_A1 h))
  hC₀D3 : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁),
    Disjoint (range (C₀ a).disc.framing) (range (P1.D_pos3 h).disc.core)
  hC₀mix : ∀ a x, x ∈ range (C₀ a).disc.framing →
    P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  hC₀ann : ∀ a (p : StandardHandle), rs₀ a ≤ ‖(p.1 : Euc2)‖ →
    (C₀ a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
      (euc2ProdToEuc4 (p.1.1, sc₀ a • p.2.1))
  b_fit : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt
  I_post : ∀ a, SmoothCap4D (b_fit a)
  κ_fit : CdxUltra3APlusTerm P1 → ℝ
  s_ann : CdxUltra3APlusTerm P1 → ℝ
  hκ_fit : ∀ a, 0 < κ_fit a ∧ κ_fit a ≤ 1
  hs_ann : ∀ a, 1 / 2 ≤ s_ann a ∧ s_ann a < 1
  hIinj : ∀ a, Injective (I_post a).disc.framing
  hIpw : Pairwise fun a c => Disjoint (range (I_post a).disc.framing) (range (I_post c).disc.framing)
  hIlf : LocallyFinite fun a => range (I_post a).disc.framing
  hImix : ∀ a x, x ∈ range (I_post a).disc.framing →
    P1BStep3MixedChain r ε 3 4 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  hIS : ∀ a l i, Disjoint (range (I_post a).disc.framing) (S_clean l i).closedCarrier
  hIUA1 : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁),
    Disjoint (range (I_post a).disc.framing) (closure (P1.U_A1 h))
  hID3 : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁),
    Disjoint (range (I_post a).disc.framing) (range (P1.D_pos3 h).disc.core)
  hIann : ∀ a (p : StandardHandle), s_ann a ≤ ‖(p.1 : Euc2)‖ →
    (I_post a).disc.framing p = (C₀ a).disc.extMap
      (euc2ProdToEuc4 (((rs₀ a + 1) / 2) • p.1.1, κ_fit a • p.2.1))
  hIown : ∀ a, Disjoint ((I_post a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ s_ann a})
    ((C₀ a).disc.core '' {u : ClosedD2 | (rs₀ a + 1) / 2 ≤ ‖u.1‖})
  hIother : ∀ a c, a ≠ c → Disjoint (range (I_post a).disc.framing)
    ((C₀ c).disc.core '' {u : ClosedD2 | (rs₀ c + 1) / 2 ≤ ‖u.1‖})
  hIcoreB : ∀ a, range (I_post a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
    ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.F_patch h).core
  hIint : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) (u : ClosedD2),
    (P1.F_patch h).core u ∈ ⋃ a, range (I_post a).disc.core → ‖u.1‖ < 1
  hIfinR3 : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a,
    {u : ClosedD2 | (I_post a).disc.core u ∈
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image}.Finite
  hIhits : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a (x : ClosedD2),
    (I_post a).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
      ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = (I_post a).disc.core x
  hItr : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
    IsManifoldTransverseAt 4 (discCoreMap4D (I_post a).disc)
      (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u

set_option maxHeartbeats 1800000 in
/-- Stage A: Unembed, cut, fit into buffered rooms, and run global push-slide onto `P1.F_patch`. -/
theorem p2Slide_02_build_pushedInner
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hSfor : ∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier)
    (hScap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    Nonempty (P2SlidePushedInnerData P1 S_clean) := by
  classical
  let A := CdxUltra3APlusTerm P1
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let Z_rest : Set M := ⋃ k, cdxS2P2_rich_baseRest P1 k
  obtain ⟨hZrest_cl, hCap_Zrest, _, hBase_cov⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  let Z_ext : Set M := ⋃ h : H, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core
  obtain ⟨hZext_cl, hCap_Zext⟩ := cdxS2P2_rich_protection P1
  obtain ⟨b₀, C₀, sc₀, rs₀, hsc₀, hrs₀, hC₀inj, hC₀pw, hC₀lf, hC₀extra, hC₀S, _hB₀for,
      hC₀mix, _hb₀eq, hC₀ann⟩ :=
    cdxS2P2_rich_embedded_caps_avoid P1 S_clean hScap hSmix (Z_rest ∪ Z_ext)
      (hZrest_cl.union hZext_cl) (fun k t => (hCap_Zrest k t).union_right (hCap_Zext k t))
  have hC₀_Zrest (a : A) : Disjoint (range (C₀ a).disc.framing) Z_rest :=
    (hC₀extra a).mono_right subset_union_left
  have hC₀_UA1 (a : A) (h : H) : Disjoint (range (C₀ a).disc.framing) (closure (P1.U_A1 h)) :=
    (hC₀extra a).mono_right
      ((subset_union_left.trans (subset_iUnion (fun q : H =>
        closure (P1.U_A1 q) ∪ range (P1.D_pos3 q).disc.core) h)).trans subset_union_right)
  have hC₀_D3 (a : A) (h : H) : Disjoint (range (C₀ a).disc.framing) (range (P1.D_pos3 h).disc.core) :=
    (hC₀extra a).mono_right
      ((subset_union_right.trans (subset_iUnion (fun q : H =>
        closure (P1.U_A1 q) ∪ range (P1.D_pos3 q).disc.core) h)).trans subset_union_right)
  obtain ⟨bᵢ₀, I₀, ρ₀, O, hρ₀, hI₀ext, hI₀sub, hI₀inj, _hI₀pw, hOo, hBO, hOlf, _hOc, hOdisj,
      hZcut_cl, hZcut_act, hZcut_reg⟩ :=
    cdxUltra3A_richCutProtect_props P1 C₀ rs₀ hCol S_clean hSfor hSmix sc₀ hrs₀
      hC₀ann hC₀inj hC₀pw hC₀mix
  let Z_cut : Set M := cdxUltra3A_richCutProtect P1 C₀ rs₀ S_clean O
  let ZO : Set M := ⋃ a : A, closure (O a)
  have hZO_cl : IsClosed ZO := hOlf.isClosed_iUnion fun _ => isClosed_closure
  let O_all : Set M := ⋃ a : A, O a
  have hOall_o : IsOpen O_all := isOpen_iUnion hOo
  have hOall_ZO : O_all ⊆ ZO := iUnion_mono fun _ => subset_closure
  have hOall_Zcut : O_all ⊆ Z_cut := hOall_ZO.trans (subset_union_right.trans subset_union_right)
  have hK_Zcut : OG.obstacleWExt ⊆ Z_cut :=
    (((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_left)
  have hZrest_Zcut : Z_rest ⊆ Z_cut :=
    (((subset_union_right.trans subset_union_left).trans subset_union_left).trans subset_union_left)
  have hZS_Zcut (l : OG.κ) (i : (P1.dec₁ l).r₁.Outlet) : (S_clean l i).closedCarrier ⊆ Z_cut :=
    ((subset_iUnion (fun q : Σ k, (P1.dec₁ k).r₁.Outlet =>
      (S_clean q.1 q.2).closedCarrier) ⟨l, i⟩).trans subset_union_right).trans
      (subset_union_left.trans subset_union_left)
  have hUA1_Zcut (h : H) : closure (P1.U_A1 h) ⊆ Z_cut :=
    (((subset_union_left.trans (subset_iUnion (fun q : H =>
      closure (P1.U_A1 q) ∪ range (P1.D_pos3 q).disc.core) h)).trans subset_union_right).trans
      subset_union_left)
  have hD3_Zcut (h : H) : range (P1.D_pos3 h).disc.core ⊆ Z_cut :=
    (((subset_union_right.trans (subset_iUnion (fun q : H =>
      closure (P1.U_A1 q) ∪ range (P1.D_pos3 q).disc.core) h)).trans subset_union_right).trans
      subset_union_left)
  have hOutCore_Zcut (a : A) : cdxUltra3A_outerCore P1 C₀ rs₀ a ⊆ Z_cut :=
    ((subset_iUnion (cdxUltra3A_outerCore P1 C₀ rs₀) a).trans subset_union_left).trans
      subset_union_right
  obtain ⟨U_in, R, hUin_o, hRo, hH2_Uin, hUin_cl_R, hRcpt, hR_H5U, hR_disj_ZO, _hR_disj_UA1,
      hRcl_pw, hRcl_lf⟩ :=
    cdxUltra3A_rich_buffered_rooms P1 ZO hZO_cl hOdisj
  have hRpw : Pairwise fun h j => Disjoint (R h) (R j) :=
    fun _ _ hn => (hRcl_pw hn).mono subset_closure subset_closure
  have hRlf : LocallyFinite R := hRcl_lf.subset fun _ => subset_closure
  have hFitEx (a : A) :=
    cdxS2P2_normal_fit_all_rooms (I₀ a) (hI₀inj a) U_in R hRo hRlf hUin_cl_R zero_lt_one
  choose ρ_f b_fit I_fit hρf0 hρf1 _hρf_one hIfit_ext hIfit_fr _hIfit_core hIfit_sub_I0
    hIfit_inj hIfit_fit using hFitEx
  have hIfit_sub_C0 (a : A) : range (I_fit a).disc.framing ⊆ range (C₀ a).disc.framing :=
    (hIfit_sub_I0 a).trans (hI₀sub a)
  have hIfit_pw : Pairwise fun a c =>
      Disjoint (range (I_fit a).disc.framing) (range (I_fit c).disc.framing) :=
    fun _ _ hn => (hC₀pw hn).mono (hIfit_sub_C0 _) (hIfit_sub_C0 _)
  have hIfit_lf : LocallyFinite fun a => range (I_fit a).disc.framing :=
    hC₀lf.subset hIfit_sub_C0
  have hIfit_extC0 (a : A) (z : Euc4) : (I_fit a).disc.extMap z =
      (C₀ a).disc.extMap (euc2ProdToEuc4
        (((rs₀ a + 1) / 2) • (euc4ToEuc2Prod z).1, (ρ₀ a * ρ_f a) • (euc4ToEuc2Prod z).2)) := by
    rw [hIfit_ext a z, hI₀ext a, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  have hBfit_O (a : A) : range (b_fit a).map ⊆ O a := by
    rintro _ ⟨p, rfl⟩
    rw [← (I_fit a).disc.agrees_boundary p, hIfit_fr a p.1]
    let q : attachingRegion :=
      ⟨(p.1.1, ⟨ρ_f a • p.1.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hρf0 a).le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) (hρf0 a).le).trans
          (by rw [mul_one]; exact hρf1 a))⟩), p.2⟩
    have hq : (I₀ a).disc.extMap (euc2ProdToEuc4 (p.1.1.1, ρ_f a • p.1.2.1)) = (bᵢ₀ a).map q := by
      rw [← (I₀ a).disc.agrees_boundary q, ← (I₀ a).disc.extMap_eq]; rfl
    exact hq ▸ hBO a (mem_range_self q)
  have hsEx (a : A) := cdxUltra3A_outerAnnulus_mem_open (I_fit a) (hOo a) (hBfit_O a)
  choose s hs_lo hs_lt hs_O using hsEx
  obtain ⟨I_post, hIpost_inj, hIpost_pw, hIpost_Z, hIpost_abv, hIpost_finR3, hIpost_hits,
      hIpost_tr, hIpost_memR, hIpost_outR⟩ :=
    p2Slide_global_pushSlide_on_cut_family P1 b_fit I_fit hIfit_inj hIfit_pw hIfit_lf
      U_in R O_all Z_cut hUin_o hRo (fun h => subset_closure.trans (hUin_cl_R h)) hH2_Uin
      hRpw hRlf hRcpt hIfit_fit
      (fun a h => (hC₀_D3 a h).mono_left (hIfit_sub_C0 a))
      hOall_o (fun a => (hBfit_O a).trans (subset_iUnion O a))
      hOall_Zcut hK_Zcut hD3_Zcut (hOdisj.mono_left hOall_ZO) hZcut_cl hZcut_act hZcut_reg
  have hIpost_mix (a : A) : ∀ x ∈ range (I_post a).disc.framing,
      P1BStep3MixedChain r ε 3 4 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    cdxUltra3A_rich_push_budget P1 a.1 (hC₀mix a) (by
      rintro _ ⟨p, rfl⟩
      by_cases hR : ∃ h : H, (I_fit a).disc.framing p ∈ R h
      · rcases hR with ⟨h, hpR⟩
        refine Or.inr (mem_iUnion₂.mpr ⟨h.1,
          ⟨(I_fit a).disc.framing p, hIfit_sub_C0 a (mem_range_self p),
            (hR_H5U h (subset_closure hpR)).1⟩,
          (hR_H5U h (subset_closure ((hIpost_memR h a p).mp hpR))).1⟩)
      · push Not at hR
        rw [hIpost_outR a p hR]
        exact Or.inl (hIfit_sub_C0 a (mem_range_self p)))
  have hIpost_lf : LocallyFinite fun a : A => range (I_post a).disc.framing :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4)
      (by omega) (by omega) (fun k a => range (I_post ⟨k, a⟩).disc.framing)
      (fun k a => hIpost_mix ⟨k, a⟩)
  have hIpost_ann_fit (a : A) (p : StandardHandle) (hp : s a ≤ ‖(p.1 : Euc2)‖) :
      (I_post a).disc.framing p = (I_fit a).disc.framing p :=
    hIpost_outR a p fun h hm =>
      disjoint_left.mp (hR_disj_ZO h) (subset_closure hm)
        (hOall_ZO (mem_iUnion.mpr ⟨a, hs_O a p hp⟩))
  have hκ01 (a : A) : 0 < ρ₀ a * ρ_f a ∧ ρ₀ a * ρ_f a ≤ 1 :=
    ⟨mul_pos (hρ₀ a).1 (hρf0 a),
      (mul_le_mul_of_nonneg_left (hρf1 a) (hρ₀ a).1.le).trans (by rw [mul_one]; exact (hρ₀ a).2)⟩
  refine ⟨{
    b₀ := b₀, C₀ := C₀, sc₀ := sc₀, rs₀ := rs₀, hsc₀ := hsc₀, hrs₀ := hrs₀,
    hC₀inj := hC₀inj, hC₀pw := hC₀pw, hC₀S := hC₀S, hC₀UA1 := hC₀_UA1, hC₀D3 := hC₀_D3,
    hC₀mix := hC₀mix, hC₀ann := hC₀ann,
    b_fit := b_fit, I_post := I_post, κ_fit := fun a => ρ₀ a * ρ_f a, s_ann := s,
    hκ_fit := hκ01, hs_ann := fun a => ⟨hs_lo a, hs_lt a⟩,
    hIinj := hIpost_inj, hIpw := hIpost_pw, hIlf := hIpost_lf, hImix := hIpost_mix,
    hIS := fun a l i => disjoint_left.mpr fun x hxI hxS =>
      disjoint_left.mp (hC₀S a l i) (hIfit_sub_C0 a (hIpost_Z a x (hZS_Zcut l i hxS) hxI)) hxS,
    hIUA1 := fun a h => disjoint_left.mpr fun x hxI hxU =>
      disjoint_left.mp (hC₀_UA1 a h) (hIfit_sub_C0 a (hIpost_Z a x (hUA1_Zcut h hxU) hxI)) hxU,
    hID3 := fun a h => disjoint_left.mpr fun x hxI hxD =>
      disjoint_left.mp (hC₀_D3 a h) (hIfit_sub_C0 a (hIpost_Z a x (hD3_Zcut h hxD) hxI)) hxD,
    hIann := fun a p hp => by
      rw [hIpost_ann_fit a p hp, ← (I_fit a).disc.extMap_eq, hIfit_extC0 a]
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
    hIown := fun a => by
      rw [disjoint_left]
      rintro y ⟨p, hp_le, rfl⟩ ⟨u, hu_ge, huEq⟩
      have ht0 : 0 < (rs₀ a + 1) / 2 := by linarith [(hrs₀ a).1, (hrs₀ a).2]
      have ht1 : (rs₀ a + 1) / 2 < 1 := by linarith [(hrs₀ a).2]
      obtain ⟨q, hqEq⟩ := hIpost_Z a _ (hOutCore_Zcut a ⟨u, hu_ge, huEq⟩) (mem_range_self p)
      let q' : StandardHandle :=
        (⟨((rs₀ a + 1) / 2) • q.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg ht0.le]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.2) ht0.le).trans
            (by rw [mul_one]; exact ht1.le))⟩,
         ⟨(ρ₀ a * ρ_f a) • q.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hκ01 a).1.le]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.2.2) (hκ01 a).1.le).trans
            (by rw [mul_one]; exact (hκ01 a).2))⟩)
      have hC₀q : (I_fit a).disc.framing q = (C₀ a).disc.framing q' := by
        rw [← (I_fit a).disc.extMap_eq, hIfit_extC0 a, ← (C₀ a).disc.extMap_eq]
        simp [handleToEuc4, q']
      have hq'u : q'.1 = u :=
        congrArg Prod.fst (hC₀inj a (hC₀q.symm.trans (hqEq.trans huEq.symm)))
      have hq1_eq1 : ‖q.1.1‖ = 1 := by
        have h1 : ‖q'.1.1‖ = ((rs₀ a + 1) / 2) * ‖q.1.1‖ := by
          change ‖((rs₀ a + 1) / 2) • q.1.1‖ = _
          rw [norm_smul, Real.norm_of_nonneg ht0.le]
        have hge : (rs₀ a + 1) / 2 ≤ ((rs₀ a + 1) / 2) * ‖q.1.1‖ := by rw [← h1, hq'u]; exact hu_ge
        have hge1 : 1 ≤ ‖q.1.1‖ := by nlinarith
        exact le_antisymm (mem_closedBall_zero_iff.mp q.1.2) hge1
      have hqp : q = p := hIpost_inj a
        ((hIpost_ann_fit a q (by rw [hq1_eq1]; exact (hs_lt a).le)).trans hqEq)
      have h1 : 1 ≤ s a := hq1_eq1 ▸ (hqp ▸ hp_le)
      linarith [hs_lt a],
    hIother := fun a c hne => disjoint_left.mpr fun y hyI hyO =>
      disjoint_left.mp (hC₀pw hne)
        (hIfit_sub_C0 a (hIpost_Z a y (hOutCore_Zcut c hyO) hyI))
        ((C₀ c).disc.range_core_subset (image_subset_range _ _ hyO)),
    hIcoreB := fun a => by
      rintro x ⟨⟨u, rfl⟩, hxB⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hxB
      rcases hBase_cov k hxk with hxR | hxH
      · exact (disjoint_left.mp (hC₀_Zrest a)
          (hIfit_sub_C0 a (hIpost_Z a _ (hZrest_Zcut hxR)
            ((I_post a).disc.range_core_subset (mem_range_self u)))) hxR).elim
      · obtain ⟨h, ⟨z, hz, hzEq⟩⟩ := mem_iUnion.mp hxH
        rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq] at hz
        rcases hz with hzS | hzAbv
        · obtain ⟨w, hw, hwEq⟩ := hIpost_hits h a u ⟨z, hzS, hzEq⟩
          refine mem_iUnion.mpr ⟨h, ⟨⟨w, ball_subset_closedBall hw⟩, ?_⟩⟩
          rw [← discCoreMap4D_eq_core]; exact hwEq
        · have hzAbv' : z ∈ p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) := by
            rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1]; exact hzAbv
          exact (disjoint_left.mp (hIpost_abv h a) (mem_range_self u) ⟨z, hzAbv', hzEq⟩).elim,
    hIint := fun h u hu => by
      obtain ⟨a, ⟨x, hxEq⟩⟩ := mem_iUnion.mp hu
      obtain ⟨w, hw, hwEq⟩ := hIpost_hits h a x (hxEq ▸ p2Slide_Fpatch_core_mem_r3 P1 h u)
      have hEq : (P1.F_patch h).core ⟨w, ball_subset_closedBall hw⟩ = (P1.F_patch h).core u := by
        rw [← discCoreMap4D_eq_core]; exact hwEq.trans hxEq
      have hwu : (⟨w, ball_subset_closedBall hw⟩ : ClosedD2) = u :=
        congrArg Prod.fst (P1.hF_inj h hEq)
      rw [← hwu]; exact mem_ball_zero_iff.mp hw,
    hIfinR3 := hIpost_finR3,
    hIhits := hIpost_hits,
    hItr := hIpost_tr }⟩

/-- Full-frame strict-patch cleared inner cap family ready for `CdxS2P2_28` radial gluing. -/
structure P2SlideClearedInnerData
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (PI : P2SlidePushedInnerData P1 S_clean) where
  a_rad : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℝ
  hRad : ∀ h, 0 < a_rad h ∧ a_rad h < 1 ∧ ‖P1.u₀ h‖ < a_rad h
  b_cl : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt
  I_cl : ∀ a, SmoothCap4D (b_cl a)
  κ_cl : CdxUltra3APlusTerm P1 → ℝ
  hκ0 : ∀ a, 0 < κ_cl a
  hκ1 : ∀ a, κ_cl a ≤ 1
  hIcl_sub : ∀ a, range (I_cl a).disc.framing ⊆ range (PI.I_post a).disc.framing
  hIcl_inj : ∀ a, Injective (I_cl a).disc.framing
  hIcl_pw : Pairwise fun a c => Disjoint (range (I_cl a).disc.framing) (range (I_cl c).disc.framing)
  hIcl_lf : LocallyFinite fun a => range (I_cl a).disc.framing
  hIcl_ann : ∀ a (p : StandardHandle), PI.s_ann a ≤ ‖(p.1 : Euc2)‖ →
    (I_cl a).disc.framing p = (PI.C₀ a).disc.extMap
      (euc2ProdToEuc4 (((PI.rs₀ a + 1) / 2) • p.1.1, κ_cl a • p.2.1))
  hIcl_own : ∀ a, Disjoint ((I_cl a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ PI.s_ann a})
    ((PI.C₀ a).disc.core '' {u : ClosedD2 | (PI.rs₀ a + 1) / 2 ≤ ‖u.1‖})
  hIcl_other : ∀ a c, a ≠ c → Disjoint (range (I_cl a).disc.framing)
    ((PI.C₀ c).disc.core '' {u : ClosedD2 | (PI.rs₀ c + 1) / 2 ≤ ‖u.1‖})
  hIcl_frameB : ∀ a, range (I_cl a).disc.framing ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
    ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < a_rad h}
  hIcl_hits : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁) (x : ClosedD2),
    (I_cl a).disc.core x ∈ range (P1.F_patch h).core →
      ∃ u ∈ OpenD2, discCoreMap4D (P1.F_patch h) u = (I_cl a).disc.core x
  hIcl_tr : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁) (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
    IsManifoldTransverseAt 4 (discCoreMap4D (I_cl a).disc) (discCoreMap4D (P1.F_patch h)) x.1 u
  hIcl_fin : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁),
    {p : CdxUltra3APlusTerm P1 × ClosedD2 | (I_cl p.1).disc.core p.2 ∈ range (P1.F_patch h).core}.Finite

set_option maxHeartbeats 1200000 in
/-- Stage B: Core-to-frame strict inner-patch thinning (`CdxS2P2_27`). -/
theorem p2Slide_02_build_clearedInner
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (PI : P2SlidePushedInnerData P1 S_clean) :
    Nonempty (P2SlideClearedInnerData P1 S_clean PI) := by
  classical
  let A := CdxUltra3APlusTerm P1
  obtain ⟨a_rad, ρ_cl, b_cl, I_cl, hRad, hρcl, hIcl_ext, hIcl_core, hIcl_cmap, hIcl_sub,
      hIcl_inj, hIcl_frameB⟩ :=
    cdxS2P2_rich_core_to_frame_clear P1 hCol PI.b_fit PI.I_post PI.hIinj PI.hIlf
      PI.hIcoreB PI.hIint
  let scCl (a : A) (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ_cl a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hρcl a).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hρcl a).1.le).trans
        (by rw [mul_one]; exact (hρcl a).2))⟩)
  have hIcl_fr_post (a : A) (p : StandardHandle) :
      (I_cl a).disc.framing p = (PI.I_post a).disc.framing (scCl a p) := by
    rw [← (I_cl a).disc.extMap_eq, hIcl_ext a, ← (PI.I_post a).disc.extMap_eq]
    simp [handleToEuc4, scCl]
  refine ⟨{
    a_rad := a_rad, hRad := hRad, b_cl := b_cl, I_cl := I_cl,
    κ_cl := fun a => PI.κ_fit a * ρ_cl a,
    hκ0 := fun a => mul_pos (PI.hκ_fit a).1 (hρcl a).1,
    hκ1 := fun a =>
      (mul_le_mul_of_nonneg_right (PI.hκ_fit a).2 (hρcl a).1.le).trans
        (by rw [one_mul]; exact (hρcl a).2),
    hIcl_sub := hIcl_sub,
    hIcl_inj := hIcl_inj,
    hIcl_pw := fun _ _ hn => (PI.hIpw hn).mono (hIcl_sub _) (hIcl_sub _),
    hIcl_lf := PI.hIlf.subset hIcl_sub,
    hIcl_ann := fun a p hp => by
      rw [hIcl_fr_post a p, PI.hIann a (scCl a p) hp]
      change (PI.C₀ a).disc.extMap (euc2ProdToEuc4
        (((PI.rs₀ a + 1) / 2) • p.1.1, PI.κ_fit a • (ρ_cl a • p.2.1))) = _
      rw [smul_smul],
    hIcl_own := fun a => (PI.hIown a).mono_left (by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨scCl a p, hp, (hIcl_fr_post a p).symm⟩),
    hIcl_other := fun a c hn => (PI.hIother a c hn).mono_left (hIcl_sub a),
    hIcl_frameB := hIcl_frameB,
    hIcl_hits := fun a h x hx => by
      rw [hIcl_core a x] at hx ⊢
      obtain ⟨w, hwEq⟩ := hx
      exact PI.hIhits h a x (hwEq ▸ p2Slide_Fpatch_core_mem_r3 P1 h w),
    hIcl_tr := fun a h x u hu => by
      rw [hIcl_cmap a]; exact PI.hItr h a x u hu,
    hIcl_fin := fun h => by
      let J := {a : A | (range (PI.I_post a).disc.framing ∩ range (P1.F_patch h).core).Nonempty}
      have hJfin : J.Finite :=
        PI.hIlf.finite_nonempty_inter_compact (isCompact_range (P1.F_patch h).core.continuous)
      refine (hJfin.biUnion fun a _ =>
        (PI.hIfinR3 h a).image (fun u : ClosedD2 => (a, u))).subset ?_
      rintro ⟨a, u⟩ hu
      change (I_cl a).disc.core u ∈ range (P1.F_patch h).core at hu
      rw [hIcl_core a u] at hu
      obtain ⟨w, hwEq⟩ := hu
      exact mem_iUnion₂.mpr ⟨a, ⟨(PI.I_post a).disc.core u,
        (PI.I_post a).disc.range_core_subset (mem_range_self u), ⟨w, hwEq⟩⟩,
        u, show (PI.I_post a).disc.core u ∈
          (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image from
            hwEq ▸ p2Slide_Fpatch_core_mem_r3 P1 h w, rfl⟩ }⟩

end CutPushClear
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p2Slide_Fpatch_core_mem_r3
#print axioms Poincare4DModern.Core.p2Slide_02_build_pushedInner
#print axioms Poincare4DModern.Core.p2Slide_02_build_clearedInner
