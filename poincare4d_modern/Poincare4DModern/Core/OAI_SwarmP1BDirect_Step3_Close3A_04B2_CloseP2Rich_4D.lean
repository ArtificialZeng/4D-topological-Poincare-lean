import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04B2A_RichCapAndPatchPrep4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_42_RichCutProtection4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_30_PristineRoomGlobalization4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_28_ScaledInnerFamilyGlue4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_24_RichPushSlideReduction4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_02_CloseClearSrawRich4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — Unconditional Closure of `P1BStep3P181S3_S1_Piece2Rich`
(`OAI_SwarmP1BDirect_Step3_Close3A_04B2_CloseP2Rich_4D`)

Closes **`P1BStep3P181S3_S1_Piece2Rich`** (`P2_rich`) unconditionally in `.direct`, dropping
Pillar B (`Poincare4DModern.Core.hP1B_v3`) from `k = 2` to **`k = 1`** (sole remaining rich
premise `P1BStep3P181S3_S1_Piece1Rich`).

Modular 3-stage closure:
1. `close3A_p2_prep_rooms_and_guard`: per-cap open-collar + `Z_Fpatch` normal budgets (`Close3A_04B2A`),
   outer-annulus seam radius `s`, precompact pairwise-disjoint handle rooms `U_in ⊆ closure U_in ⊆ U_h`,
   fitting shrink `λ`, and per-handle guard balls `(z_g0, r_g, x_safe)` on `P1.F_patch`.
2. `close3A_p2_global_pushSlide`: globalizes `m2_04d1a_singleHandle_pushDown_and_slide` across all
   plus handles via `cdxS2P2_pristine_room_local_to_global` preserving `Z_cut` (`CdxUltra3A_42`).
3. `close3A_p2_rich_uncond`: thins `I_fin → I_cf` (`CdxS2P2_27`), glues back to `C_pre` (`CdxS2P2_28`),
   and runs `cdxS2P2_rich_inner_patch_with_dual_room` + `cdxS2P2_rich_tube_prepared` +
   `cdxUltra3A_rich_tube_output`, exporting `close3A_step1_of_piece1Rich` and `close3A_hP1B_v3_of_piece1Rich`.

Zero placeholders, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology Real BigOperators Classical

open private fplus06c1_subCap_zero_framing from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D
open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart
  fplus06c2_regularInterior_disj_towerAboveRoot from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
open private close3A_exists_precompact_open from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section CloseP2Rich

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: local equality of the first map preserves `IsManifoldTransverseAt 4`. -/
private theorem close3A_transv_congr_left
    {f₁ f₂ g : Euc2 → M} {x y : Euc2}
    (heq : f₁ =ᶠ[𝓝 x] f₂)
    (hTr : IsManifoldTransverseAt 4 f₁ g x y) :
    IsManifoldTransverseAt 4 f₂ g x y := by
  intro hval
  have hfx : f₁ x = f₂ x := heq.self_of_nhds
  have h1 : f₁ x = g y := hfx.trans hval
  have hTr1 := hTr h1
  dsimp only [IsManifoldTransverseAt] at hTr1 ⊢
  rw [← hfx]
  have hcomp : (chartAt Euc4 (f₁ x) ∘ f₂) =ᶠ[𝓝 x] (chartAt Euc4 (f₁ x) ∘ f₁) :=
    heq.symm.mono fun z hz => congrArg (chartAt Euc4 (f₁ x)) hz
  rw [hcomp.fderiv_eq]
  exact hTr1

omit [SecondCountableTopology M] in
/-- Helper: nonzero radial scaling of the first argument preserves `IsManifoldTransverseAt 4`. -/
private theorem close3A_transv_first_scale
    {f g : Euc2 → M} {x y : Euc2} {c : ℝ} (hc : c ≠ 0)
    (hF : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ f)
    (hTr : IsManifoldTransverseAt 4 f g (c • x) y) :
    IsManifoldTransverseAt 4 (fun w => f (c • w)) g x y := by
  intro he
  let e := chartAt Euc4 (f (c • x))
  have hdiff : DifferentiableAt ℝ (e ∘ f) (c • x) :=
    ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
      (mem_chart_source Euc4 (f (c • x))))).comp _ hF.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hch : fderiv ℝ (e ∘ fun w : Euc2 => f (c • w)) x =
      (fderiv ℝ (e ∘ f) (c • x)).comp (c • ContinuousLinearMap.id ℝ Euc2) :=
    (hdiff.hasFDerivAt.comp x (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
  have hsurj : Function.Surjective (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    fun z => ⟨c⁻¹ • z, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
  dsimp only [IsManifoldTransverseAt] at hTr ⊢
  rw [hch]
  change LinearMap.range ((fderiv ℝ (e ∘ f) (c • x)).toLinearMap.comp
      (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap) ⊔
    LinearMap.range (fderiv ℝ (e ∘ g) y).toLinearMap = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  exact hTr he

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: a pairwise-disjoint family of nonempty open sets in a second-countable space is countable. -/
private theorem close3A_countable_of_pw_nonempty_open
    {I : Type} (U : I → Set M) (hUo : ∀ i, IsOpen (U i))
    (hUne : ∀ i, (U i).Nonempty)
    (hUpw : Pairwise fun i j => Disjoint (U i) (U j)) :
    Countable I := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense M
  have hHit (i : I) : ∃ s ∈ S, s ∈ U i := hSd.exists_mem_open (hUo i) (hUne i)
  choose s hsS hsU using hHit
  have hInj : Injective (fun i : I => (⟨s i, hsS i⟩ : S)) := by
    intro i j hEq
    by_contra hne
    have hse : s i = s j := congrArg Subtype.val hEq
    exact disjoint_left.mp (hUpw hne) (hsU i) (hse ▸ hsU j)
  have : Countable S := hSc.to_subtype
  exact hInj.countable

omit [SecondCountableTopology M] in
/-- Helper: `SmoothCap4D.subCap (α := 0)` preserves `Injective` on `.disc.framing`. -/
private theorem close3A_subCap0_inj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hI : Injective C.disc.framing)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    Injective (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing := by
  let sh (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le).trans
        (by rw [mul_one]; exact hρ32.trans (by norm_num)))⟩)
  have hfr (p : StandardHandle) :
      (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing p = C.disc.framing (sh p) := by
    rw [fplus06c1_subCap_zero_framing C hρ0 hρ32, ← C.disc.extMap_eq]; rfl
  intro p q he
  rw [hfr, hfr] at he
  have hh := hI he
  have hp : (sh p).1 = (sh q).1 := congrArg Prod.fst hh
  exact Prod.ext hp
    (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun w : StandardHandle => w.2.1) hh)))

set_option maxHeartbeats 1200000 in
/-- Stage 1 helper: per-cap normal budgets (`Close3A_04B2A` + `Z_Fpatch`), seam radii `s`,
precompact handle rooms `U_in ⊆ closure U_in ⊆ U_h`, fitting shrink `λ`, and guard balls `(z_g0, r_g, x_safe)`. -/
private theorem close3A_p2_prep_rooms_and_guard
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    {b_pre : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) →
      FramedDiskBoundary M OG.obstacleWExt}
    (C_pre : ∀ a, SmoothCap4D (b_pre a))
    (hCpre_lf : LocallyFinite fun a => range (C_pre a).disc.framing)
    (hCpre_D3 : ∀ a h, Disjoint (range (C_pre a).disc.framing) (range (P1.D_pos3 h).disc.core))
    {bᵢ0 : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) →
      FramedDiskBoundary M OG.obstacleWExt}
    (I₀ : ∀ a, SmoothCap4D (bᵢ0 a))
    (O_bdy : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → Set M)
    (hObdy_o : ∀ a, IsOpen (O_bdy a))
    (hObdy_sub : ∀ a, range (bᵢ0 a).map ⊆ O_bdy a)
    (hObdy_lf : LocallyFinite fun a => closure (O_bdy a))
    (hObdy_disj_ZB : Disjoint (⋃ a, closure (O_bdy a)) (⋃ k, (P1.T6₁ k).baseCarrier)) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ (ρ_g s lam : A → ℝ)
      (U_in U_h : H → Set M)
      (z_g0 : H → ℂ) (r_g : H → ℝ) (x_safe : H → Euc2),
      -- Cap open-collar + `Z_Fpatch` guard:
      (∀ a, 0 < ρ_g a ∧ ρ_g a ≤ 1 / 32) ∧
      (∀ a (h0 : 0 < ρ_g a) (h32 : ρ_g a ≤ 1 / 32) (l : OG.κ),
        Disjoint (((P1.cap7_pos a.1 a.2).disc.subCap (α := 0) (by norm_num) h0 h32).disc.framing ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (P1.T6₁ l).baseCarrier) ∧
      (∀ a (h0 : 0 < ρ_g a) (h32 : ρ_g a ≤ 1 / 32) (h : H),
        Disjoint (range ((P1.cap7_pos a.1 a.2).disc.subCap (α := 0) (by norm_num) h0 h32).disc.framing)
          (range (P1.F_patch h).core)) ∧
      -- Seam radii `s`:
      (∀ a, 1 / 2 < s a ∧ s a < 1) ∧
      (∀ a p, s a ≤ ‖(p.1 : Euc2)‖ → (I₀ a).disc.framing p ∈ O_bdy a) ∧
      -- Precompact pairwise-disjoint handle rooms `U_in ⊆ closure U_in ⊆ U_h`:
      Countable H ∧
      (∀ h, IsOpen (U_in h)) ∧ (∀ h, IsOpen (U_h h)) ∧
      (∀ h, (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U_in h) ∧
      (∀ h, closure (U_in h) ⊆ U_h h) ∧
      (∀ h, IsCompact (closure (U_h h))) ∧
      Pairwise (fun h₁ h₂ => Disjoint (U_h h₁) (U_h h₂)) ∧
      LocallyFinite U_h ∧
      (∀ h, Disjoint (U_h h) (⋃ a, closure (O_bdy a))) ∧
      (∀ h x, x ∈ U_h h → P1BStep3MixedChain r ε 0 1 x
        ((P1.T6₁ h.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      -- Fitting shrink `lam`:
      (∀ a, 0 < lam a ∧ lam a ≤ ρ_g a) ∧
      (∀ a h (u : ClosedD2), (I₀ a).disc.core u ∈ U_in h →
        ∀ v : ClosedD2, (I₀ a).disc.extMap (euc2ProdToEuc4 (u.1, lam a • v.1)) ∈ U_h h) ∧
      -- Guard balls & safe points:
      (∀ h, z_g0 h = P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩) ∧
      (∀ h, 0 < r_g h) ∧
      (∀ h, closedBall (z_g0 h) (r_g h) ⊆ P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) ∧
      (∀ h, ∃ hxs : x_safe h ∈ OpenD2,
        P1.z_patch h ⟨x_safe h, ball_subset_closedBall hxs⟩ ∉ closedBall (z_g0 h) (r_g h)) ∧
      (∀ h, Disjoint (⋃ a, range (C_pre a).disc.framing)
        ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall (z_g0 h) (r_g h))))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  intro H A
  let Z_Obdy : Set M := ⋃ a, closure (O_bdy a)
  have hZObdy_cl : IsClosed Z_Obdy := hObdy_lf.isClosed_iUnion fun _ => isClosed_closure
  let Z_Fpatch : Set M := ⋃ h : H, range (P1.F_patch h).core
  have hZFp_cl : IsClosed Z_Fpatch :=
    ((cdxS2P2_rich_handle_rooms_lf P1).subset fun h =>
      (P1.F_patch h).range_core_subset.trans ((P1.hF_sub_OF h).trans (P1.hOF_sub_W h))).isClosed_iUnion
      fun h => (isCompact_range (P1.F_patch h).core.continuous).isClosed
  have hCap_guard (a : A) :
      ∃ ρ_g : ℝ, 0 < ρ_g ∧ ρ_g ≤ 1 / 32 ∧
        (∀ (h0 : 0 < ρ_g) (h32 : ρ_g ≤ 1 / 32) (l : OG.κ),
          Disjoint (((P1.cap7_pos a.1 a.2).disc.subCap (α := 0) (by norm_num) h0 h32).disc.framing ''
            {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (P1.T6₁ l).baseCarrier) ∧
        (∀ (h0 : 0 < ρ_g) (h32 : ρ_g ≤ 1 / 32) (h : H),
          Disjoint (range ((P1.cap7_pos a.1 a.2).disc.subCap (α := 0) (by norm_num) h0 h32).disc.framing)
            (range (P1.F_patch h).core)) := by
    obtain ⟨ρ_op, hρop0, hρop32, hρop_disj⟩ := close3A_rich_cap7_openCollar_clear P1 hCol a.1 a.2
    let G := P1.cap7_pos a.1 a.2
    let K₀ : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
    have hK₀_cpt : IsCompact K₀ :=
      ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
    have hK₀_pre : K₀ ⊆ G.disc.disc.extMap ⁻¹' Z_Fpatchᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hF
      have hv0 : v = 0 := hv; subst hv0
      obtain ⟨h, hh⟩ := mem_iUnion.mp hF
      exact disjoint_left.mp (P1.hWh_disj_cap7 h a.1 a.2)
        (P1.hOF_sub_W h (P1.hF_sub_OF h ((P1.F_patch h).range_core_subset hh)))
        ⟨⟨u, hu⟩, (discCoreMap4D_eq_core G.disc.disc ⟨u, hu⟩).symm⟩
    obtain ⟨δ_F, hδF0, hδF_sub⟩ := hK₀_cpt.exists_thickening_subset_open
      (hZFp_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous) hK₀_pre
    let ρ_g : ℝ := min ρ_op (δ_F / 2)
    have hρg0 : 0 < ρ_g := lt_min hρop0 (half_pos hδF0)
    have hρg32 : ρ_g ≤ 1 / 32 := (min_le_left _ _).trans hρop32
    have hρg_le_op : ρ_g ≤ ρ_op := min_le_left _ _
    have hρg_lt_δF : ρ_g < δ_F := (min_le_right _ _).trans_lt (half_lt_self hδF0)
    refine ⟨ρ_g, hρg0, hρg32, fun h0 h32 l => disjoint_left.mpr ?_, fun h0 h32 h => disjoint_left.mpr ?_⟩
    · rintro _ ⟨p, hp_op, rfl⟩ hl
      rw [fplus06c1_subCap_zero_framing G.disc h0 h32] at hl
      let q : StandardHandle := (p.1, ⟨(ρ_g / ρ_op) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0.le hρop0.le)]
        have hdiv : ρ_g / ρ_op ≤ 1 := (div_le_one hρop0).mpr hρg_le_op
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (div_nonneg h0.le hρop0.le)).trans
          (by rw [mul_one]; exact hdiv))⟩)
      have hq_eq : G.disc.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_g • p.2.1)) =
          (G.disc.subCap (α := 0) (by norm_num) hρop0 hρop32).disc.framing q := by
        rw [fplus06c1_subCap_zero_framing G.disc hρop0 hρop32]
        congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
        dsimp [q]; rw [smul_smul, mul_div_cancel₀ _ hρop0.ne']
      exact disjoint_left.mp (hρop_disj l) ⟨q, hp_op, hq_eq.symm⟩ hl
    · rintro _ ⟨p, rfl⟩ hF
      rw [fplus06c1_subCap_zero_framing G.disc h0 h32] at hF
      apply hδF_sub _ (mem_iUnion.mpr ⟨h, hF⟩)
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_g • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg h0.le] at hn
      exact lt_of_le_of_lt (hn.trans (by nlinarith [mem_closedBall_zero_iff.mp p.2.2])) hρg_lt_δF
  choose ρ_g hρg0 hρg32 hρg_ZB hρg_Fp using hCap_guard
  have hs_ex (a : A) :
      ∃ s : ℝ, 1 / 2 < s ∧ s < 1 ∧
        ∀ p : StandardHandle, s ≤ ‖(p.1 : Euc2)‖ → (I₀ a).disc.framing p ∈ O_bdy a := by
    let K_bdy : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
    have hKb_cpt : IsCompact K_bdy :=
      (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact
    have hKb_pre : K_bdy ⊆ (I₀ a).disc.framing ⁻¹' O_bdy a := by
      intro p hp
      have hp_att : p ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr hp
      exact hObdy_sub a ⟨⟨p, hp_att⟩, ((I₀ a).disc.agrees_boundary ⟨p, hp_att⟩).symm⟩
    obtain ⟨δ, hδ0, hδ_sub⟩ := hKb_cpt.exists_thickening_subset_open
      ((hObdy_o a).preimage (I₀ a).disc.framing.continuous) hKb_pre
    let s : ℝ := max (3 / 4) (1 - δ / 2)
    have hs_gt : 1 / 2 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs_lt1 : s < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨s, hs_gt, hs_lt1, fun p hp => hδ_sub ?_⟩
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := lt_trans (by linarith) (lt_of_lt_of_le hs_gt hp)
    let u1 : ClosedD2 := ⟨(‖(p.1 : Euc2)‖⁻¹) • p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne'])⟩
    have hu1_norm : ‖(u1 : Euc2)‖ = 1 := by
      dsimp [u1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
    refine Metric.mem_thickening_iff.mpr ⟨(u1, p.2), hu1_norm, ?_⟩
    have hdist_u : dist p.1.1 u1.1 = 1 - ‖(p.1 : Euc2)‖ := by
      rw [dist_eq_norm]
      have hsub : p.1.1 - u1.1 = (1 - ‖(p.1 : Euc2)‖⁻¹) • p.1.1 := by
        dsimp [u1]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hinv_ge : 1 ≤ ‖(p.1 : Euc2)‖⁻¹ := (one_le_inv₀ hp_pos).mpr (mem_closedBall_zero_iff.mp p.1.2)
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ hp_pos.ne', one_mul]
    have hdist_p : dist p (u1, p.2) = dist p.1.1 u1.1 := by
      change max (dist p.1 u1) (dist p.2 p.2) = dist p.1.1 u1.1
      rw [dist_self, max_eq_left dist_nonneg]; rfl
    rw [hdist_p, hdist_u]
    linarith [le_max_right (3 / 4 : ℝ) (1 - δ / 2)]
  choose s hs_half hs_lt1 hs_Obdy using hs_ex
  obtain ⟨R_raw, hRraw_o, hRraw_B, _hRraw_H5U, hRraw_pw, hRraw_lf⟩ := cdxS2P2_rich_plus_subtree_rooms P1
  have hCountH : Countable H := close3A_countable_of_pw_nonempty_open R_raw hRraw_o
    (fun h => ⟨(P1.F_patch h).core ⟨0, mem_closedBall_self zero_le_one⟩,
      hRraw_B h (image_mono (Tower.nostrict _) (cdxS2P2_rich_patch_core_interior P1 h ⟨_, rfl⟩))⟩)
    hRraw_pw
  have hRooms (h : H) :
      ∃ (U_in U_h : Set M),
        IsOpen U_in ∧ IsOpen U_h ∧
        (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U_in ∧
        closure U_in ⊆ U_h ∧ IsCompact (closure U_h) ∧ U_h ⊆ R_raw h ∧
        Disjoint U_h Z_Obdy ∧
        (∀ x ∈ U_h, P1BStep3MixedChain r ε 0 1 x ((P1.T6₁ h.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
    let B_h := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
    let U_chain : Set M :=
      {x | P1BStep3MixedChain r ε 0 1 x ((P1.T6₁ h.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
    have hUc_o : IsOpen U_chain := p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inr le_rfl) _
    let U_cand : Set M := (R_raw h ∩ U_chain) \ Z_Obdy
    have hUcand_o : IsOpen U_cand := ((hRraw_o h).inter hUc_o).sdiff hZObdy_cl
    have hBh_cpt : IsCompact B_h :=
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
        ((P1.T6₁ h.1).smooth.continuousOn.mono
          ((cdxUltra3A_rich_h2_sub_tower P1 h).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)))
    have hBh_sub : B_h ⊆ U_cand := by
      intro x hx
      have hx_base : x ∈ (P1.T6₁ h.1).baseCarrier := cdxUltra3A_rich_h2_img_sub_base P1 h hx
      exact ⟨⟨hRraw_B h hx, p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ h.1) hx_base⟩,
        fun hO => disjoint_left.mp hObdy_disj_ZB hO (mem_iUnion.mpr ⟨h.1, hx_base⟩)⟩
    obtain ⟨U_h, hUh_o, hBh_Uh, hUh_cpt, hUh_cl_sub⟩ :=
      close3A_exists_precompact_open hBh_cpt hUcand_o hBh_sub
    obtain ⟨U_in, hUin_o, hBh_Uin, _, hUin_cl_sub⟩ :=
      close3A_exists_precompact_open hBh_cpt hUh_o hBh_Uh
    exact ⟨U_in, U_h, hUin_o, hUh_o, hBh_Uin, hUin_cl_sub, hUh_cpt,
      fun _ hx => ((subset_closure.trans hUh_cl_sub) hx).1.1,
      disjoint_left.mpr fun _ hx hO => ((subset_closure.trans hUh_cl_sub) hx).2 hO,
      fun _ hx => ((subset_closure.trans hUh_cl_sub) hx).1.2⟩
  choose U_in U_h hUin_o hUh_o hBh_Uin hUin_cl_Uh hUh_cpt hUh_sub_Rraw hUh_disj_Obdy hUh_mix using hRooms
  have hUh_pw : Pairwise fun h₁ h₂ => Disjoint (U_h h₁) (U_h h₂) :=
    fun _ _ hne => (hRraw_pw hne).mono (hUh_sub_Rraw _) (hUh_sub_Rraw _)
  have hUh_lf : LocallyFinite U_h := hRraw_lf.subset hUh_sub_Rraw
  have hLam_ex (a : A) :
      ∃ lam : ℝ, 0 < lam ∧ lam ≤ ρ_g a ∧
        ∀ (h : H) (u : ClosedD2), (I₀ a).disc.core u ∈ U_in h →
          ∀ v : ClosedD2, (I₀ a).disc.extMap (euc2ProdToEuc4 (u.1, lam • v.1)) ∈ U_h h := by
    let Act : Finset H :=
      (hUh_lf.finite_nonempty_inter_compact (isCompact_range (I₀ a).disc.framing.continuous)).toFinset
    have hOne (h : H) :
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (u : ClosedD2), (I₀ a).disc.core u ∈ closure (U_in h) →
            ∀ v : ClosedD2, ‖v.1‖ < δ → (I₀ a).disc.extMap (euc2ProdToEuc4 (u.1, v.1)) ∈ U_h h := by
      let Ku : Set ClosedD2 := (I₀ a).disc.core ⁻¹' closure (U_in h)
      have hKu_cpt : IsCompact Ku := (isClosed_closure.preimage (I₀ a).disc.core.continuous).isCompact
      let K4 : Set Euc4 := euc2ProdToEuc4 '' ((Subtype.val '' Ku) ×ˢ {(0 : Euc2)})
      have hK4_cpt : IsCompact K4 :=
        ((hKu_cpt.image continuous_subtype_val).prod isCompact_singleton).image continuous_euc2ProdToEuc4
      have hK4_pre : K4 ⊆ (I₀ a).disc.extMap ⁻¹' U_h h := by
        rintro _ ⟨⟨u, w⟩, ⟨⟨uC, huC, rfl⟩, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        have hcore : (I₀ a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) = (I₀ a).disc.core uC :=
          discCoreMap4D_eq_core (I₀ a).disc uC
        change (I₀ a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) ∈ U_h h
        rw [hcore]; exact hUin_cl_Uh h huC
      obtain ⟨δ, hδ0, hδ_sub⟩ := hK4_cpt.exists_thickening_subset_open
        ((hUh_o h).preimage (I₀ a).disc.contMDiff_extMap.continuous) hK4_pre
      refine ⟨δ, hδ0, fun u hu v hv => hδ_sub ?_⟩
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0), ⟨(u.1, 0), ⟨⟨u, hu, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hn := norm_euc2ProdToEuc4_sub_le u.1 v.1 u.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hn
      exact lt_of_le_of_lt hn hv
    choose δ_fit hδfit0 hδfit using hOne
    by_cases hne : Act.Nonempty
    · let δ_min : ℝ := Act.inf' hne δ_fit
      have hδm0 : 0 < δ_min := (Finset.lt_inf'_iff hne).mpr fun h _ => hδfit0 h
      let lam : ℝ := min (ρ_g a) (δ_min / 2)
      have hlam0 : 0 < lam := lt_min (hρg0 a) (half_pos hδm0)
      refine ⟨lam, hlam0, min_le_left _ _, fun h u hu v => ?_⟩
      have hhAct : h ∈ Act := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨(I₀ a).disc.core u, subset_closure.trans (hUin_cl_Uh h) hu, (I₀ a).disc.range_core_subset ⟨u, rfl⟩⟩
      have hle : δ_min ≤ δ_fit h := Finset.inf'_le _ hhAct
      let v_sc : ClosedD2 := ⟨lam • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hlam0.le]
        have hlam1 : lam ≤ 1 := (min_le_left _ _).trans ((hρg32 a).trans (by norm_num))
        nlinarith [mem_closedBall_zero_iff.mp v.2])⟩
      have hv_lt : ‖v_sc.1‖ < δ_fit h := by
        dsimp [v_sc]; rw [norm_smul, Real.norm_of_nonneg hlam0.le]
        have h1 : lam ≤ δ_min / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp v.2]
      exact hδfit h u (subset_closure hu) v_sc hv_lt
    · refine ⟨ρ_g a, hρg0 a, le_rfl, fun h u hu _ => ?_⟩
      exfalso; apply hne; refine ⟨h, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨(I₀ a).disc.core u, subset_closure.trans (hUin_cl_Uh h) hu, (I₀ a).disc.range_core_subset ⟨u, rfl⟩⟩
  choose lam hlam0 hlam_le hlam_fit using hLam_ex
  let Z_Cpre : Set M := ⋃ a, range (C_pre a).disc.framing
  have hZCpre_cl : IsClosed Z_Cpre :=
    hCpre_lf.isClosed_iUnion fun a => (isCompact_range (C_pre a).disc.framing.continuous).isClosed
  have hGuard (h : H) :
      ∃ (z_g0 : ℂ) (r_g : ℝ) (x_safe : Euc2),
        z_g0 = P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩ ∧
        0 < r_g ∧
        closedBall z_g0 r_g ⊆ P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∧
        (∃ hxs : x_safe ∈ OpenD2, P1.z_patch h ⟨x_safe, ball_subset_closedBall hxs⟩ ∉ closedBall z_g0 r_g) ∧
        Disjoint Z_Cpre
          ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
            (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall z_g0 r_g))) := by
    let T6 := P1.T6₁ h.1
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    let u₀C : ClosedD2 := ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩
    let z_g0 : ℂ := P1.z_patch h u₀C
    let U_zOpen : Set ℂ := P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
    have hUz_o : IsOpen U_zOpen := m2_04d1a_zPatch_isOpen_image P1 h isOpen_ball Subset.rfl
    have hzg0_mem : z_g0 ∈ U_zOpen := ⟨u₀C, P1.hu₀_open h, rfl⟩
    let x_safe : Euc2 := if P1.u₀ h = 0 then WithLp.toLp 2 ![1 / 2, 0] else 0
    have hxs_open : x_safe ∈ OpenD2 := by
      dsimp [x_safe]; split_ifs
      · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
        have h1 : ∑ i : Fin 2, ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) i‖ ^ 2 = (1 / 4 : ℝ) := by
          rw [Fin.sum_univ_two]; norm_num
        rw [h1, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      · exact mem_ball_self zero_lt_one
    have hxs_ne : x_safe ≠ P1.u₀ h := by
      dsimp [x_safe]; split_ifs with h0
      · rw [h0]; intro hEq
        have := congrArg (fun v : Euc2 => v 0) hEq; norm_num at this
      · exact Ne.symm h0
    let xsC : ClosedD2 := ⟨x_safe, ball_subset_closedBall hxs_open⟩
    have hzs_ne : P1.z_patch h xsC ≠ z_g0 := fun hEq =>
      hxs_ne (congrArg Subtype.val (P1.hz_inj h hEq))
    let ψ_pl : ℂ → M := fun z => T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z))
    have hUz_sub_rem2 : U_zOpen ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) := by
      rintro _ ⟨x, -, rfl⟩; exact (P1.hz_props h x).1
    have hψ_cont : ContinuousOn ψ_pl U_zOpen := by
      have hsrc (z : ℂ) (hz : z ∈ U_zOpen) : z ∈ r₃.surface.sites.planeChartSource :=
        fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hUz_sub_rem2 hz).2)
      have hpi_cont : ContinuousOn r₃.surface.sites.planeInclusion U_zOpen :=
        r₃.surface.sites.diffeoOn_planeInclusion.cont.mono hsrc
      have hpa_cont : ContinuousOn (r₃.surface.parametrization ∘ r₃.surface.sites.planeInclusion) U_zOpen :=
        r₃.surface.embeddingOn_parametrization.cont.comp hpi_cont fun z hz =>
          (r₃.surface.sites.planeInclusion_mem_surface_iff (hsrc z hz)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hUz_sub_rem2 hz).1).le)
      exact T6.smooth.continuousOn.comp hpa_cont fun z hz => by
        have hmem_img : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) ∈ r₃.surface.image :=
          ⟨_, (r₃.surface.sites.planeInclusion_mem_surface_iff (hsrc z hz)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hUz_sub_rem2 hz).1).le), rfl⟩
        have hmem_h2 : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) ∈
            ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support := by
          rw [(P1.dec₁ h.1).eq₃]; exact Tower.stage _ (r₃.body hmem_img)
        exact (subset_union_left.trans T6.base_sub) (cdxUltra3A_rich_h2_sub_tower P1 h hmem_h2)
    have hzg0_nZC : ψ_pl z_g0 ∉ Z_Cpre := by
      intro hmem
      obtain ⟨a, ha⟩ := mem_iUnion.mp hmem
      have hpt : ψ_pl z_g0 = (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
        rw [P1.hDpos3_hit0 h]
        change ψ_pl z_g0 = discCoreMap4D (P1.F_patch h) u₀C.1
        rw [discCoreMap4D_eq_core]
        exact ((P1.hz_props h u₀C).2).symm
      exact disjoint_left.mp (hCpre_D3 a h) ha (hpt ▸ ⟨_, rfl⟩)
    let U_good : Set ℂ := U_zOpen ∩ ψ_pl ⁻¹' Z_Cpreᶜ
    have hUgood_o : IsOpen U_good := hψ_cont.isOpen_inter_preimage hUz_o hZCpre_cl.isOpen_compl
    obtain ⟨ρ₁, hρ₁0, hρ₁_sub⟩ := Metric.isOpen_iff.mp hUgood_o z_g0 ⟨hzg0_mem, hzg0_nZC⟩
    let r_g : ℝ := min (ρ₁ / 2) (dist (P1.z_patch h xsC) z_g0 / 2)
    have hrg0 : 0 < r_g := lt_min (half_pos hρ₁0) (half_pos (dist_pos.mpr hzs_ne))
    have hBg_sub_good : closedBall z_g0 r_g ⊆ U_good :=
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ₁0))).trans hρ₁_sub
    refine ⟨z_g0, r_g, x_safe, rfl, hrg0, hBg_sub_good.trans inter_subset_left, ⟨hxs_open, ?_⟩, ?_⟩
    · intro hmem
      have hle : dist (P1.z_patch h xsC) z_g0 ≤ r_g := mem_closedBall.mp hmem
      linarith [min_le_right (ρ₁ / 2) (dist (P1.z_patch h xsC) z_g0 / 2), dist_pos.mpr hzs_ne]
    · rw [disjoint_left]
      rintro _ hZC ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact (hBg_sub_good hz).2 hZC
  choose z_g0 r_g x_safe hzg0_eq hrg0 hBg_sub_U hxs_ex hBg_disj_Cpre using hGuard
  exact ⟨ρ_g, s, lam, U_in, U_h, z_g0, r_g, x_safe,
    fun a => ⟨hρg0 a, hρg32 a⟩, hρg_ZB, hρg_Fp,
    fun a => ⟨hs_half a, hs_lt1 a⟩, hs_Obdy,
    hCountH, hUin_o, hUh_o, hBh_Uin, hUin_cl_Uh, hUh_cpt, hUh_pw, hUh_lf, hUh_disj_Obdy, hUh_mix,
    fun a => ⟨hlam0 a, hlam_le a⟩, hlam_fit,
    hzg0_eq, hrg0, hBg_sub_U, hxs_ex, hBg_disj_Cpre⟩

set_option maxHeartbeats 1800000 in
/-- Stage 2 helper: global pristine room-by-room push-down & patch sliding of `I_init` onto `P1.F_patch`. -/
private theorem close3A_p2_global_pushSlide
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    {b_pre : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) →
      FramedDiskBoundary M OG.obstacleWExt}
    (C_pre : ∀ a, SmoothCap4D (b_pre a))
    (rs : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → ℝ)
    (O_bdy : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → Set M)
    (hObdy_o : ∀ a, IsOpen (O_bdy a))
    (hZcut_cl : IsClosed (cdxUltra3A_richCutProtect P1 C_pre rs S_clean O_bdy))
    (hZcut_act : ∀ h, Disjoint (cdxUltra3A_richCutProtect P1 C_pre rs S_clean O_bdy) (cdxUltra3A_richActive P1 h))
    (hZcut_reg : ∀ h, cdxUltra3A_richCutProtect P1 C_pre rs S_clean O_bdy ∩ cdxUltra3A_richRootReg P1 h ⊆
      {(P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩})
    {b_in : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) →
      FramedDiskBoundary M OG.obstacleWExt}
    (I_init : ∀ a, SmoothCap4D (b_in a))
    (hIinit_inj : ∀ a, Injective (I_init a).disc.framing)
    (hIinit_pw : Pairwise fun a c => Disjoint (range (I_init a).disc.framing) (range (I_init c).disc.framing))
    (hIinit_lf : LocallyFinite fun a => range (I_init a).disc.framing)
    (hIinit_sub_Cpre : ∀ a, range (I_init a).disc.framing ⊆ range (C_pre a).disc.framing)
    (hIinit_bdy_sub : ∀ a, range (b_in a).map ⊆ O_bdy a)
    (U_in U_h : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set M)
    [Countable (P181S3PlusHdl P1.T6₁ P1.dec₁)]
    (hUin_o : ∀ h, IsOpen (U_in h)) (hUh_o : ∀ h, IsOpen (U_h h))
    (hBh_Uin : ∀ h, (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U_in h)
    (hUin_sub_Uh : ∀ h, U_in h ⊆ U_h h)
    (hUh_cpt : ∀ h, IsCompact (closure (U_h h)))
    (hUh_pw : Pairwise fun h₁ h₂ => Disjoint (U_h h₁) (U_h h₂))
    (hUh_lf : LocallyFinite U_h)
    (hUh_disj_Obdy : ∀ h, Disjoint (U_h h) (⋃ a, closure (O_bdy a)))
    (hFit_init : ∀ a h (u : ClosedD2), (I_init a).disc.core u ∈ U_in h →
      ∀ v : ClosedD2, (I_init a).disc.framing (u, v) ∈ U_h h)
    (z_g0 : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℂ)
    (r_g : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℝ)
    (x_safe : P181S3PlusHdl P1.T6₁ P1.dec₁ → Euc2)
    (hzg0_eq : ∀ h, z_g0 h = P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩)
    (hrg0 : ∀ h, 0 < r_g h)
    (hBg_sub_U : ∀ h, closedBall (z_g0 h) (r_g h) ⊆ P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
    (hxs_ex : ∀ h, ∃ hxs : x_safe h ∈ OpenD2,
      P1.z_patch h ⟨x_safe h, ball_subset_closedBall hxs⟩ ∉ closedBall (z_g0 h) (r_g h))
    (hBg_disj_Cpre : ∀ h, Disjoint (⋃ a, range (C_pre a).disc.framing)
      ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall (z_g0 h) (r_g h))))) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ I_fin : ∀ a : A, SmoothCap4D (b_in a),
      (∀ a, Injective (I_fin a).disc.framing) ∧
      (∀ a x, x ∈ cdxUltra3A_richCutProtect P1 C_pre rs S_clean O_bdy →
        x ∈ range (I_fin a).disc.framing → x ∈ range (I_init a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (I_fin a).disc.framing) (range (I_fin c).disc.framing)) ∧
      (∀ (h : H) (a : A), Disjoint (range (I_fin a).disc.core)
        ((P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1))) ∧
      (∀ (h : H) (a : A), {x : ClosedD2 | (I_fin a).disc.core x ∈ range (P1.F_patch h).core}.Finite) ∧
      (∀ (h : H) (a : A) (x : ClosedD2), (I_fin a).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
        ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = (I_fin a).disc.core x) ∧
      (∀ (h : H) (a : A) (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
        IsManifoldTransverseAt 4 (discCoreMap4D (I_fin a).disc)
          (fun w : Euc2 => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u) ∧
      (∀ (h : H) (a : A) (p : StandardHandle), (I_init a).disc.framing p ∈ U_h h ↔ (I_fin a).disc.framing p ∈ U_h h) ∧
      (∀ (a : A) (p : StandardHandle), (∀ h : H, (I_init a).disc.framing p ∉ U_h h) → (I_fin a).disc.framing p = (I_init a).disc.framing p) := by
  classical
  intro H A
  let Z_cut : Set M := cdxUltra3A_richCutProtect P1 C_pre rs S_clean O_bdy
  let B_h (h : H) : Set M := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
  let P_inv (a : A) (Ca : SmoothCap4D (b_in a)) : Prop :=
    Injective Ca.disc.framing ∧
    (∀ x ∈ Z_cut, x ∈ range Ca.disc.framing → x ∈ range (I_init a).disc.framing)
  let Done (h : H) (a : A) (Ca : SmoothCap4D (b_in a)) : Prop :=
    Disjoint (range Ca.disc.core) ((P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)) ∧
    {x : ClosedD2 | Ca.disc.core x ∈ range (P1.F_patch h).core}.Finite ∧
    (∀ x : ClosedD2, Ca.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
      ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = Ca.disc.core x) ∧
    (∀ (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D Ca.disc)
        (fun w : Euc2 => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
  have hEmptyDone (h : H) (a : A) (Ca : SmoothCap4D (b_in a))
      (hDisj : Disjoint (range Ca.disc.framing) (U_h h)) : Done h a Ca := by
    have hDisjB : Disjoint (range Ca.disc.core) (B_h h) :=
      hDisj.mono Ca.disc.range_core_subset ((hBh_Uin h).trans (hUin_sub_Uh h))
    have hAbv_sub : (P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆ B_h h := by
      refine image_mono ?_; rw [(P1.dec₁ h.1).eq₃, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
    have hR3_sub : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ B_h h := by
      refine image_mono ?_; rw [(P1.dec₁ h.1).eq₃, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_left
    have hFp_sub : range (P1.F_patch h).core ⊆ B_h h :=
      (cdxS2P2_rich_patch_core_interior P1 h).trans (image_mono (Tower.nostrict _))
    refine ⟨hDisjB.mono_right hAbv_sub, ?_, ?_, ?_⟩
    · have hemp : {x : ClosedD2 | Ca.disc.core x ∈ range (P1.F_patch h).core} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => disjoint_left.mp hDisjB ⟨x, rfl⟩ (hFp_sub hx)
      rw [hemp]; exact finite_empty
    · intro x hx; exact (disjoint_left.mp hDisjB ⟨x, rfl⟩ (hR3_sub hx)).elim
    · intro x u hu hEq
      have hmem : Ca.disc.core x ∈ range (P1.F_patch h).core := by
        refine ⟨⟨u, ball_subset_closedBall hu⟩, ?_⟩
        rw [← discCoreMap4D_eq_core (P1.F_patch h), ← discCoreMap4D_eq_core Ca.disc]
        exact hEq.symm
      exact (disjoint_left.mp hDisjB ⟨x, rfl⟩ (hFp_sub hmem)).elim
  have hSameDone (h : H) (a : A) (Ca Cb : SmoothCap4D (b_in a))
      (hIff : ∀ p, Ca.disc.framing p ∈ U_h h ↔ Cb.disc.framing p ∈ U_h h)
      (hEqIn : ∀ p, Ca.disc.framing p ∈ U_h h → Cb.disc.framing p = Ca.disc.framing p)
      (hD : Done h a Ca) : Done h a Cb := by
    have hCoreEq (x : ClosedD2) (hx : Cb.disc.core x ∈ B_h h) : Cb.disc.core x = Ca.disc.core x := by
      have hU : Cb.disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_h h :=
        hUin_sub_Uh h (hBh_Uin h hx)
      exact hEqIn (x, ⟨0, mem_closedBall_self zero_le_one⟩) ((hIff _).mpr hU)
    have hAbv_sub : (P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆ B_h h := by
      refine image_mono ?_; rw [(P1.dec₁ h.1).eq₃, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
    have hR3_sub : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ B_h h := by
      refine image_mono ?_; rw [(P1.dec₁ h.1).eq₃, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_left
    have hFp_sub : range (P1.F_patch h).core ⊆ B_h h :=
      (cdxS2P2_rich_patch_core_interior P1 h).trans (image_mono (Tower.nostrict _))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]; rintro _ ⟨x, rfl⟩ hx
      exact disjoint_left.mp hD.1 ⟨x, (hCoreEq x (hAbv_sub hx)).symm⟩ hx
    · refine hD.2.1.subset fun x hx => ?_
      change Ca.disc.core x ∈ range (P1.F_patch h).core
      rwa [← hCoreEq x (hFp_sub hx)]
    · intro x hx
      have he := hCoreEq x (hR3_sub hx)
      rw [he] at hx ⊢
      exact hD.2.2.1 x hx
    · intro x u hu
      by_cases hhit : discCoreMap4D Cb.disc x.1 = (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0))
      · have hB : Cb.disc.core x ∈ B_h h := by
          rw [← discCoreMap4D_eq_core, hhit]
          exact hFp_sub ⟨⟨u, ball_subset_closedBall hu⟩, (discCoreMap4D_eq_core (P1.F_patch h) _).symm⟩
        have hUa : Ca.disc.core x ∈ U_h h :=
          (hIff (x, ⟨0, mem_closedBall_self zero_le_one⟩)).mpr (hUin_sub_Uh h (hBh_Uin h hB))
        have hx_open : x.1 ∈ OpenD2 := by
          rw [mem_ball_zero_iff]; by_contra hn
          have h1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hn)
          have hpa : (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ attachingRegion :=
            mem_sphere_zero_iff_norm.mpr h1
          have hO : Ca.disc.core x ∈ O_bdy a := by
            have := Ca.disc.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hpa⟩
            exact hIinit_bdy_sub a ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hpa⟩, this.symm⟩
          exact disjoint_left.mp (hUh_disj_Obdy h) hUa (mem_iUnion.mpr ⟨a, subset_closure hO⟩)
        let Wx : Set Euc2 := OpenD2 ∩ (discCoreMap4D Ca.disc) ⁻¹' U_h h
        have hWx_o : IsOpen Wx :=
          isOpen_ball.inter ((hUh_o h).preimage (Ca.disc.contMDiff_extMap.continuous.comp
            (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))))
        have hx_Wx : x.1 ∈ Wx := ⟨hx_open, by
          change discCoreMap4D Ca.disc x.1 ∈ U_h h
          rwa [discCoreMap4D_eq_core]⟩
        have hEv : discCoreMap4D Ca.disc =ᶠ[𝓝 x.1] discCoreMap4D Cb.disc := by
          filter_upwards [hWx_o.mem_nhds hx_Wx] with y hy
          let yC : ClosedD2 := ⟨y, ball_subset_closedBall hy.1⟩
          have hyU : Ca.disc.framing (yC, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_h h := by
            change Ca.disc.core yC ∈ U_h h
            rw [← discCoreMap4D_eq_core]; exact hy.2
          rw [discCoreMap4D_eq_core Ca.disc yC, discCoreMap4D_eq_core Cb.disc yC]
          exact (hEqIn (yC, ⟨0, mem_closedBall_self zero_le_one⟩) hyU).symm
        exact close3A_transv_congr_left hEv (hD.2.2.2 x u hu)
      · intro hEq; exact (hhit hEq).elim
  have hLocal :
      ∀ (h : H) (J : Finset A) (C : ∀ a : {a // a ∈ J}, SmoothCap4D (b_in a.1)),
        (∀ a, P_inv a.1 (C a)) →
        (∀ a j p, (I_init a.1).disc.framing p ∈ U_h j ↔ (C a).disc.framing p ∈ U_h j) →
        (∀ a p, (I_init a.1).disc.framing p ∈ U_h h → (C a).disc.framing p = (I_init a.1).disc.framing p) →
        Pairwise (fun a b => Disjoint (range (C a).disc.framing) (range (C b).disc.framing)) →
        ∃ C' : ∀ a : {a // a ∈ J}, SmoothCap4D (b_in a.1),
          (∀ a, P_inv a.1 (C' a)) ∧
          Pairwise (fun a b => Disjoint (range (C' a).disc.framing) (range (C' b).disc.framing)) ∧
          (∀ a, Done h a.1 (C' a)) ∧
          (∀ a p, (C a).disc.framing p ∉ U_h h → (C' a).disc.framing p = (C a).disc.framing p) ∧
          (∀ a p, (C a).disc.framing p ∈ U_h h → (C' a).disc.framing p ∈ U_h h) := by
    intro h J C hP hRoomIff hPrist hPwC
    let T6 := P1.T6₁ h.1
    let d := P1.dec₁ h.1
    let T_h : Tower := d.h₂ h.2.1 h.2.2.1
    let r₃ := d.r₃ h.2.1 h.2.2.1
    let h₃ := d.h₃ h.2.1 h.2.2.1
    let nJ : ℕ := Fintype.card {a // a ∈ J}
    let eJ : Fin nJ ≃ {a // a ∈ J} := (Fintype.equivFin {a // a ∈ J}).symm
    let Bg : Set M := T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall (z_g0 h) (r_g h)))
    let O_batch : Set M := ⋃ i : Fin nJ, O_bdy (eJ i).1
    let Z_prot : Set M := Z_cut ∪ Bg
    have hTeq : T_h = Tower.attach r₃ h₃ := d.eq₃ h.2.1 h.2.2.1
    have hBg_sub_rem2 : closedBall (z_g0 h) (r_g h) ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) :=
      (hBg_sub_U h).trans (by rintro _ ⟨x, -, rfl⟩; exact (P1.hz_props h x).1)
    have hBg_cpt : IsCompact Bg := by
      have hsrc : closedBall (z_g0 h) (r_g h) ⊆ r₃.surface.sites.planeChartSource := fun z hz =>
        fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub_rem2 hz).2)
      have h1 := (isCompact_closedBall (z_g0 h) (r_g h)).image_of_continuousOn
        (r₃.surface.sites.diffeoOn_planeInclusion.cont.mono hsrc)
      have h2 := h1.image_of_continuousOn (r₃.surface.embeddingOn_parametrization.cont.mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact (r₃.surface.sites.planeInclusion_mem_surface_iff (hsrc hz)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub_rem2 hz).1).le)))
      exact h2.image_of_continuousOn (T6.smooth.continuousOn.mono (by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hmem_img : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) ∈ r₃.surface.image :=
          ⟨_, (r₃.surface.sites.planeInclusion_mem_surface_iff (hsrc hz)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub_rem2 hz).1).le), rfl⟩
        have hmem_h2 : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) ∈ T_h.support := by
          rw [hTeq]; exact Tower.stage _ (r₃.body hmem_img)
        exact (subset_union_left.trans T6.base_sub) (cdxUltra3A_rich_h2_sub_tower P1 h hmem_h2)))
    have hZprot_cl : IsClosed Z_prot := hZcut_cl.union hBg_cpt.isClosed
    have hBg_sub_reg : Bg ⊆ cdxUltra3A_richRootReg P1 h := by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites
        (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub_rem2 hz).2)
      exact mem_image_of_mem _ (mem_image_of_mem _
        ((r₃.surface.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp (hBg_sub_rem2 hz).1)))
    have hD0_in_Bg : (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ Bg := by
      rw [P1.hDpos3_hit0 h]
      let u₀C : ClosedD2 := ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩
      have hcore : (P1.F_patch h).extMap (euc2ProdToEuc4 (P1.u₀ h, 0)) = (P1.F_patch h).core u₀C :=
        discCoreMap4D_eq_core (P1.F_patch h) u₀C
      rw [hcore, (P1.hz_props h u₀C).2, ← hzg0_eq h]
      exact ⟨_, ⟨_, ⟨z_g0 h, mem_closedBall_self (hrg0 h).le, rfl⟩, rfl⟩, rfl⟩
    have hBg_sub_Uh : Bg ⊆ U_h h :=
      (hBg_sub_reg.trans (cdxUltra3A_richRootReg_sub_h2 P1 h)).trans ((hBh_Uin h).trans (hUin_sub_Uh h))
    have hC_disj_Bg (i : Fin nJ) : Disjoint (range (C (eJ i)).disc.framing) Bg := by
      rw [disjoint_left]; rintro x ⟨p, rfl⟩ hxBg
      have hp_init : (I_init (eJ i).1).disc.framing p ∈ U_h h := (hRoomIff (eJ i) h p).mpr (hBg_sub_Uh hxBg)
      rw [hPrist (eJ i) p hp_init] at hxBg
      exact disjoint_left.mp (hBg_disj_Cpre h)
        (mem_iUnion.mpr ⟨(eJ i).1, hIinit_sub_Cpre (eJ i).1 ⟨p, rfl⟩⟩) hxBg
    have hFit_C (i : Fin nJ) (u : ClosedD2) (hu : (C (eJ i)).disc.core u ∈ U_in h) (v : ClosedD2) :
        (C (eJ i)).disc.framing (u, v) ∈ U_h h := by
      have hp0_init : (I_init (eJ i).1).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_h h :=
        (hRoomIff (eJ i) h (u, ⟨0, mem_closedBall_self zero_le_one⟩)).mpr (hUin_sub_Uh h hu)
      have hu_init : (I_init (eJ i).1).disc.core u ∈ U_in h := by
        change (I_init (eJ i).1).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_in h
        rwa [← hPrist (eJ i) (u, ⟨0, mem_closedBall_self zero_le_one⟩) hp0_init]
      exact (hRoomIff (eJ i) h (u, v)).mp (hFit_init (eJ i).1 h u hu_init v)
    have hT_sub_W : T_h.support ⊆ T6.W :=
      (cdxUltra3A_rich_h2_sub_tower P1 h).trans (subset_union_left.trans T6.base_sub)
    have hR3_sub_Th : r₃.surface.image ⊆ T_h.support := by
      rw [hTeq]; exact r₃.body.trans (Tower.stage h₃)
    have hZ_disj_act : Disjoint (closure Z_prot) (T6.Φ '' p1bStep2_towerActiveAboveRoot T_h) := by
      rw [hZprot_cl.closure_eq, disjoint_union_left]
      refine ⟨hZcut_act h, ?_⟩
      rw [disjoint_left]; rintro _ hbg ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hBg_sub_reg hbg
      have hwW : w ∈ T6.W := by
        rcases hw with ⟨s_pt, hs_pt, rfl⟩
        exact hT_sub_W (hR3_sub_Th ⟨s_pt, hs_pt.1.1, rfl⟩)
      have hyW : y ∈ T6.W := hT_sub_W (by
        have ha : y ∈ p1bStep2_towerAboveRoot T_h :=
          p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h) hy
        rw [hTeq, p1bStep2_towerAboveRoot_support_eq]
        exact Or.inr (hTeq ▸ ha))
      have hwy : w = y := T6.injective hwW hyW hwEq
      have hAdm3 : (Tower.attach r₃ h₃).Admissible := hTeq ▸ cdxUltra3A_rich_h2_adm P1 h
      exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃ h₃ hAdm3)
        hw (hwy ▸ (hTeq ▸ p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h) hy))
    have hZ_disj_pl : Disjoint (closure Z_prot)
        (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
          ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall (z_g0 h) (r_g h))))) := by
      rw [hZprot_cl.closure_eq, disjoint_left]
      rintro x hx ⟨_, ⟨_, ⟨z, ⟨hz_pl, hz_nBg⟩, rfl⟩, rfl⟩, rfl⟩
      have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites hz_pl.2
      have hreg : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z)) ∈
          cdxUltra3A_richRootReg P1 h :=
        mem_image_of_mem _ (mem_image_of_mem _
          ((r₃.surface.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz_pl.1)))
      have hxBg : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z)) ∈ Bg := by
        rcases hx with hzc | hbg
        · have hEq0 := hZcut_reg h ⟨hzc, hreg⟩
          rw [Set.mem_singleton_iff] at hEq0
          exact hEq0 ▸ hD0_in_Bg
        · exact hbg
      obtain ⟨_, ⟨_, ⟨z', hz', rfl⟩, rfl⟩, hEq⟩ := hxBg
      have hsrc' := fplus06c2_rem34_sub_chart r₃.surface.sites
        (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub_rem2 hz').2)
      have hz_surf : r₃.surface.sites.planeInclusion z ∈ r₃.surface.sites.surface :=
        (r₃.surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz_pl.1).le)
      have hz'_surf : r₃.surface.sites.planeInclusion z' ∈ r₃.surface.sites.surface :=
        (r₃.surface.sites.planeInclusion_mem_surface_iff hsrc').mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub_rem2 hz').1).le)
      have hEq1 := T6.injective
        (hT_sub_W (hR3_sub_Th ⟨_, hz'_surf, rfl⟩))
        (hT_sub_W (hR3_sub_Th ⟨_, hz_surf, rfl⟩)) hEq
      have hEq2 := r₃.surface.embeddingOn_parametrization.injOn hz'_surf hz_surf hEq1
      have hEq3 := r₃.surface.sites.diffeoOn_planeInclusion.injOn hsrc' hsrc hEq2
      exact hz_nBg (hEq3 ▸ hz')
    have hZ_disj_tor (p : ScaledDisk) (hp : p ∈ r₃.surface.sites.sites) :
        Disjoint (closure Z_prot)
          (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
            (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
      rw [hZprot_cl.closure_eq, disjoint_left]
      rintro x hx ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hsrc_t : torusParam w ∈ torusChartSource := fun ⟨a, ha, hEq⟩ => hw.2 ⟨a, ha,
        torusParam_eq_of_interior
          (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
          hw.1 hEq⟩
      have hax : torusParam w ∉ axes := by
        have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
      have hreg : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.torusInclusion p (torusParam w))) ∈
          cdxUltra3A_richRootReg P1 h :=
        mem_image_of_mem _ (mem_image_of_mem _ ((r₃.surface.sites.torusInclusion_regularInterior hp hsrc_t).mpr hax))
      have hxBg : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.torusInclusion p (torusParam w))) ∈ Bg := by
        rcases hx with hzc | hbg
        · have hEq0 := hZcut_reg h ⟨hzc, hreg⟩
          rw [Set.mem_singleton_iff] at hEq0
          exact hEq0 ▸ hD0_in_Bg
        · exact hbg
      obtain ⟨_, ⟨_, ⟨z', hz', rfl⟩, rfl⟩, hEq⟩ := hxBg
      have hsrc' := fplus06c2_rem34_sub_chart r₃.surface.sites
        (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub_rem2 hz').2)
      have hz'_surf : r₃.surface.sites.planeInclusion z' ∈ r₃.surface.sites.surface :=
        (r₃.surface.sites.planeInclusion_mem_surface_iff hsrc').mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub_rem2 hz').1).le)
      have ht_surf : r₃.surface.sites.torusInclusion p (torusParam w) ∈ r₃.surface.sites.surface :=
        r₃.surface.sites.torusInclusion_mem_surface hp hsrc_t
      have hEq1 := T6.injective
        (hT_sub_W (hR3_sub_Th ⟨_, hz'_surf, rfl⟩))
        (hT_sub_W (hR3_sub_Th ⟨_, ht_surf, rfl⟩)) hEq
      have hEq2 := r₃.surface.embeddingOn_parametrization.injOn hz'_surf ht_surf hEq1
      obtain ⟨y, hy_ann, hz'_eq, _⟩ := r₃.surface.sites.exists_seam_coordinates hp hsrc' hsrc_t hEq2
      have hy_disk : y ∈ closedDisk 2 := closedDisk_mem.mpr (openSeamAnnulus_closedSeamAnnulus hy_ann).2
      exact (hBg_sub_rem2 hz').2 (mem_iUnion₂.mpr ⟨p, hp, y, hy_disk, hz'_eq.symm⟩)
    have hObdy_Z : O_batch ⊆ Z_prot := by
      rintro x hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨(eJ i).1, subset_closure hi⟩)))
    have hK_Z : OG.obstacleWExt ⊆ Z_prot :=
      fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
    have hBdy_disj_T (i : Fin nJ) : Disjoint (range (b_in (eJ i).1).map) (B_h h) :=
      (hUh_disj_Obdy h).symm.mono
        ((hIinit_bdy_sub (eJ i).1).trans (subset_closure.trans (subset_iUnion (fun a => closure (O_bdy a)) (eJ i).1)))
        ((hBh_Uin h).trans (hUin_sub_Uh h))
    obtain ⟨hxs_open, hxs_nBg⟩ := hxs_ex h
    obtain ⟨C_loc, hCloc_inj, hCloc_pw, hCloc_out, hCloc_in, hCloc_Z, hCloc_abv, hCloc_good,
        hCloc_hits, hCloc_tr⟩ :=
      m2_04d1a_singleHandle_pushDown_and_slide P.orient OG.isClosed_obstacleWExt
        T6.openW T6.smooth T6.injective T6.regular
        T_h r₃ h₃ hTeq (cdxUltra3A_rich_h2_adm P1 h) hT_sub_W
        (P1.F_patch h) (P1.z_patch h) (P1.hF_inj h) (P1.hz_cont h) (P1.hz_inj h)
        (P1.hz_props h) (P1.hF_transv_of_plane h)
        (z_g0 h) (hrg0 h) hBg_sub_rem2 (x_safe h) hxs_open hxs_nBg
        (fun i => C (eJ i)) (fun i => (hP (eJ i)).1)
        (fun _ _ hne => hPwC (eJ.injective.ne hne)) hC_disj_Bg
        (hUin_o h) (hUh_o h) (hUin_sub_Uh h) (hBh_Uin h) hFit_C
        (isOpen_iUnion fun i => hObdy_o (eJ i).1)
        (fun i => (hIinit_bdy_sub (eJ i).1).trans (subset_iUnion (fun j => O_bdy (eJ j).1) i))
        hObdy_Z hK_Z subset_union_right hZ_disj_act hZ_disj_pl hZ_disj_tor hBdy_disj_T
    let C' (a : {a // a ∈ J}) : SmoothCap4D (b_in a.1) :=
      (eJ.apply_symm_apply a) ▸ C_loc (eJ.symm a)
    have hC'_fr (a : {a // a ∈ J}) : (C' a).disc.framing = (C_loc (eJ.symm a)).disc.framing := by
      have htr : ∀ (u v : {a // a ∈ J}) (eq : u = v) (X : SmoothCap4D (b_in u.1)),
          (eq ▸ X : SmoothCap4D (b_in v.1)).disc.framing = X.disc.framing := by
        rintro _ _ rfl _; rfl
      exact htr (eJ (eJ.symm a)) a (eJ.apply_symm_apply a) (C_loc (eJ.symm a))
    have hC'_core (a : {a // a ∈ J}) : (C' a).disc.core = (C_loc (eJ.symm a)).disc.core :=
      ContinuousMap.ext fun u => congrFun (congrArg DFunLike.coe (hC'_fr a)) (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hC'_core4 (a : {a // a ∈ J}) : discCoreMap4D (C' a).disc = discCoreMap4D (C_loc (eJ.symm a)).disc := by
      have htr : ∀ (u v : {a // a ∈ J}) (eq : u = v) (X : SmoothCap4D (b_in u.1)),
          discCoreMap4D (eq ▸ X : SmoothCap4D (b_in v.1)).disc = discCoreMap4D X.disc := by
        rintro _ _ rfl _; rfl
      exact htr (eJ (eJ.symm a)) a (eJ.apply_symm_apply a) (C_loc (eJ.symm a))
    have hFp_sub_r3 : range (P1.F_patch h).core ⊆ T6.Φ '' r₃.surface.image := by
      rintro _ ⟨x, rfl⟩
      rw [(P1.hz_props h x).2]
      have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites
        (fplus06c2_rem2_sub_rem34 r₃.surface.sites (P1.hz_props h x).1.2)
      exact ⟨_, ⟨_, (r₃.surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (P1.hz_props h x).1.1).le), rfl⟩, rfl⟩
    refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨by rw [hC'_fr a]; exact hCloc_inj (eJ.symm a), fun x hxZ hxR => ?_⟩
      rw [hC'_fr a] at hxR
      have hxC : x ∈ range (C (eJ (eJ.symm a))).disc.framing := hCloc_Z (eJ.symm a) x (Or.inl hxZ) hxR
      rw [eJ.apply_symm_apply a] at hxC
      exact (hP a).2 x hxZ hxC
    · intro a b hne
      change Disjoint (range (C' a).disc.framing) (range (C' b).disc.framing)
      rw [hC'_fr a, hC'_fr b]; exact hCloc_pw (eJ.symm.injective.ne hne)
    · intro a
      refine ⟨by rw [hC'_core a]; exact hCloc_abv (eJ.symm a),
        (hCloc_good (eJ.symm a)).1.subset (fun x hx => by
          change (C_loc (eJ.symm a)).disc.core x ∈ T6.Φ '' r₃.surface.image
          rw [← hC'_core a]; exact hFp_sub_r3 hx),
        fun x hx => by rw [hC'_core a] at hx ⊢; exact hCloc_hits (eJ.symm a) x hx,
        fun x u hu => by rw [hC'_core4 a]; exact hCloc_tr (eJ.symm a) x u hu⟩
    · intro a p hp
      have hp' : (C (eJ (eJ.symm a))).disc.framing p ∉ U_h h := by rwa [eJ.apply_symm_apply a]
      have h1 := hCloc_out (eJ.symm a) p hp'
      have h2 : (C' a).disc.framing p = (C_loc (eJ.symm a)).disc.framing p :=
        congrFun (congrArg DFunLike.coe (hC'_fr a)) p
      rw [h2, h1, eJ.apply_symm_apply a]
    · intro a p hp
      have hp' : (C (eJ (eJ.symm a))).disc.framing p ∈ U_h h := by rwa [eJ.apply_symm_apply a]
      have h2 : (C' a).disc.framing p = (C_loc (eJ.symm a)).disc.framing p :=
        congrFun (congrArg DFunLike.coe (hC'_fr a)) p
      rw [h2]; exact hCloc_in (eJ.symm a) p hp'
  obtain ⟨I_fin, hIfin_P, hIfin_pw, hIfin_done, hIfin_roomIff, hIfin_outFix⟩ :=
    cdxS2P2_pristine_room_local_to_global
      (fun a : A => SmoothCap4D (b_in a)) (fun a Ca p => Ca.disc.framing p)
      U_h hUh_pw hUh_lf hUh_cpt
      I_init (fun a => isCompact_range (I_init a).disc.framing.continuous) hIinit_lf hIinit_pw
      P_inv (fun a => ⟨hIinit_inj a, fun _ _ hx => hx⟩)
      Done hEmptyDone hSameDone hLocal
  exact ⟨I_fin, fun a => (hIfin_P a).1, fun a => (hIfin_P a).2, hIfin_pw,
    fun h a => (hIfin_done h a).1, fun h a => (hIfin_done h a).2.1,
    fun h a => (hIfin_done h a).2.2.1, fun h a => (hIfin_done h a).2.2.2,
    hIfin_roomIff, hIfin_outFix⟩

set_option maxHeartbeats 1800000 in
/-- **Unconditional Closure of Rich Step-1 Piece 2 (`P1BStep3P181S3_S1_Piece2Rich`)**:
Combines `CdxUltra3A_41`, `CdxUltra3A_42`, `close3A_p2_prep_rooms_and_guard`,
`close3A_p2_global_pushSlide`, `CdxS2P2_27`, `CdxS2P2_28`, and `CdxS2P2_23` + `CdxS2P2_22` +
`CdxUltra3A_23` to close `P1BStep3P181S3_S1_Piece2Rich` unconditionally! -/
theorem close3A_p2_rich_uncond : P1BStep3P181S3_S1_Piece2Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD hSmix
  classical
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let ZB : Set M := ⋃ k, (P1.T6₁ k).baseCarrier
  let ZR : Set M := ⋃ k, cdxS2P2_rich_baseRest P1 k
  let ZS : Set M := ⋃ a : (Σ k, (P1.dec₁ k).r₁.Outlet), (S_clean a.1 a.2).closedCarrier
  let ZE : Set M := ⋃ h : H, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core
  -- Step 1: Inactive-base-free embedded plus caps `C_pre`:
  obtain ⟨scale, rs, hs0, hs32, C_pre, hRs, hCpre_inj, hCpre_pw, hCpre_lf,
      hCpre_S, hCpre_A1, hCpre_D3, hCpre_bdyFor, hCpre_mix, hCpre_ann, hCpre_rest, _⟩ :=
    cdxUltra3A_rich_embedded_caps_inactiveBase P1 hCol S_clean hScap hSmix
  let b_pre (a : A) : FramedDiskBoundary M OG.obstacleWExt :=
    (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a)
  let r₀ (a : A) : ℝ := (rs a + 1) / 2
  have hr₀_pos (a : A) : 0 < r₀ a := by dsimp [r₀]; linarith [(hRs a).1]
  have hr₀_ge (a : A) : 1 / 2 ≤ r₀ a := by dsimp [r₀]; linarith [(hRs a).1]
  have hr₀_lt1 (a : A) : r₀ a < 1 := by dsimp [r₀]; linarith [(hRs a).2]
  have hr₀_ge_rs (a : A) : rs a ≤ r₀ a := by dsimp [r₀]; linarith [(hRs a).2]
  -- Step 2: Cut inner caps `I₀`, boundary rooms `O_bdy`, and closed static protection `Z_cut`:
  obtain ⟨bᵢ0, I₀, ρ₀, O_bdy, hρ₀, hI₀_ext, hI₀_sub, hI₀_inj, hI₀_pw,
      hObdy_o, hObdy_sub, hObdy_lf, _hObdy_cpt, hObdy_disj_ZB,
      hZcut_cl, hZcut_act, hZcut_reg⟩ :=
    cdxUltra3A_richCutProtect_props P1 C_pre rs hCol S_clean hSfor hSmix scale hRs hCpre_ann
      hCpre_inj hCpre_pw hCpre_mix
  let Z_cut : Set M := cdxUltra3A_richCutProtect P1 C_pre rs S_clean O_bdy
  -- Step 3: Guard budgets, seam radii, handle rooms, fitting shrink `lam`, guard balls:
  obtain ⟨ρ_g, s, lam, U_in, U_h, z_g0, r_g, x_safe,
      hρg_bnd, hρg_ZB, hρg_Fp, hs_bnd, hs_Obdy,
      hCountH, hUin_o, hUh_o, hBh_Uin, hUin_cl_Uh, hUh_cpt, hUh_pw, hUh_lf, hUh_disj_Obdy, hUh_mix,
      hlam_bnd, hlam_fit, hzg0_eq, hrg0, hBg_sub_U, hxs_ex, hBg_disj_Cpre⟩ :=
    close3A_p2_prep_rooms_and_guard P1 hCol C_pre hCpre_lf hCpre_D3 I₀ O_bdy
      hObdy_o hObdy_sub hObdy_lf hObdy_disj_ZB
  haveI : Countable H := hCountH
  have hlam0 (a : A) : 0 < lam a := (hlam_bnd a).1
  have hlam32 (a : A) : lam a ≤ 1 / 32 := (hlam_bnd a).2.trans (hρg_bnd a).2
  let b_in (a : A) : FramedDiskBoundary M OG.obstacleWExt :=
    (bᵢ0 a).subDisc (α := 0) (by norm_num) (hlam0 a) (hlam32 a)
  let I_init (a : A) : SmoothCap4D (b_in a) :=
    (I₀ a).subCap (α := 0) (by norm_num) (hlam0 a) (hlam32 a)
  have hIinit_fr (a : A) (p : StandardHandle) :
      (I_init a).disc.framing p = (I₀ a).disc.extMap (euc2ProdToEuc4 (p.1.1, lam a • p.2.1)) :=
    fplus06c1_subCap_zero_framing (I₀ a) (hlam0 a) (hlam32 a)
  have hIinit_sub_I0 (a : A) : range (I_init a).disc.framing ⊆ range (I₀ a).disc.framing := by
    rintro _ ⟨p, rfl⟩
    rw [hIinit_fr]
    let q : StandardHandle := (p.1, ⟨lam a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hlam0 a).le]
      have hlam1 : lam a ≤ 1 := (hlam32 a).trans (by norm_num)
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨q, (I₀ a).disc.extMap_eq q⟩
  have hIinit_sub_Cpre (a : A) : range (I_init a).disc.framing ⊆ range (C_pre a).disc.framing :=
    (hIinit_sub_I0 a).trans (hI₀_sub a)
  have hIinit_core (a : A) (u : ClosedD2) : (I_init a).disc.core u = (I₀ a).disc.core u := by
    change (I_init a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hIinit_fr, smul_zero]; exact discCoreMap4D_eq_core (I₀ a).disc u
  have hIinit_bdy_sub (a : A) : range (b_in a).map ⊆ O_bdy a := by
    rintro _ ⟨p, rfl⟩
    rw [← (I_init a).disc.agrees_boundary p, hIinit_fr]
    let q : StandardHandle := (p.1.1, ⟨lam a • p.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hlam0 a).le]
      have hlam1 : lam a ≤ 1 := (hlam32 a).trans (by norm_num)
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2])⟩)
    rw [show euc2ProdToEuc4 (p.1.1.1, lam a • p.1.2.1) = handleToEuc4 q from rfl, (I₀ a).disc.extMap_eq]
    exact hs_Obdy a q (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hs_bnd a).2.le)
  have hIinit_ann (a : A) (p : StandardHandle) :
      (I_init a).disc.framing p = (C_pre a).disc.extMap (euc2ProdToEuc4 (r₀ a • p.1.1, (ρ₀ a * lam a) • p.2.1)) := by
    rw [hIinit_fr, hI₀_ext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  have hIinit_outer_Obdy (a : A) (p : StandardHandle) (hp : s a ≤ ‖(p.1 : Euc2)‖) :
      (I_init a).disc.framing p ∈ O_bdy a := by
    rw [hIinit_fr]
    let q : StandardHandle := (p.1, ⟨lam a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hlam0 a).le]
      have hlam1 : lam a ≤ 1 := (hlam32 a).trans (by norm_num)
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    rw [show euc2ProdToEuc4 (p.1.1, lam a • p.2.1) = handleToEuc4 q from rfl, (I₀ a).disc.extMap_eq]
    exact hs_Obdy a q hp
  -- Step 4: Global push-down & slide (`close3A_p2_global_pushSlide`) → `I_fin`:
  obtain ⟨I_fin, hIfin_inj, hIfin_Z, hIfin_pw, hIfin_abv, hIfin_fin, hIfin_hits, hIfin_tr,
      hIfin_roomIff, hIfin_outFix⟩ :=
    close3A_p2_global_pushSlide P1 S_clean C_pre rs O_bdy hObdy_o hZcut_cl hZcut_act hZcut_reg
      I_init (fun a => close3A_subCap0_inj (I₀ a) (hI₀_inj a) (hlam0 a) (hlam32 a))
      (fun _ _ hne => (hI₀_pw hne).mono (hIinit_sub_I0 _) (hIinit_sub_I0 _))
      (hCpre_lf.subset hIinit_sub_Cpre) hIinit_sub_Cpre hIinit_bdy_sub
      U_in U_h hUin_o hUh_o hBh_Uin (fun h => subset_closure.trans (hUin_cl_Uh h))
      hUh_cpt hUh_pw hUh_lf hUh_disj_Obdy
      (fun a h u hu v => by rw [hIinit_core] at hu; rw [hIinit_fr]; exact hlam_fit a h u hu v)
      z_g0 r_g x_safe hzg0_eq hrg0 hBg_sub_U hxs_ex hBg_disj_Cpre
  -- Step 5: Mixed chain `(3, 5)`, `LocallyFinite`, protection & core-in-patch properties of `I_fin`:
  have hIfin_mix (a : A) (x : M) (hx : x ∈ range (I_fin a).disc.framing) :
      P1BStep3MixedChain r ε 3 5 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    obtain ⟨p, rfl⟩ := hx
    by_cases hIn : ∃ h : H, (I_init a).disc.framing p ∈ U_h h
    · obtain ⟨h, hh⟩ := hIn
      have hh' : (I_fin a).disc.framing p ∈ U_h h := (hIfin_roomIff h a p).mp hh
      exact p1bStep3_mixedChain_jump
        (hCpre_mix a _ (hIinit_sub_Cpre a ⟨p, rfl⟩))
        (hUh_mix h _ hh) (hUh_mix h _ hh')
    · push Not at hIn
      rw [hIfin_outFix a p hIn]
      exact p1bStep3_mixedChain_mono le_rfl (by omega) (hCpre_mix a _ (hIinit_sub_Cpre a ⟨p, rfl⟩))
  have hIfin_lf : LocallyFinite fun a => range (I_fin a).disc.framing :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 5) (by omega) (by omega)
      (fun k a => range (I_fin ⟨k, a⟩).disc.framing) (fun k a => hIfin_mix ⟨k, a⟩)
  have hIfin_disj_Z (a : A) (Z₀ : Set M) (hZ₀_sub : Z₀ ⊆ Z_cut)
      (hInit_disj : Disjoint (range (I_init a).disc.framing) Z₀) :
      Disjoint (range (I_fin a).disc.framing) Z₀ :=
    disjoint_left.mpr fun x hxR hxZ =>
      disjoint_left.mp hInit_disj (hIfin_Z a x (hZ₀_sub hxZ) hxR) hxZ
  have hIfin_disj_ZR (a : A) : Disjoint (range (I_fin a).disc.framing) ZR :=
    hIfin_disj_Z a ZR (fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
      ((hCpre_rest a).mono_left (hIinit_sub_Cpre a))
  have hIfin_disj_ZS (a : A) : Disjoint (range (I_fin a).disc.framing) ZS :=
    hIfin_disj_Z a ZS (fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
      ((disjoint_iUnion_right.mpr fun q => hCpre_S a q.1 q.2).mono_left (hIinit_sub_Cpre a))
  have hIfin_disj_ZE (a : A) : Disjoint (range (I_fin a).disc.framing) ZE :=
    hIfin_disj_Z a ZE (fun _ hx => Or.inl (Or.inl (Or.inr hx)))
      ((disjoint_iUnion_right.mpr fun h => (hCpre_A1 a h).union_right (hCpre_D3 a h)).mono_left (hIinit_sub_Cpre a))
  have hIfin_core_hits (a : A) :
      range (I_fin a).disc.core ∩ ZB ⊆ ⋃ h : H, range (P1.F_patch h).core := by
    rintro x ⟨⟨u, rfl⟩, hxB⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxB
    rcases (cdxS2P2_rich_baseRest_props P1 hCol).2.2.2 k hk with hR | hPos
    · exact (disjoint_left.mp (hIfin_disj_ZR a) ((I_fin a).disc.range_core_subset ⟨u, rfl⟩) hR).elim
    · obtain ⟨h, hh⟩ := mem_iUnion.mp hPos
      have hsupp : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support =
          (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ∪
          (P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) := by
        rw [← image_union]; congr 1
        rw [(P1.dec₁ h.1).eq₃, p1bStep2_towerAboveRoot_support_eq]
      rw [hsupp] at hh
      rcases hh with hR3 | hAbv
      · obtain ⟨w, hw, hwEq⟩ := hIfin_hits h a u hR3
        exact mem_iUnion.mpr ⟨h, ⟨⟨w, ball_subset_closedBall hw⟩,
          (discCoreMap4D_eq_core (P1.F_patch h) _).symm.trans hwEq⟩⟩
      · exact (disjoint_left.mp (hIfin_abv h a) ⟨u, rfl⟩ hAbv).elim
  have hIfin_core_int (h : H) (u : ClosedD2) (hu : (P1.F_patch h).core u ∈ ⋃ a, range (I_fin a).disc.core) :
      ‖u.1‖ < 1 := by
    obtain ⟨a, x, hxEq⟩ := mem_iUnion.mp hu
    have hx_r3 : (I_fin a).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
      rw [hxEq, (P1.hz_props h u).2]
      let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
      have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites
        (fplus06c2_rem2_sub_rem34 r₃.surface.sites (P1.hz_props h u).1.2)
      exact ⟨_, ⟨_, (r₃.surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (P1.hz_props h u).1.1).le), rfl⟩, rfl⟩
    obtain ⟨w, hw, hwEq⟩ := hIfin_hits h a x hx_r3
    have hEq_f : (P1.F_patch h).core ⟨w, ball_subset_closedBall hw⟩ = (P1.F_patch h).core u :=
      (discCoreMap4D_eq_core (P1.F_patch h) _).symm.trans (hwEq.trans hxEq)
    have hwu : w = u.1 := congrArg (fun p : StandardHandle => p.1.1) (P1.hF_inj h hEq_f)
    exact mem_ball_zero_iff.mp (hwu ▸ hw)
  -- Step 6: Thin `I_fin → I_cf` (`cdxS2P2_rich_core_to_frame_clear`) & glue back to `C_pre` (`cdxS2P2_glue_scaled_inner_family`):
  obtain ⟨d_rad, ρ_cf, b_cf, I_cf, hd_rad, hρcf, hIcf_ext, hIcf_core, hIcf_core4,
      hIcf_sub, hIcf_inj, hIcf_ZB⟩ :=
    cdxS2P2_rich_core_to_frame_clear P1 hCol b_in I_fin hIfin_inj hIfin_lf
      hIfin_core_hits hIfin_core_int
  let κ_sc (a : A) : ℝ := ρ₀ a * lam a * ρ_cf a
  have hκ0 (a : A) : 0 < κ_sc a := mul_pos (mul_pos (hρ₀ a).1 (hlam0 a)) (hρcf a).1
  have hκ1 (a : A) : κ_sc a ≤ 1 := by
    have h1 : ρ₀ a * lam a ≤ 1 := by
      have : lam a ≤ 1 := (hlam32 a).trans (by norm_num)
      nlinarith [(hρ₀ a).1, (hρ₀ a).2, hlam0 a]
    nlinarith [(hρcf a).1, (hρcf a).2, mul_pos (hρ₀ a).1 (hlam0 a)]
  have hIcf_ann (a : A) (p : StandardHandle) (hp : s a ≤ ‖(p.1 : Euc2)‖) :
      (I_cf a).disc.framing p = (C_pre a).disc.extMap (euc2ProdToEuc4 (r₀ a • p.1.1, κ_sc a • p.2.1)) := by
    let p_cf : StandardHandle := (p.1, ⟨ρ_cf a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hρcf a).1.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hρcf a).2])⟩)
    have h1 : (I_cf a).disc.framing p = (I_fin a).disc.framing p_cf := by
      rw [← (I_cf a).disc.extMap_eq, hIcf_ext, ← (I_fin a).disc.extMap_eq]; rfl
    have hO : (I_init a).disc.framing p_cf ∈ O_bdy a := hIinit_outer_Obdy a p_cf hp
    have hOut : ∀ h, (I_init a).disc.framing p_cf ∉ U_h h := fun h hh =>
      disjoint_left.mp (hUh_disj_Obdy h) hh (mem_iUnion.mpr ⟨a, subset_closure hO⟩)
    rw [h1, hIfin_outFix a p_cf hOut, hIinit_ann a p_cf]
    dsimp [p_cf, κ_sc]; rw [smul_smul, mul_assoc, mul_comm (lam a) (ρ_cf a), ← mul_assoc]
  have hIcf_own (a : A) :
      Disjoint ((I_cf a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ s a})
        ((C_pre a).disc.core '' {u : ClosedD2 | r₀ a ≤ ‖u.1‖}) := by
    rw [disjoint_left]
    rintro x ⟨p, hp_le, rfl⟩ hxOut
    let p_cf : StandardHandle := (p.1, ⟨ρ_cf a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hρcf a).1.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hρcf a).2])⟩)
    have h1 : (I_cf a).disc.framing p = (I_fin a).disc.framing p_cf := by
      rw [← (I_cf a).disc.extMap_eq, hIcf_ext, ← (I_fin a).disc.extMap_eq]; rfl
    rw [h1] at hxOut
    obtain ⟨q, hqEq⟩ := hIfin_Z a _ (Or.inr (Or.inl (mem_iUnion.mpr ⟨a, hxOut⟩))) ⟨p_cf, rfl⟩
    by_cases hq_le : ‖(q.1 : Euc2)‖ ≤ s a
    · obtain ⟨u, hu_r0, huEq⟩ := hxOut
      rw [← hqEq, hIinit_ann a q] at huEq
      let q' : StandardHandle :=
        (⟨r₀ a • q.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hr₀_pos a).le]
          nlinarith [mem_closedBall_zero_iff.mp q.1.2, hr₀_lt1 a])⟩,
         ⟨(ρ₀ a * lam a) • q.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos (hρ₀ a).1 (hlam0 a)).le]
          have hpl1 : ρ₀ a * lam a ≤ 1 := by
            have : lam a ≤ 1 := (hlam32 a).trans (by norm_num)
            nlinarith [(hρ₀ a).1, (hρ₀ a).2, hlam0 a]
          nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
      rw [(C_pre a).disc.extMap_eq q'] at huEq
      have hu_eq : u.1 = r₀ a • q.1.1 := congrArg (fun w : StandardHandle => w.1.1) (hCpre_inj a huEq)
      have hlt : ‖u.1‖ < r₀ a := by
        rw [hu_eq, norm_smul, Real.norm_of_nonneg (hr₀_pos a).le]
        have h1 : ‖(q.1 : Euc2)‖ < 1 := lt_of_le_of_lt hq_le (hs_bnd a).2
        nlinarith [hr₀_pos a]
      exact (not_le_of_gt hlt) hu_r0
    · push Not at hq_le
      have hO : (I_init a).disc.framing q ∈ O_bdy a := hIinit_outer_Obdy a q hq_le.le
      have hOut : ∀ h, (I_init a).disc.framing q ∉ U_h h := fun h hh =>
        disjoint_left.mp (hUh_disj_Obdy h) hh (mem_iUnion.mpr ⟨a, subset_closure hO⟩)
      have hqp : q = p_cf := hIfin_inj a ((hIfin_outFix a q hOut).trans hqEq)
      exact (not_le_of_gt hq_le) (hqp ▸ hp_le)
  have hIcf_other (a c : A) (hne : a ≠ c) :
      Disjoint (range (I_cf a).disc.framing) ((C_pre c).disc.core '' {u : ClosedD2 | r₀ c ≤ ‖u.1‖}) :=
    (hIfin_disj_Z a ((C_pre c).disc.core '' {u : ClosedD2 | r₀ c ≤ ‖u.1‖})
      (fun _ hx => Or.inr (Or.inl (mem_iUnion.mpr ⟨c, hx⟩)))
      ((hCpre_pw hne).mono (hIinit_sub_Cpre a)
        ((image_subset_range _ _).trans (C_pre c).disc.range_core_subset))).mono_left (hIcf_sub a)
  obtain ⟨b_G, G, η_g, hηg, hG_inj, hG_pw, hG_sub, hG_out, hG_in, hG_bdy⟩ :=
    cdxS2P2_glue_scaled_inner_family b_pre b_cf C_pre I_cf
      hCpre_inj hCpre_pw hIcf_inj
      (fun _ _ hne => (hIfin_pw hne).mono (hIcf_sub _) (hIcf_sub _))
      (hIfin_lf.subset hIcf_sub) r₀ s κ_sc
      hr₀_pos hr₀_lt1 (fun a => lt_trans (by norm_num) (hs_bnd a).1) (fun a => (hs_bnd a).2)
      hκ0 hκ1 hIcf_ann hIcf_own hIcf_other
  -- Step 7: Transport `G → C_post` & call `cdxS2P2_rich_inner_patch_with_dual_room` + `cdxS2P2_rich_tube_prepared` + `cdxUltra3A_rich_tube_output`!
  let η_tot (a : A) : ℝ := scale a * (κ_sc a * η_g a)
  have hηtot0 (a : A) : 0 < η_tot a := mul_pos (hs0 a) (mul_pos (hκ0 a) (hηg a).1)
  have hηtot_le_rg (a : A) : η_tot a ≤ ρ_g a := by
    have hs1 : scale a ≤ 1 := (hs32 a).trans (by norm_num)
    have hη1 : η_g a ≤ 1 := (hηg a).2.trans (by norm_num)
    have hκ_le : κ_sc a ≤ lam a := by
      dsimp [κ_sc]
      exact (mul_le_of_le_one_right (mul_pos (hρ₀ a).1 (hlam0 a)).le (hρcf a).2).trans
        (mul_le_of_le_one_left (hlam0 a).le (hρ₀ a).2)
    exact (mul_le_of_le_one_left (mul_pos (hκ0 a) (hηg a).1).le hs1).trans
      (((mul_le_of_le_one_right (hκ0 a).le hη1).trans hκ_le).trans (hlam_bnd a).2)
  have hηtot32 (a : A) : η_tot a ≤ 1 / 32 := (hηtot_le_rg a).trans (hρg_bnd a).2
  let b_post (a : A) : FramedDiskBoundary M OG.obstacleWExt :=
    (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a)
  have hG_outer_orig (a : A) (p : StandardHandle) (hp : r₀ a ≤ ‖(p.1 : Euc2)‖) :
      (G a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η_tot a • p.2.1)) := by
    rw [hG_out a p hp]
    let q : StandardHandle := (p.1, ⟨(κ_sc a * η_g a) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos (hκ0 a) (hηg a).1).le]
      have h1 : κ_sc a * η_g a ≤ 1 := mul_le_one₀ (hκ1 a) (hηg a).1.le ((hηg a).2.trans (by norm_num))
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    rw [show euc2ProdToEuc4 (p.1.1, (κ_sc a * η_g a) • p.2.1) = handleToEuc4 q from rfl,
      (C_pre a).disc.extMap_eq, hCpre_ann a q ((hr₀_ge_rs a).trans hp)]
    dsimp [q, η_tot]; rw [smul_smul]
  have hbG_eq (a : A) : b_G a = b_post a := by
    have hExt : ∀ B₁ B₂ : FramedDiskBoundary M OG.obstacleWExt, B₁.map = B₂.map → B₁ = B₂ := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ he; cases he; rfl
    refine hExt _ _ (funext fun p => ?_)
    rw [← (G a).disc.agrees_boundary p,
      hG_outer_orig a p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hr₀_lt1 a).le),
      ← ((P1.cap7_pos a.1 a.2).disc.subCap (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a)).disc.agrees_boundary p,
      fplus06c1_subCap_zero_framing (P1.cap7_pos a.1 a.2).disc (hηtot0 a) (hηtot32 a)]
  let C_post (a : A) : SmoothCap4D (b_post a) := hbG_eq a ▸ G a
  have hCp_fr (a : A) : (C_post a).disc.framing = (G a).disc.framing := by
    have htr : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (eq : b₁ = b₂) (X : SmoothCap4D b₁),
        (eq ▸ X : SmoothCap4D b₂).disc.framing = X.disc.framing := by
      rintro _ _ rfl _; rfl
    exact htr (b_G a) (b_post a) (hbG_eq a) (G a)
  have hCp_core (a : A) : (C_post a).disc.core = (G a).disc.core :=
    ContinuousMap.ext fun u => congrFun (congrArg DFunLike.coe (hCp_fr a)) (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCp_sub (a : A) : range (C_post a).disc.framing ⊆
      range (I_fin a).disc.framing ∪ range (C_pre a).disc.framing := by
    rw [hCp_fr a]
    exact (hG_sub a).trans (union_subset_union (hIcf_sub a) (image_subset_range _ _))
  have hCp_bdy_sub (a : A) : range (b_post a).map ⊆ range (b_pre a).map := by
    have hkh0 : 0 < κ_sc a * η_g a := mul_pos (hκ0 a) (hηg a).1
    have hkh32 : κ_sc a * η_g a ≤ 1 / 32 :=
      (mul_le_of_le_one_left (hηg a).1.le (hκ1 a)).trans (hηg a).2
    rw [← hbG_eq a, hG_bdy a hkh0 hkh32]
    rintro _ ⟨p, rfl⟩
    rw [← ((C_pre a).subCap (α := 0) (by norm_num) hkh0 hkh32).disc.agrees_boundary p,
      fplus06c1_subCap_zero_framing (C_pre a) hkh0 hkh32]
    let q : attachingRegion := ⟨(p.1.1, ⟨(κ_sc a * η_g a) • p.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hkh0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, hkh32])⟩), p.2⟩
    exact ⟨q, ((C_pre a).disc.agrees_boundary q).symm.trans ((C_pre a).disc.extMap_eq q.1).symm⟩
  have hCp_outer_orig (a : A) (p : StandardHandle) (hp : r₀ a ≤ ‖(p.1 : Euc2)‖) :
      (C_post a).disc.framing p =
        (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η_tot a • p.2.1)) := by
    rw [congrFun (congrArg DFunLike.coe (hCp_fr a)) p]; exact hG_outer_orig a p hp
  have hCp_outer_sub_guard (a : A) (p : StandardHandle) (hp : r₀ a ≤ ‖(p.1 : Euc2)‖) :
      (C_post a).disc.framing p =
        ((P1.cap7_pos a.1 a.2).disc.subCap (α := 0) (by norm_num) (hρg_bnd a).1 (hρg_bnd a).2).disc.framing
          (p.1, ⟨(η_tot a / ρ_g a) • p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hηtot0 a).le (hρg_bnd a).1.le)]
            have hdiv : η_tot a / ρ_g a ≤ 1 := (div_le_one (hρg_bnd a).1).mpr (hηtot_le_rg a)
            exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (div_nonneg (hηtot0 a).le (hρg_bnd a).1.le)).trans
              (by rw [mul_one]; exact hdiv))⟩) := by
    rw [hCp_outer_orig a p hp, fplus06c1_subCap_zero_framing (P1.cap7_pos a.1 a.2).disc (hρg_bnd a).1 (hρg_bnd a).2]
    congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    dsimp only; rw [smul_smul, mul_div_cancel₀ _ (hρg_bnd a).1.ne']
  have hCp_colF (a : A) (h : H) :
      Disjoint ((C_post a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖})
        (range (P1.F_patch h).core) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hxF
    rw [hCp_outer_sub_guard a p hp] at hxF
    exact disjoint_left.mp (hρg_Fp a (hρg_bnd a).1 (hρg_bnd a).2 h) ⟨_, rfl⟩ hxF
  have hCp_CB (a : A) :
      ((C_post a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ ZB ⊆
        ⋃ h : H, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < d_rad h} := by
    rintro x ⟨⟨p, hp_op, rfl⟩, hxB⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₀ a
    · have hin : (C_post a).disc.framing p ∈ range (I_cf a).disc.framing := by
        rw [congrFun (congrArg DFunLike.coe (hCp_fr a)) p, hG_in a p hle]
        let q : StandardHandle :=
          (⟨(r₀ a)⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀_pos a).le),
              inv_mul_le_iff₀ (hr₀_pos a), mul_one]; exact hle)⟩,
           ⟨η_g a • p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (hηg a).1.le]
            have h1 : η_g a ≤ 1 := (hηg a).2.trans (by norm_num)
            nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
        exact ⟨q, (I_cf a).disc.extMap_eq q⟩
      exact hIcf_ZB a ⟨hin, hxB⟩
    · push Not at hle
      rw [hCp_outer_sub_guard a p hle.le] at hxB
      obtain ⟨l, hl⟩ := mem_iUnion.mp hxB
      exact (disjoint_left.mp (hρg_ZB a (hρg_bnd a).1 (hρg_bnd a).2 l) ⟨_, hp_op, rfl⟩ hl).elim
  have hCp_mix (a : A) (x : M) (hx : x ∈ range (C_post a).disc.framing) :
      P1BStep3MixedChain r ε 3 8 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    rcases hCp_sub a hx with hI | hC
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hIfin_mix a x hI)
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hCpre_mix a x hC)
  have hCp_lf : LocallyFinite fun a => range (C_post a).disc.framing :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 8) (by omega) (by omega)
      (fun k a => range (C_post ⟨k, a⟩).disc.framing) (fun k a => hCp_mix ⟨k, a⟩)
  have hCp_CT (a : A) (h : H) (x : ClosedD2) (u : Euc2) (hu : u ∈ OpenD2) :
      IsManifoldTransverseAt 4 (discCoreMap4D (C_post a).disc)
        (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u := by
    by_cases hhit : discCoreMap4D (C_post a).disc x.1 = (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0))
    · have hF : (C_post a).disc.core x ∈ range (P1.F_patch h).core := by
        rw [← discCoreMap4D_eq_core, hhit]
        exact ⟨⟨u, ball_subset_closedBall hu⟩, (discCoreMap4D_eq_core (P1.F_patch h) _).symm⟩
      have hx_lt : ‖(x : Euc2)‖ < r₀ a := by
        by_contra hn; push Not at hn
        exact disjoint_left.mp (hCp_colF a h) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hn, rfl⟩ hF
      have hEv : (fun w : Euc2 => discCoreMap4D (I_fin a).disc ((r₀ a)⁻¹ • w)) =ᶠ[𝓝 x.1]
          discCoreMap4D (C_post a).disc := by
        filter_upwards [(isOpen_ball : IsOpen (ball (0 : Euc2) (r₀ a))).mem_nhds
            (mem_ball_zero_iff.mpr hx_lt)] with w hw
        have hw_le : ‖w‖ ≤ r₀ a := (mem_ball_zero_iff.mp hw).le
        let wC : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr (hw_le.trans (hr₀_lt1 a).le)⟩
        let w' : ClosedD2 := ⟨(r₀ a)⁻¹ • w, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀_pos a).le),
            inv_mul_le_iff₀ (hr₀_pos a), mul_one]; exact hw_le)⟩
        rw [discCoreMap4D_eq_core (C_post a).disc wC, ContinuousMap.congr_fun (hCp_core a) wC]
        change discCoreMap4D (I_fin a).disc w'.1 = (G a).disc.framing (wC, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hG_in a (wC, ⟨0, mem_closedBall_self zero_le_one⟩) hw_le, smul_zero]
        change discCoreMap4D (I_fin a).disc w'.1 = discCoreMap4D (I_cf a).disc w'.1
        rw [hIcf_core4 a]
      let x' : ClosedD2 := ⟨(r₀ a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀_pos a).le),
          inv_mul_le_iff₀ (hr₀_pos a), mul_one]; exact hx_lt.le)⟩
      have hTr_sc := close3A_transv_first_scale (inv_ne_zero (hr₀_pos a).ne')
        ((I_fin a).disc.contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff)
        (hIfin_tr h a x' u hu)
      exact close3A_transv_congr_left hEv hTr_sc
    · intro hEq; exact (hhit hEq).elim
  have hCp_fin (h : H) : {p : A × ClosedD2 | (C_post p.1).disc.core p.2 ∈ range (P1.F_patch h).core}.Finite := by
    have hA_fin : {a : A | (range (C_post a).disc.framing ∩ range (P1.F_patch h).core).Nonempty}.Finite :=
      hCp_lf.finite_nonempty_inter_compact (isCompact_range (P1.F_patch h).core.continuous)
    have hFiber (a : A) : {x : ClosedD2 | (C_post a).disc.core x ∈ range (P1.F_patch h).core}.Finite := by
      let S_x := {x : ClosedD2 | (C_post a).disc.core x ∈ range (P1.F_patch h).core}
      let f_sc (x : ClosedD2) : ClosedD2 :=
        if hle : ‖(x : Euc2)‖ ≤ r₀ a then
          ⟨(r₀ a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀_pos a).le),
              inv_mul_le_iff₀ (hr₀_pos a), mul_one]; exact hle)⟩
        else x
      have hInj_on : InjOn f_sc S_x := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have h1 : ‖(x₁ : Euc2)‖ ≤ r₀ a := by
          by_contra hn; push Not at hn
          exact disjoint_left.mp (hCp_colF a h) ⟨(x₁, ⟨0, mem_closedBall_self zero_le_one⟩), hn.le, rfl⟩ hx₁
        have h2 : ‖(x₂ : Euc2)‖ ≤ r₀ a := by
          by_contra hn; push Not at hn
          exact disjoint_left.mp (hCp_colF a h) ⟨(x₂, ⟨0, mem_closedBall_self zero_le_one⟩), hn.le, rfl⟩ hx₂
        dsimp [f_sc] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
        exact Subtype.ext (smul_right_injective Euc2 (inv_ne_zero (hr₀_pos a).ne') (congrArg Subtype.val hEq))
      refine ((hIfin_fin h a).preimage hInj_on).subset fun x hx => ?_
      have hle : ‖(x : Euc2)‖ ≤ r₀ a := by
        by_contra hn; push Not at hn
        exact disjoint_left.mp (hCp_colF a h) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hn.le, rfl⟩ hx
      change (I_fin a).disc.core (f_sc x) ∈ range (P1.F_patch h).core
      have heq_pt : (I_fin a).disc.core (f_sc x) = (C_post a).disc.core x := by
        rw [ContinuousMap.congr_fun (hCp_core a) x]
        change (I_fin a).disc.core (f_sc x) = (G a).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hG_in a (x, ⟨0, mem_closedBall_self zero_le_one⟩) hle, smul_zero]
        rw [← hIcf_core a (f_sc x), ← discCoreMap4D_eq_core (I_cf a).disc (f_sc x)]
        dsimp [discCoreMap4D, f_sc]; rw [dif_pos hle]
      rwa [heq_pt]
    refine (hA_fin.biUnion fun a _ => (hFiber a).image (fun x => (a, x))).subset ?_
    rintro ⟨a, x⟩ hx
    exact mem_iUnion₂.mpr ⟨a, ⟨(C_post a).disc.core x, (C_post a).disc.range_core_subset ⟨x, rfl⟩, hx⟩,
      ⟨x, hx, rfl⟩⟩
  have hPatch (h : H) :=
    cdxS2P2_rich_inner_patch_with_dual_room P1 hCol h (hd_rad h).1 (hd_rad h).2.1 (hd_rad h).2.2
  choose bF F U_dual hF_inj hF_bij hFsub hFC hFm hFclear hUo hUB hUD hU₀ hHit hTr using hPatch
  have hFcore_sub (h : H) : range (F h).core ⊆ range (P1.F_patch h).core := by
    rw [hFC]; exact image_subset_range _ _
  have hCB' (a : A) :
      ((C_post a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ ZB ⊆
        ⋃ h : H, range (F h).core := by
    intro x hx
    obtain ⟨h, u, hu, he⟩ := mem_iUnion.mp (hCp_CB a hx)
    exact mem_iUnion.mpr ⟨h, by rw [hFC]; exact ⟨u, le_of_lt hu, he⟩⟩
  have hHits (a : A) (h : H) (x : ClosedD2) (hx : (C_post a).disc.core x ∈ range (F h).core) :
      ∃ u ∈ OpenD2, (F h).extMap (euc2ProdToEuc4 (u, 0)) = (C_post a).disc.core x := by
    have hxold := hFcore_sub h hx
    have hxopen : (x : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]; by_contra hn; push Not at hn
      exact disjoint_left.mp (hCp_colF a h) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩),
        (hr₀_lt1 a).le.trans hn, rfl⟩ hxold
    have hxB : (C_post a).disc.core x ∈ ZB :=
      mem_iUnion.mpr ⟨h.1, cdxUltra3A_rich_h2_img_sub_base P1 h
        (image_mono (Tower.nostrict _) (cdxS2P2_rich_patch_core_interior P1 h hxold))⟩
    obtain ⟨j, u, hu, he⟩ := mem_iUnion.mp (hCp_CB a ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxopen, rfl⟩, hxB⟩)
    have hjh : j = h := by
      by_contra hn
      exact disjoint_left.mp (P1.hWh_pw hn)
        (P1.hOF_sub_W j (P1.hF_sub_OF j ((P1.F_patch j).range_core_subset ⟨u, he⟩)))
        (P1.hOF_sub_W h (P1.hF_sub_OF h ((P1.F_patch h).range_core_subset hxold)))
    subst j
    let w : Euc2 := (d_rad h)⁻¹ • u.1
    have hw : w ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      change ‖(d_rad h)⁻¹ • u.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_rad h).1.le),
        inv_mul_lt_iff₀ (hd_rad h).1, mul_one]
      exact hu
    refine ⟨w, hw, ?_⟩
    change discCoreMap4D (F h) w = _
    rw [hFm h]
    have hwu : d_rad h • w = u.1 := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ (hd_rad h).1.ne', one_smul]
    rw [hwu, discCoreMap4D_eq_core]; exact he
  have hCT' (a : A) (h : H) (x : ClosedD2) (u : Euc2) (hu : u ∈ OpenD2) :
      IsManifoldTransverseAt 4 (discCoreMap4D (C_post a).disc)
        (fun w => (F h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u := by
    have hmap : (fun w => (F h).extMap (euc2ProdToEuc4 (w, 0))) =
        fun w => discCoreMap4D (P1.F_patch h) (d_rad h • w) := funext (hFm h)
    rw [hmap]
    refine cdxS2P2_transverse_second_scale (hd_rad h).1.ne'
      ((P1.F_patch h).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff) ?_
    apply hCp_CT a h x
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hd_rad h).1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (hd_rad h).1).trans_le (by simpa using (hd_rad h).2.1.le)
  have hCp_S (a : A) (l : OG.κ) (i : (P1.dec₁ l).r₁.Outlet) :
      Disjoint (range (C_post a).disc.framing) (S_clean l i).closedCarrier :=
    ((hIfin_disj_ZS a).mono_right (subset_iUnion (fun q : Σ k, (P1.dec₁ k).r₁.Outlet => (S_clean q.1 q.2).closedCarrier) ⟨l, i⟩)).union_left
      (hCpre_S a l i) |>.mono_left (hCp_sub a)
  have hCp_A1 (a : A) (h : H) : Disjoint (range (C_post a).disc.framing) (P1.U_A1 h) :=
    (((hIfin_disj_ZE a).mono_right (subset_union_left.trans
      (subset_iUnion (fun j : H => closure (P1.U_A1 j) ∪ range (P1.D_pos3 j).disc.core) h))).union_left
      (hCpre_A1 a h)).mono (hCp_sub a) subset_closure
  have hCp_D3 (a : A) (h : H) : Disjoint (range (C_post a).disc.framing) (range (P1.D_pos3 h).disc.core) :=
    (((hIfin_disj_ZE a).mono_right (subset_union_right.trans
      (subset_iUnion (fun j : H => closure (P1.U_A1 j) ∪ range (P1.D_pos3 j).disc.core) h))).union_left
      (hCpre_D3 a h)).mono_left (hCp_sub a)
  have hBdy_S (a : A) (l : OG.κ) (j₁ : (P1.dec₁ l).r₁.Outlet) :
      Disjoint (range (b_pre a).map) (S_clean l j₁).closedCarrier := by
    refine (hCpre_S a l j₁).mono_left ?_
    rintro _ ⟨p, rfl⟩; exact ⟨p.1, (C_pre a).disc.agrees_boundary p⟩
  obtain ⟨b_ex, G4, hGerm, hGbdy, hGpw, hGmix, hGbase, hGS⟩ :=
    cdxS2P2_rich_tube_prepared P1 hCol S_clean hSfor hSA1 hSD hSmix bF F
      (fun h => (d_rad h)⁻¹ • P1.u₀ h) U_dual hF_inj hF_bij hFsub hFcore_sub hFclear hUo hUB hUD hU₀ hHit hTr
      η_tot r₀ hηtot0 hηtot32 C_post hr₀_ge hr₀_lt1 hCp_outer_orig
      (fun a => by rw [hCp_fr a]; exact hG_inj a)
      (fun a c hne => by
        change Disjoint (range (C_post a).disc.framing) (range (C_post c).disc.framing)
        rw [hCp_fr a, hCp_fr c]; exact hG_pw hne)
      (fun a l hne => (hCpre_bdyFor a l hne).mono_left (hCp_bdy_sub a))
      hCp_S hCp_A1 hCp_D3
      (fun a h => (hCp_colF a h).mono_right (hFcore_sub h))
      hCB' hHits hCT'
      (fun h => (hCp_fin h).subset fun p hp => hFcore_sub h hp) hCp_mix
  exact cdxUltra3A_rich_tube_output P1 S_clean b_pre b_ex G4
    hGerm (fun a => (hGbdy a).trans (hCp_bdy_sub a)) hCpre_bdyFor hBdy_S hGpw hGmix hGbase hGS

/-- **Pillar B (`k = 2 → k = 1`)**: closes `P1BStep3P181S3_S1_Piece2Rich` + `P1BStep3P181S3_S1_ClearSrawRich`
unconditionally, leaving ONLY `P1BStep3P181S3_S1_Piece1Rich` to close `P1BStep3Prop181_Step1_Half1Height2AndR6Minus`! -/
theorem close3A_step1_of_piece1Rich
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1 p1bStep3_p181s3_s1_clearSrawRich_uncond close3A_p2_rich_uncond

/-- **Pillar B Endpoint (`k = 1`)**: closes frozen `Poincare4DModern.Core.hP1B_v3` from ONLY
`P1BStep3P181S3_S1_Piece1Rich`! -/
theorem close3A_hP1B_v3_of_piece1Rich
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) :
    hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_two_rich_pieces hP1 close3A_p2_rich_uncond

end CloseP2Rich

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.close3A_p2_rich_uncond
#print axioms Poincare4DModern.Core.close3A_step1_of_piece1Rich
#print axioms Poincare4DModern.Core.close3A_hP1B_v3_of_piece1Rich
