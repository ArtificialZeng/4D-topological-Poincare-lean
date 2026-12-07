import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D

/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3B: Simultaneous `F7_pos` & Parallel `Δ_par ±` Contraction
(`OAI_SwarmP1BDirect_Step3_UniDual_03B_Half2PlusContract4D`)

Executes the first half of BKKPR Proposition 18.1 Step 3 directly from `P2 : P1BStep3Prop181Step2Data`:
1. **`p1bStep3_uniDual_restore_subDisc0_collar`**: radially restores the normal-fiber framing of any
   `Δ : SmoothCap4D (b.subDisc 0 ρ)` agreeing with `(G.subGrope 0 ρ).1.stage.baseMap` on `{r_col ≤ ‖u‖}`
   back to `G.stage.baseMap` on `𝓝ˢ attachingCircle`, keeping `core`, `discCoreMap4D` on `OpenD2`, and
   `discSelfInterSignSum` **100% identical**!
2. **`p1bStep3_uniDual_half2_posRooms`**: constructs globally pairwise-disjoint open rooms `V_pos k t⁺`
   at exact mixed-chain radius `(3, 10)` containing `(P2.G7_pos₂ k t⁺).grope.carrier \ range b.map`,
   disjoint from `OG.obstacleWExt`, ALL `(P2.T6₂ l).baseCarrier`, and ALL `range (P2.G7_neg l s⁻).disc.disc.core`.
3. **`p1bStep3_uniDual_half2_contract_pos_and_par`**: applies compiled `p1bStep3_height2_family_balanced_contract`
   (`Close3A_01`) on the 3-copy family `{G2.subGrope 0 ρ₁, G2.subGrope α₁ ρ₁, G2.subGrope (-α₁) ρ₁}` inside each
   `V_pos k t⁺`, simultaneously producing:
   - the final globally pairwise-disjoint balanced `(+)`-side outlet disks **`F7_pos k t⁺`** at `(3, 10)`, AND
   - the parallel Mode-II auxiliary caps **`Δ_par k t⁺ (±)`** (`SmoothCap4D (b.subDisc (±α₁) ρ₁)`),
     **100% full-framing-disjoint** from ALL `range (F7_pos l u⁺).disc.disc.core`, ALL `range (P2.G7_neg l s⁻).disc.disc.core`,
     ALL `(P2.T6₂ l).baseCarrier`, ALL other `V_pos l u⁺`, and `OG.obstacleWExt`!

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

open private sub1E_clamp1D sub1E_clampDeriv sub1E_clamp1D_contDiff sub1E_clamp1D_hasDerivAt
  sub1E_clampDeriv_pos_le_one sub1E_clamp2D sub1E_clamp2D_norm_lt_one sub1E_clamp2D_zero
  sub1E_clamp2D_eq_self sub1E_clamp2D_inj sub1E_clamp2D_contDiff sub1E_clamp4D
  sub1E_clamp4D_contDiff sub1E_clamp4D_euc2Prod sub1E_clamp4D_bij_fderiv sub1E_proj2 sub1E_proj4 from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D

/-! ## Section 1 — Radial Normal-Scale Collar Restoration (`subDisc 0 ρ → G.stage.baseMap`) -/

section RestoreSubDisc0Collar

private lemma uniDual_03B_subStage0_baseMap_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hα200 : |(0 : ℝ)| ≤ 1 / 200)
    {u v : Euc2} (hu : 3 / 4 ≤ ‖u‖) :
    (S.subStage hα200 hρ0 hρ32).baseMap (euc2ProdToEuc4 (u, v)) =
      S.baseMap (euc2ProdToEuc4 (u, ρ • v)) := by
  change S.baseMap (baseStripMap4D 0 ρ (euc2ProdToEuc4 (u, v))) = _
  unfold baseStripMap4D normalStripBlendMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h1 : (1 : ℝ) ≤ 4 * (‖u‖ ^ 2 - 1 / 4) := by nlinarith
  dsimp only
  rw [Real.smoothTransition.one_of_one_le h1]
  congr 1; congr 1; refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp [Real.sin_zero]

private lemma uniDual_03B_discSelfInterSignSum_eq_of_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hcore : ∀ u : ClosedD2, C₁.disc.core u = C₂.disc.core u)
    (hopen : ∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D C₁.disc =ᶠ[𝓝 u] discCoreMap4D C₂.disc) :
    discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₂.disc := by
  classical
  let f₁ := C₁.disc
  let f₂ := C₂.disc
  have hcm_eq : ∀ u ∈ ClosedD2, discCoreMap4D f₁ u = discCoreMap4D f₂ u := fun u hu => by
    rw [discCoreMap4D_eq_core f₁ ⟨u, hu⟩, discCoreMap4D_eq_core f₂ ⟨u, hu⟩, hcore]
  have hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f₁ u = discCoreMap4D f₁ v → u ∈ OpenD2 ∧ v ∈ OpenD2 := by
    have hlt_of : ∀ a b : ClosedD2, a ≠ b → C₁.disc.core a = C₁.disc.core b → (a : Euc2) ∈ OpenD2 := by
      intro a b hab hAB
      by_contra hnot
      have ha1 : ‖(a : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp a.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hnot))
      have ha_mem : C₁.disc.core a ∈ Set.range b₁.map :=
        ⟨⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩,
          (C₁.disc.agrees_boundary ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩).symm⟩
      by_cases hb1 : (b : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp C₁.open_disj_bdy
          ⟨(b, ⟨0, mem_closedBall_self zero_le_one⟩), hb1, hAB.symm⟩ ha_mem
      · have hb1' : ‖(b : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp b.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hb1))
        have hmapEq : b₁.map ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩ =
            b₁.map ⟨(b, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hb1'⟩ := by
          rw [← C₁.disc.agrees_boundary, ← C₁.disc.agrees_boundary]; exact hAB
        exact hab (congrArg (fun q : attachingRegion => q.1.1) (b₁.isEmbedding.injective hmapEq))
    intro u hu v hv hne hEq
    have hcoreEq : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core C₁.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core C₁.disc ⟨v, hv⟩]; exact hEq
    exact ⟨hlt_of ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h)) hcoreEq,
      hlt_of ⟨v, hv⟩ ⟨u, hu⟩ (fun h => hne (congrArg Subtype.val h).symm) hcoreEq.symm⟩
  have hsign_eq : ∀ u ∈ OpenD2, ∀ v ∈ OpenD2,
      manifoldTransverseSign4D orient (discCoreMap4D f₁) (discCoreMap4D f₁) u v =
      manifoldTransverseSign4D orient (discCoreMap4D f₂) (discCoreMap4D f₂) u v := fun u hu v hv => by
    unfold manifoldTransverseSign4D transverseSign transverseDiffMap
    have heq1 : discCoreMap4D f₁ u = discCoreMap4D f₂ u := hcm_eq u (ball_subset_closedBall hu)
    have hfd1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D f₁ u) ∘ discCoreMap4D f₁) u =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D f₂ u) ∘ discCoreMap4D f₂) u := by
      rw [heq1]; exact ((hopen u hu).fun_comp _).fderiv_eq
    have hfd2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D f₁ u) ∘ discCoreMap4D f₁) v =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D f₂ u) ∘ discCoreMap4D f₂) v := by
      rw [heq1]; exact ((hopen v hv).fun_comp _).fderiv_eq
    dsimp only
    rw [hfd1, hfd2, heq1]
  dsimp only [discSelfInterSignSum, selfInterSignSum4D]
  have hS_eq : orderedDPSet4D (fun x => f₁.extMap (euc2ProdToEuc4 (x, 0))) =
      orderedDPSet4D (fun x => f₂.extMap (euc2ProdToEuc4 (x, 0))) := by
    ext ⟨u, v⟩; simp only [orderedDPSet4D, mem_ofPred_eq]
    constructor <;> rintro ⟨hu, hv, hne, hEq⟩
    · exact ⟨hu, hv, hne, (hcm_eq u hu).symm.trans (hEq.trans (hcm_eq v hv))⟩
    · exact ⟨hu, hv, hne, (hcm_eq u hu).trans (hEq.trans (hcm_eq v hv).symm)⟩
  split_ifs with hfin1 hfin2 hfin2
  · have hft_eq : hfin1.toFinset = hfin2.toFinset := by
      ext p; simp only [Set.Finite.mem_toFinset]; rw [hS_eq]
    rw [hft_eq]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := hfin2.mem_toFinset.mp hp
    have hp1 : p ∈ orderedDPSet4D (fun x => f₁.extMap (euc2ProdToEuc4 (x, 0))) := hS_eq ▸ hp'
    obtain ⟨hu_o, hv_o⟩ := hdp_open p.1 hp1.1 p.2 hp1.2.1 hp1.2.2.1 hp1.2.2.2
    exact hsign_eq p.1 hu_o p.2 hv_o
  · exact absurd (hS_eq ▸ hfin1) hfin2
  · exact absurd (hS_eq.symm ▸ hfin2) hfin1
  · rfl

private lemma uniDual_03B_sub1E_clamp2D_bij_fderiv (v : Euc2) :
    Function.Bijective (fderiv ℝ sub1E_clamp2D v) := by
  have hd : DifferentiableAt ℝ sub1E_clamp2D v :=
    sub1E_clamp2D_contDiff.differentiable (by decide) v
  have hcoord : ∀ (i : Fin 2) (w : Euc2),
      fderiv ℝ sub1E_clamp2D v w i = fderiv ℝ (fun x : Euc2 => sub1E_clamp2D x i) v w := fun i w => by
    have hcomp := (sub1E_proj2 i).hasFDerivAt.comp v hd.hasFDerivAt
    exact congrArg (fun L : Euc2 →L[ℝ] ℝ => L w) hcomp.fderiv.symm
  have hfd : ∀ i : Fin 2, fderiv ℝ (fun x : Euc2 => sub1E_clamp2D x i) v =
      sub1E_clampDeriv (v i) • sub1E_proj2 i := fun i => by
    have hEq : (fun x : Euc2 => sub1E_clamp2D x i) = sub1E_clamp1D ∘ sub1E_proj2 i := by
      funext x; fin_cases i <;> rfl
    rw [hEq]
    exact ((sub1E_clamp1D_hasDerivAt (v i)).comp_hasFDerivAt v (sub1E_proj2 i).hasFDerivAt).fderiv
  have hinj : Function.Injective (fderiv ℝ sub1E_clamp2D v).toLinearMap := by
    intro w₁ w₂ hEq
    have hsub : fderiv ℝ sub1E_clamp2D v (w₁ - w₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
    ext i
    have hi : fderiv ℝ sub1E_clamp2D v (w₁ - w₂) i = 0 := by rw [hsub]; rfl
    rw [hcoord i, hfd i] at hi
    have h0 : sub1E_clampDeriv (v i) * (w₁ i - w₂ i) = 0 := by simpa [sub1E_proj2] using hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub1E_clampDeriv_pos_le_one _).1.ne')
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

set_option maxHeartbeats 1600000 in
/-- **Radial Normal-Scale Collar Restoration (`p1bStep3_uniDual_restore_subDisc0_collar`)**:
Given a height-2 grope `G : SmoothModelGrope4D b 2`, `0 < ρ ≤ 1/32`, and a smooth cap
`Δ : SmoothCap4D (b.subDisc 0 ρ)` agreeing with `(G.subGrope 0 ρ).1.stage.baseMap` on `{r_col ≤ ‖p.1‖}`
with `Disjoint (Δ.disc.framing '' OpenD2) (Set.range b.map)`, radially scales the normal fiber from `ρ` to `1`
on an outer collar annulus while leaving `core` (`v = 0`) and `discCoreMap4D` on `OpenD2` **100% unchanged**,
restoring exact `𝓝ˢ attachingCircle` collar agreement with `G.stage.baseMap`! -/
theorem p1bStep3_uniDual_restore_subDisc0_collar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hα0_2 : |(0 : ℝ)| ≤ gropeShiftBound 2)
    (hα0_16 : |(0 : ℝ)| ≤ 1 / 16)
    (Δ : SmoothCap4D (b.subDisc hα0_16 hρ0 hρ32))
    {r_col : ℝ} (hr_col : r_col < 1)
    (hΔ_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      Δ.disc.framing p = (G.subGrope hα0_2 hρ0 hρ32).1.stage.baseMap (handleToEuc4 p))
    (hΔ_open_bdy : Disjoint (Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b.map)) :
    ∃ (b_G : FramedDiskBoundary M K) (F : SmoothCap4D b_G),
      (∀ u : ClosedD2, F.disc.core u = Δ.disc.core u) ∧
      (∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D F.disc =ᶠ[𝓝 u] discCoreMap4D Δ.disc) ∧
      (∀ orient : SmoothOrientation4D M,
        discSelfInterSignSum orient F.disc = discSelfInterSignSum orient Δ.disc) ∧
      ((F.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (G.stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Set.range b_G.map ⊆ Set.range b.map := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let r₀ : ℝ := max r_col (3 / 4)
  have hr₀_ge_col : r_col ≤ r₀ := le_max_left _ _
  have hr₀_ge_34 : 3 / 4 ≤ r₀ := le_max_right _ _
  have hr₀_lt1 : r₀ < 1 := max_lt hr_col (by norm_num)
  let r₁ : ℝ := r₀ + (1 - r₀) / 4
  let r₂ : ℝ := r₀ + (1 - r₀) / 2
  let r₃ : ℝ := r₀ + 3 * (1 - r₀) / 4
  have hr₀_r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_r₃ : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have hr₃_1 : r₃ < 1 := by dsimp [r₃]; linarith
  -- Compact outer collar of `G.stage` inside `G.stage.baseOpenDom` yields uniform thickening `δ_dom > 0`.
  let K_ann : Set Euc4 := handleToEuc4 '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖}
  have hKann_cpt : IsCompact K_ann :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      isEmbedding_handleToEuc4.continuous
  have hKann_sub : K_ann ⊆ G.stage.baseOpenDom := by
    rintro _ ⟨p, hp, rfl⟩
    refine G.stage.base_subset_dom ⟨p, fun l => ?_, rfl⟩
    by_contra hlt; push Not at hlt
    have := punctureBall_norm_lt_quarter G.stage.genus_pos l hlt.le
    have hp' : r₀ ≤ ‖(p.1 : Euc2)‖ := hp
    linarith
  obtain ⟨δ_raw, hδraw0, hδraw_thick⟩ := hKann_cpt.exists_thickening_subset_open G.stage.isOpen_baseOpenDom hKann_sub
  let δ_dom : ℝ := min δ_raw (1 / 8)
  have hδ0 : 0 < δ_dom := lt_min hδraw0 (by norm_num)
  have hδ_raw : δ_dom ≤ δ_raw := min_le_left _ _
  have hδ_8 : δ_dom ≤ 1 / 8 := min_le_right _ _
  have hDom_box : ∀ u v : Euc2, r₀ ≤ ‖u‖ → ‖u‖ < 1 + δ_dom / 2 → ‖v‖ < 1 →
      euc2ProdToEuc4 (u, v) ∈ G.stage.baseOpenDom := by
    intro u v hu_lo hu_hi hv_lt
    by_cases hu1 : ‖u‖ ≤ 1
    · exact hKann_sub ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩), hu_lo, rfl⟩
    · push Not at hu1
      have hu_pos : 0 < ‖u‖ := by linarith
      let u₁ : Euc2 := ‖u‖⁻¹ • u
      have hu₁_norm : ‖u₁‖ = 1 := by
        dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let p₁ : StandardHandle :=
        (⟨u₁, mem_closedBall_zero_iff.mpr hu₁_norm.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩)
      have hp₁_K : handleToEuc4 p₁ ∈ K_ann := ⟨p₁, by simpa [p₁, hu₁_norm] using hr₀_lt1.le, rfl⟩
      refine hδraw_thick (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₁, hp₁_K, ?_⟩)
      rw [dist_eq_norm]
      have hdiff : euc2ProdToEuc4 (u, v) - handleToEuc4 p₁ = euc2ProdToEuc4 (u - u₁, 0) := by
        change euc2ProdToEuc4CLE_A8 (u, v) - euc2ProdToEuc4CLE_A8 (u₁, v) = euc2ProdToEuc4CLE_A8 (u - u₁, 0)
        rw [← map_sub]; congr 1; exact Prod.ext rfl (sub_self v)
      rw [hdiff]
      have hnorm_eq : ‖euc2ProdToEuc4 (u - u₁, (0 : Euc2))‖ = ‖u - u₁‖ := by
        have hsq : ‖euc2ProdToEuc4 (u - u₁, (0 : Euc2))‖ ^ 2 = ‖u - u₁‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u₁, (0 : Euc2))), norm_nonneg (u - u₁)]
      rw [hnorm_eq]
      have hu_diff : u - u₁ = (‖u‖ - 1) • u₁ := by
        dsimp [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [hu_diff, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one, abs_of_pos (by linarith)]
      linarith
  -- Smooth radial clamp `clampR(t)` equal to `t` on `[0, 1 + δ_dom / 8]` and `< 1 + δ_dom / 2` on `[r₀, ∞)`.
  let clampR : ℝ → ℝ := fun t =>
    let ψ := Real.smoothTransition ((t - (1 + δ_dom / 8)) / (δ_dom / 8))
    (1 - ψ) * t + ψ * (1 + δ_dom / 4)
  have hclampR_cd : ContDiff ℝ ∞ clampR := by
    have hψ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t - (1 + δ_dom / 8)) / (δ_dom / 8))) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact ((contDiff_const.sub hψ).mul contDiff_id).add (hψ.mul contDiff_const)
  have hclampR_eq : ∀ t : ℝ, t ≤ 1 + δ_dom / 8 → clampR t = t := fun t ht => by
    dsimp only [clampR]
    have hle : (t - (1 + δ_dom / 8)) / (δ_dom / 8) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hclampR_bounds : ∀ t : ℝ, r₀ ≤ t → r₀ ≤ clampR t ∧ clampR t < 1 + δ_dom / 2 := fun t ht => by
    dsimp only [clampR]
    set ψ := Real.smoothTransition ((t - (1 + δ_dom / 8)) / (δ_dom / 8))
    have h0 : 0 ≤ ψ := Real.smoothTransition.nonneg _
    have h1 : ψ ≤ 1 := Real.smoothTransition.le_one _
    by_cases hhi : 1 + δ_dom / 4 ≤ t
    · have hge1 : 1 ≤ (t - (1 + δ_dom / 8)) / (δ_dom / 8) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hψ1 : ψ = 1 := Real.smoothTransition.one_of_one_le hge1
      rw [hψ1]; constructor <;> linarith
    · push Not at hhi
      constructor <;> nlinarith
  -- Smooth normal-scale blend `sRad(t)` transitioning `ρ → 1` on `[r₂, r₃]`.
  let sRad : ℝ → ℝ := fun t =>
    ρ + (1 - ρ) * Real.smoothTransition ((t - r₂) / (r₃ - r₂))
  have hsRad_cd : ContDiff ℝ ∞ sRad :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hsRad_lo : ∀ t : ℝ, t ≤ r₂ → sRad t = ρ := fun t ht => by
    dsimp only [sRad]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; ring
  have hsRad_hi : ∀ t : ℝ, r₃ ≤ t → sRad t = 1 := fun t ht => by
    dsimp only [sRad]
    have hge : 1 ≤ (t - r₂) / (r₃ - r₂) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [Real.smoothTransition.one_of_one_le hge]; ring
  have hsRad_bounds : ∀ t : ℝ, ρ ≤ sRad t ∧ sRad t ≤ 1 := fun t => by
    dsimp only [sRad]
    have h0 := Real.smoothTransition.nonneg ((t - r₂) / (r₃ - r₂))
    have h1 := Real.smoothTransition.le_one ((t - r₂) / (r₃ - r₂))
    constructor <;> nlinarith
  -- Outer map `H_out(u, v) := (clampU u, sRad(‖u‖) • sub1E_clamp2D v)` defined on `{r₀ < ‖u‖}`.
  let clampU : Euc2 → Euc2 := fun u => (clampR ‖u‖ / ‖u‖) • u
  let H_out : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (clampU p.1, sRad ‖p.1‖ • sub1E_clamp2D p.2)
  have hHout_cd : ∀ z : Euc4, r₀ < ‖(euc4ToEuc2Prod z).1‖ → ContDiffAt ℝ ∞ H_out z := fun z hz => by
    have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1) z := (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2) z := (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm ℝ hu_ne).comp z h1
    have hclU : ContDiffAt ℝ ∞ (fun w : Euc4 => clampU (euc4ToEuc2Prod w).1) z :=
      (((hclampR_cd.contDiffAt.comp z hnorm).div hnorm (by linarith)).smul h1)
    have hscV : ContDiffAt ℝ ∞ (fun w : Euc4 => sRad ‖(euc4ToEuc2Prod w).1‖ • sub1E_clamp2D (euc4ToEuc2Prod w).2) z :=
      (hsRad_cd.contDiffAt.comp z hnorm).smul (sub1E_clamp2D_contDiff.contDiffAt.comp z h2)
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp z (hclU.prodMk hscV)
  have hHout_dom : ∀ z : Euc4, r₀ ≤ ‖(euc4ToEuc2Prod z).1‖ → H_out z ∈ G.stage.baseOpenDom := fun z hz => by
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have hbR := hclampR_bounds ‖(euc4ToEuc2Prod z).1‖ hz
    have hcl_norm : ‖clampU (euc4ToEuc2Prod z).1‖ = clampR ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [clampU]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
    have hv_norm : ‖sRad ‖(euc4ToEuc2Prod z).1‖ • sub1E_clamp2D (euc4ToEuc2Prod z).2‖ < 1 := by
      have hs := hsRad_bounds ‖(euc4ToEuc2Prod z).1‖
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [sub1E_clamp2D_norm_lt_one (euc4ToEuc2Prod z).2, norm_nonneg (sub1E_clamp2D (euc4ToEuc2Prod z).2)]
    exact hDom_box _ _ (hcl_norm ▸ hbR.1) (hcl_norm ▸ hbR.2) hv_norm
  have hHout_eq_idU : ∀ z : Euc4, r₀ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_dom / 8 →
      H_out z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, sRad ‖(euc4ToEuc2Prod z).1‖ • sub1E_clamp2D (euc4ToEuc2Prod z).2) := by
    intro z hlo hhi
    dsimp only [H_out, clampU]
    rw [hclampR_eq _ hhi, div_self (by linarith), one_smul]
  -- Glued global extension `F_ext : Euc4 → M`!
  let F_ext : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ r₁ then Δ.disc.extMap (sub1E_clamp4D z)
    else G.stage.baseMap (H_out z)
  have hAgree : ∀ z : Euc4, r₀ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r₂ →
      Δ.disc.extMap (sub1E_clamp4D z) = G.stage.baseMap (H_out z) := by
    intro z hlo hhi
    have hlt1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by linarith
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hlt1⟩,
       ⟨sub1E_clamp2D (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (sub1E_clamp2D_norm_lt_one _).le⟩)
    have harg : sub1E_clamp4D z = handleToEuc4 p := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact sub1E_clamp4D_euc2Prod _ _
    rw [harg, Δ.disc.extMap_eq p, hΔ_col p (hr₀_ge_col.trans hlo)]
    rw [hHout_eq_idU z hlo (by linarith), hsRad_lo _ hhi]
    exact uniDual_03B_subStage0_baseMap_eq G.stage hρ0 hρ32 (by norm_num) (hr₀_ge_34.trans hlo)
  have hF_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ r₂ → F_ext z = Δ.disc.extMap (sub1E_clamp4D z) := by
    intro z hle; dsimp only [F_ext]; split_ifs with h
    · rfl
    · exact (hAgree z (by linarith) hle).symm
  have hF_out : ∀ z : Euc4, r₀ ≤ ‖(euc4ToEuc2Prod z).1‖ → F_ext z = G.stage.baseMap (H_out z) := by
    intro z hge; dsimp only [F_ext]; split_ifs with h
    · exact hAgree z hge (by linarith)
    · rfl
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_ext := by
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r₂
    · have hU : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₂} :=
        isOpen_lt (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const
      have hev : F_ext =ᶠ[𝓝 z] fun w => Δ.disc.extMap (sub1E_clamp4D w) :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun w hw => hF_in w hw.le
      exact (Δ.disc.contMDiff_extMap.comp sub1E_clamp4D_contDiff.contMDiff).contMDiffAt.congr_of_eventuallyEq hev
    · have hgt : r₀ < ‖(euc4ToEuc2Prod z).1‖ := by linarith [not_lt.mp hlt]
      have hU : IsOpen {w : Euc4 | r₀ < ‖(euc4ToEuc2Prod w).1‖} :=
        isOpen_lt continuous_const (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm
      have hev : F_ext =ᶠ[𝓝 z] fun w => G.stage.baseMap (H_out w) :=
        Filter.eventually_of_mem (hU.mem_nhds hgt) fun w hw => hF_out w hw.le
      have hbm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G.stage.baseMap (H_out z) :=
        G.stage.contMDiffOn_baseMap.contMDiffAt (G.stage.isOpen_baseOpenDom.mem_nhds (hHout_dom z hgt.le))
      exact (hbm.comp z (hHout_cd z hgt).contMDiffAt).congr_of_eventuallyEq hev
  -- Boundary `b_G := b.map ∘ attMap` (via `sub1E_clamp2D`).
  let hMap : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨sub1E_clamp2D p.2.1, mem_closedBall_zero_iff.mpr (sub1E_clamp2D_norm_lt_one _).le⟩)
  have hhMap_cont : Continuous hMap :=
    Continuous.prodMk continuous_fst
      (Continuous.subtype_mk (sub1E_clamp2D_contDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ h =>
    Prod.ext (by simpa [hMap] using congrArg Prod.fst h)
      (Subtype.ext (sub1E_clamp2D_inj (by simpa [hMap] using congrArg (fun q : StandardHandle => q.2.1) h)))
  let attMap : attachingRegion → attachingRegion := fun q => ⟨hMap q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ((Continuous.subtype_mk (hhMap_cont.comp continuous_subtype_val) _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hhMap_inj (congrArg Subtype.val h)))).isEmbedding
  let b_G : FramedDiskBoundary M K :=
    { map := b.map ∘ attMap
      isEmbedding := b.isEmbedding.comp hatt_emb
      disjoint_obstacle := b.disjoint_obstacle.mono_left (range_comp_subset_range _ _) }
  have hF_agrees_bG : ∀ q : attachingRegion, F_ext (handleToEuc4 q.1) = b_G.map q := fun q => by
    have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hF_out (handleToEuc4 q.1) (by simpa [handleToEuc4, hq1] using hr₀_lt1.le)]
    rw [hHout_eq_idU (handleToEuc4 q.1) (by simpa [handleToEuc4, hq1] using hr₀_lt1.le)
      (by simpa [handleToEuc4, hq1] using (by linarith : (1 : ℝ) ≤ 1 + δ_dom / 8))]
    have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by simpa [handleToEuc4] using hq1
    rw [h1, hsRad_hi 1 hr₃_1.le, one_smul]
    exact G.stage.agrees_b (attMap q)
  have hF_disj_K : Disjoint (Set.range (fun p : StandardHandle => F_ext (handleToEuc4 p))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    dsimp only at hK
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₂
    · rw [hF_in (handleToEuc4 p) (by simpa [handleToEuc4] using hle)] at hK
      have harg : sub1E_clamp4D (handleToEuc4 p) = handleToEuc4 (hMap p) := sub1E_clamp4D_euc2Prod p.1.1 p.2.1
      rw [harg, Δ.disc.extMap_eq] at hK
      exact Set.disjoint_left.mp Δ.disc.disjoint_K (mem_range_self (hMap p)) hK
    · push Not at hle
      rw [hF_out (handleToEuc4 p) (by simpa [handleToEuc4] using (by linarith : r₀ ≤ ‖(p.1 : Euc2)‖))] at hK
      rw [hHout_eq_idU (handleToEuc4 p) (by simpa [handleToEuc4] using (by linarith : r₀ ≤ ‖(p.1 : Euc2)‖))
        (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans (by linarith))] at hK
      have hs := hsRad_bounds ‖(p.1 : Euc2)‖
      let p' : StandardHandle :=
        (p.1, ⟨sRad ‖(p.1 : Euc2)‖ • sub1E_clamp2D p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          nlinarith [sub1E_clamp2D_norm_lt_one p.2.1, norm_nonneg (sub1E_clamp2D p.2.1)])⟩)
      have hp'_punc : p' ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter G.stage.genus_pos l hlt.le
        change ‖(p.1 : Euc2)‖ < 1 / 4 at this; linarith
      have hmem : G.stage.baseMap (handleToEuc4 p') ∈ G.stage.toThickened.thickening :=
        G.stage.thickening_eq ▸ Or.inl ⟨handleToEuc4 p', ⟨p', hp'_punc, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp G.stage.toThickened.disjoint_K hmem (by simpa [p', handleToEuc4] using hK)
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)) := by
    intro p
    let z := handleToEuc4 p
    by_cases hlt : ‖(p.1 : Euc2)‖ < r₂
    · have hU : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₂} :=
        isOpen_lt (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const
      have hev : F_ext =ᶠ[𝓝 z] fun w => Δ.disc.extMap (sub1E_clamp4D w) :=
        Filter.eventually_of_mem (hU.mem_nhds (by simpa [z, handleToEuc4] using hlt)) fun w hw => hF_in w hw.le
      have harg : sub1E_clamp4D z = handleToEuc4 (hMap p) := sub1E_clamp4D_euc2Prod p.1.1 p.2.1
      have hFz : F_ext z = Δ.disc.extMap (handleToEuc4 (hMap p)) := by rw [hev.self_of_nhds]; dsimp only; rw [harg]
      have hce : (chartAt Euc4 (F_ext z) ∘ F_ext) =ᶠ[𝓝 z]
          (chartAt Euc4 (Δ.disc.extMap (handleToEuc4 (hMap p))) ∘ Δ.disc.extMap) ∘ sub1E_clamp4D := by
        rw [hFz]; exact hev.fun_comp _
      rw [hce.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (Δ.disc.extMap (handleToEuc4 (hMap p))) ∘ Δ.disc.extMap)
          (sub1E_clamp4D z) := by
        rw [harg]
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
            (handleToEuc4 (hMap p)) Δ.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp z hd1 (sub1E_clamp4D_contDiff.differentiable (by decide) z), harg]
      exact (Δ.bij_fderiv (hMap p)).comp (sub1E_clamp4D_bij_fderiv z)
    · have hgt : r₀ < ‖(p.1 : Euc2)‖ := by linarith [not_lt.mp hlt]
      have hle1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      let H_loc : Euc4 → Euc4 := fun w =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, sRad ‖(euc4ToEuc2Prod w).1‖ • sub1E_clamp2D (euc4ToEuc2Prod w).2)
      have hU : IsOpen {w : Euc4 | r₀ < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 + δ_dom / 8} :=
        (isOpen_lt continuous_const (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm).inter
          (isOpen_lt (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const)
      have hzU : z ∈ {w : Euc4 | r₀ < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 + δ_dom / 8} := by
        simpa [z, handleToEuc4] using ⟨hgt, by linarith⟩
      have hev : F_ext =ᶠ[𝓝 z] G.stage.baseMap ∘ H_loc :=
        Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => by
          rw [hF_out w hw.1.le, hHout_eq_idU w hw.1.le hw.2.le]; rfl
      have hHz_eq : H_loc z = H_out z := (hHout_eq_idU z (by simpa [z, handleToEuc4] using hgt.le)
        (by simpa [z, handleToEuc4] using hle1.trans (by linarith))).symm
      have hFz : F_ext z = G.stage.baseMap (H_loc z) := hev.self_of_nhds
      have hce : (chartAt Euc4 (F_ext z) ∘ F_ext) =ᶠ[𝓝 z]
          (chartAt Euc4 (G.stage.baseMap (H_loc z)) ∘ G.stage.baseMap) ∘ H_loc := by
        rw [hFz]; exact hev.fun_comp _
      rw [hce.fderiv_eq]
      have hHz_dom : H_loc z ∈ G.stage.baseOpenDom := hHz_eq ▸ hHout_dom z (by simpa [z, handleToEuc4] using hgt.le)
      have hd_bm : DifferentiableAt ℝ (chartAt Euc4 (G.stage.baseMap (H_loc z)) ∘ G.stage.baseMap) (H_loc z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (H_loc z)
            (G.stage.contMDiffOn_baseMap.contMDiffAt (G.stage.isOpen_baseOpenDom.mem_nhds hHz_dom)))).differentiableAt (by simp)
      -- Explicit `HasFDerivAt` for `H_loc` at `z`: block lower-triangular with `I_2` and `sRad ‖u‖ • fderiv sub1E_clamp2D v`!
      have hu_ne : p.1.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have h1_d : DifferentiableAt ℝ (fun u : Euc2 => sRad ‖u‖) p.1.1 :=
        (hsRad_cd.differentiable (by decide) _).comp p.1.1 ((contDiffAt_norm (n := ∞) ℝ hu_ne).differentiableAt (by simp))
      have h2_d : DifferentiableAt ℝ sub1E_clamp2D p.2.1 :=
        sub1E_clamp2D_contDiff.differentiable (by decide) _
      let f_s : Euc4 → ℝ := fun w => sRad ‖(euc4ToEuc2Prod w).1‖
      let f_v : Euc4 → Euc2 := fun w => sub1E_clamp2D (euc4ToEuc2Prod w).2
      have hz1 : ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap) z = p.1.1 := by
        simp [z, handleToEuc4]
      have hz2 : ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap) z = p.2.1 := by
        simp [z, handleToEuc4]
      have hfs_at : HasFDerivAt f_s ((fderiv ℝ (fun u : Euc2 => sRad ‖u‖) p.1.1).comp
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)) z := by
        have hcomp := (hz1.symm ▸ h1_d.hasFDerivAt).comp z
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt
        rw [hz1] at hcomp; exact hcomp
      have hfv_at : HasFDerivAt f_v ((fderiv ℝ sub1E_clamp2D p.2.1).comp
          ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)) z := by
        have hcomp := (hz2.symm ▸ h2_d.hasFDerivAt).comp z
          ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt
        rw [hz2] at hcomp; exact hcomp
      have hprod_at : HasFDerivAt H_loc
          (euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
            (((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).prod
              ((f_s z • ((fderiv ℝ sub1E_clamp2D p.2.1).comp
                  ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap))) +
                ((fderiv ℝ (fun u : Euc2 => sRad ‖u‖) p.1.1).comp
                  ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).smulRight (f_v z)))) z := by
        have hsm := hfs_at.smul hfv_at
        have hfst := ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt (x := z)
        exact euc2ProdToEuc4CLE_A8.toContinuousLinearMap.hasFDerivAt.comp z (hfst.prodMk hsm)
      have hHloc_bij : Function.Bijective (fderiv ℝ H_loc z) := by
        rw [hprod_at.fderiv]
        have hinj : Function.Injective (fderiv ℝ H_loc z).toLinearMap := by
          rw [hprod_at.fderiv, injective_iff_map_eq_zero]
          intro w hw
          have hpair0 := euc2ProdToEuc4CLE_A8.injective (hw.trans (map_zero _).symm)
          have hw1 : (euc4ToEuc2Prod w).1 = 0 := congrArg Prod.fst hpair0
          have hw2_raw := congrArg Prod.snd hpair0
          change f_s z • fderiv ℝ sub1E_clamp2D p.2.1 (euc4ToEuc2Prod w).2 +
            fderiv ℝ (fun u : Euc2 => sRad ‖u‖) p.1.1 (euc4ToEuc2Prod w).1 • f_v z = 0 at hw2_raw
          rw [hw1, map_zero, zero_smul, add_zero] at hw2_raw
          have hfs_pos : f_s z ≠ 0 := by
            have := (hsRad_bounds ‖(euc4ToEuc2Prod z).1‖).1; dsimp [f_s]; linarith
          have hfd_zero : fderiv ℝ sub1E_clamp2D p.2.1 (euc4ToEuc2Prod w).2 = 0 :=
            (smul_eq_zero.mp hw2_raw).resolve_left hfs_pos
          have hw2 : (euc4ToEuc2Prod w).2 = 0 :=
            (uniDual_03B_sub1E_clamp2D_bij_fderiv p.2.1).1 (hfd_zero.trans (map_zero _).symm)
          calc w = euc2ProdToEuc4 (euc4ToEuc2Prod w) := (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
            _ = euc2ProdToEuc4 (0, 0) := congrArg euc2ProdToEuc4 (Prod.ext hw1 hw2)
            _ = 0 := map_zero euc2ProdToEuc4CLE_A8
        rw [← hprod_at.fderiv]
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      rw [fderiv_comp z hd_bm hprod_at.differentiableAt]
      exact (G.stage.bij_fderiv_baseMap (H_loc z) hHz_dom).comp hHloc_bij
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => F_ext (handleToEuc4 q)) U := fun p => by
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 p) hF_cd.contMDiffAt)
    let f' := fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)
    let e_lin : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective f'
      (LinearMap.ker_eq_bot.mpr (hbij p).1) (LinearMap.range_eq_top.mpr (hbij p).2)
    have hst : HasStrictFDerivAt (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext)
        (e_lin : Euc4 →L[ℝ] Euc4) (handleToEuc4 p) :=
      hcd.hasStrictFDerivAt (by simp)
    let φ := hst.toOpenPartialHomeomorph _
    exact ⟨handleToEuc4 ⁻¹' φ.source,
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _)),
      fun a ha b hb hEq => isEmbedding_handleToEuc4.injective
        (φ.injOn ha hb (congrArg (chartAt Euc4 (F_ext (handleToEuc4 p))) hEq))⟩
  let disc_G : CInfFramedDisc b_G :=
    { framing := ContinuousMap.mk (fun p => F_ext (handleToEuc4 p))
        (hF_cd.continuous.comp isEmbedding_handleToEuc4.continuous)
      locally_injective := hloc_inj
      agrees_boundary := hF_agrees_bG
      disjoint_K := hF_disj_K
      extMap := F_ext
      contMDiff_extMap := hF_cd
      extMap_eq := fun _ => rfl }
  have hopen_disj_bG : Disjoint (disc_G.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_G.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    have hb_mem : b_G.map q ∈ Set.range b.map := ⟨attMap q, rfl⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₂
    · have h1 : disc_G.framing p = Δ.disc.framing (hMap p) := by
        change F_ext (handleToEuc4 p) = _
        rw [hF_in (handleToEuc4 p) (by simpa [handleToEuc4] using hle)]
        have harg : sub1E_clamp4D (handleToEuc4 p) = handleToEuc4 (hMap p) := sub1E_clamp4D_euc2Prod p.1.1 p.2.1
        rw [harg, Δ.disc.extMap_eq]
      exact Set.disjoint_left.mp hΔ_open_bdy ⟨hMap p, hp, h1.symm⟩ (hEq ▸ hb_mem)
    · push Not at hle
      have h1 : disc_G.framing p = G.stage.baseMap (H_out (handleToEuc4 p)) := by
        change F_ext (handleToEuc4 p) = _
        exact hF_out (handleToEuc4 p) (by simpa [handleToEuc4] using (by linarith : r₀ ≤ ‖(p.1 : Euc2)‖))
      rw [hHout_eq_idU (handleToEuc4 p) (by simpa [handleToEuc4] using (by linarith : r₀ ≤ ‖(p.1 : Euc2)‖))
        (by simpa [handleToEuc4] using hlt1.le.trans (by linarith))] at h1
      have hs := hsRad_bounds ‖(p.1 : Euc2)‖
      let p' : StandardHandle :=
        (p.1, ⟨sRad ‖(p.1 : Euc2)‖ • sub1E_clamp2D p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          nlinarith [sub1E_clamp2D_norm_lt_one p.2.1, norm_nonneg (sub1E_clamp2D p.2.1)])⟩)
      have hp'_punc : p' ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter G.stage.genus_pos l hlt.le
        change ‖(p.1 : Euc2)‖ < 1 / 4 at this; linarith
      have hq_punc : (attMap q).1 ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter G.stage.genus_pos l hlt.le
        have hq1 : ‖((attMap q).1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp (attMap q).2
        linarith
      have hEq_bm : G.stage.baseMap (handleToEuc4 p') = G.stage.baseMap (handleToEuc4 (attMap q).1) := by
        rw [G.stage.agrees_b (attMap q)]
        change G.stage.baseMap (handleToEuc4 p') = b_G.map q
        simpa [p', handleToEuc4] using h1.symm.trans hEq.symm
      have hEq_h := isEmbedding_handleToEuc4.injective
        (G.stage.injOn_base ⟨p', hp'_punc, rfl⟩ ⟨(attMap q).1, hq_punc, rfl⟩ hEq_bm)
      have h1_eq : (p.1 : Euc2) = ((attMap q).1.1 : Euc2) := by
        change (p'.1 : Euc2) = ((attMap q).1.1 : Euc2)
        exact congrArg (fun r : StandardHandle => (r.1 : Euc2)) hEq_h
      have hq1 : ‖((attMap q).1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp (attMap q).2
      rw [h1_eq, hq1] at hlt1; exact lt_irrefl _ hlt1
  let F : SmoothCap4D b_G := { disc := disc_G, bij_fderiv := hbij, open_disj_bdy := hopen_disj_bG }
  have hcore_eq : ∀ u : ClosedD2, F.disc.core u = Δ.disc.core u := fun u => by
    let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change F_ext (handleToEuc4 p0) = Δ.disc.framing p0
    by_cases hle : ‖(u : Euc2)‖ ≤ r₂
    · rw [hF_in (handleToEuc4 p0) (by simpa [p0, handleToEuc4] using hle)]
      have harg : sub1E_clamp4D (handleToEuc4 p0) = handleToEuc4 p0 := by
        change sub1E_clamp4D (euc2ProdToEuc4 (u.1, 0)) = euc2ProdToEuc4 (u.1, 0)
        rw [sub1E_clamp4D_euc2Prod, sub1E_clamp2D_zero]
      rw [harg, Δ.disc.extMap_eq]
    · push Not at hle
      rw [hF_out (handleToEuc4 p0) (by simpa [p0, handleToEuc4] using (by linarith : r₀ ≤ ‖(u : Euc2)‖)),
        hHout_eq_idU (handleToEuc4 p0) (by simpa [p0, handleToEuc4] using (by linarith : r₀ ≤ ‖(u : Euc2)‖))
          (by simpa [p0, handleToEuc4] using (mem_closedBall_zero_iff.mp u.2).trans (by linarith))]
      rw [hΔ_col p0 (by linarith)]
      have hsub := uniDual_03B_subStage0_baseMap_eq G.stage hρ0 hρ32 (hα0_2.trans (gropeShiftBound_le_200 2))
        (u := u.1) (v := 0) (by linarith)
      have hzero : sRad ‖(euc4ToEuc2Prod (handleToEuc4 p0)).1‖ • sub1E_clamp2D (euc4ToEuc2Prod (handleToEuc4 p0)).2 = 0 := by
        simp [p0, handleToEuc4, sub1E_clamp2D_zero]
      rw [hzero]
      change G.stage.baseMap (euc2ProdToEuc4 (u.1, 0)) =
        (G.stage.subStage (hα0_2.trans (gropeShiftBound_le_200 2)) hρ0 hρ32).baseMap (euc2ProdToEuc4 (u.1, 0))
      simpa using hsub.symm
  have hopen_eq : ∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D F.disc =ᶠ[𝓝 u] discCoreMap4D Δ.disc := fun u hu => by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    have hw_cl : w ∈ ClosedD2 := ball_subset_closedBall hw
    rw [discCoreMap4D_eq_core F.disc ⟨w, hw_cl⟩, discCoreMap4D_eq_core Δ.disc ⟨w, hw_cl⟩, hcore_eq]
  have hcollar : (F.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (G.stage.baseMap ∘ complexTwoToEuc4CLE_A8) := by
    let V : Set complexTwoSpace := {w : complexTwoSpace | r₃ < ‖w.1‖ ∧ ‖w.1‖ < 1 + δ_dom / 8 ∧ ‖w.2‖ < 1 / 4}
    have hV_o : IsOpen V :=
      (isOpen_lt continuous_const continuous_fst.norm).inter
        ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
    have hAtt_V : attachingCircle ⊆ V := by
      rintro ⟨z, w⟩ hzw
      obtain ⟨hz, hw⟩ := attachingCircle_iff.mp hzw
      refine ⟨by linarith, by linarith, by rw [hw, norm_zero]; norm_num⟩
    refine Filter.eventually_of_mem (hV_o.mem_nhdsSet.mpr hAtt_V) fun w hw => ?_
    change F_ext (complexTwoToEuc4CLE_A8 w) = G.stage.baseMap (complexTwoToEuc4CLE_A8 w)
    have h1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ = ‖w.1‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact complexToEuc2CLE_A8_norm w.1
    have h2 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ = ‖w.2‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact complexToEuc2CLE_A8_norm w.2
    rw [hF_out _ (by rw [h1]; linarith [hw.1]), hHout_eq_idU _ (by rw [h1]; linarith [hw.1]) (by rw [h1]; exact hw.2.1.le),
      hsRad_hi _ (by rw [h1]; exact hw.1.le), one_smul, sub1E_clamp2D_eq_self (by rw [h2]; exact hw.2.2.le),
      euc2ProdToEuc4_euc4ToEuc2Prod]
  exact ⟨b_G, F, hcore_eq, hopen_eq,
    fun orient => uniDual_03B_discSelfInterSignSum_eq_of_core_eq orient F Δ hcore_eq hopen_eq,
    hcollar, range_comp_subset_range attMap b.map⟩

end RestoreSubDisc0Collar

/-! ## Section 2 — Globally Pairwise-Disjoint `(+)`-Side Open Rooms at `(3, 10)` -/

section Half2PlusRoomsAndContract

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] in
private lemma uniDual_03B_openCaps_disj_body_of_leaf
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 2)
    (hleaf : ∀ i : GropeLeafCapIndex G,
      Disjoint ((gropeLeafCap G i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) G.bodyCarrier) :
    Disjoint G.openCapsCarrier G.bodyCarrier := by
  rw [Set.disjoint_left]; intro y hyO hyB
  rcases hyO with hA | hB
  · rcases mem_iUnion.mp hA with ⟨j₁, hA'⟩
    rcases hA' with hAA | hAB
    · rcases mem_iUnion.mp hAA with ⟨j₂, hyC⟩
      exact Set.disjoint_left.mp (hleaf ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩) hyC hyB
    · rcases mem_iUnion.mp hAB with ⟨j₂, hyC⟩
      exact Set.disjoint_left.mp (hleaf ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩) hyC hyB
  · rcases mem_iUnion.mp hB with ⟨j₁, hB'⟩
    rcases hB' with hBA | hBB
    · rcases mem_iUnion.mp hBA with ⟨j₂, hyC⟩
      exact Set.disjoint_left.mp (hleaf ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩) hyC hyB
    · rcases mem_iUnion.mp hBB with ⟨j₂, hyC⟩
      exact Set.disjoint_left.mp (hleaf ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩) hyC hyB

omit [SecondCountableTopology M] in
private lemma uniDual_03B_capsCarrier_sub_openCaps_union_body
    {K_obs : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b h),
      G.capsCarrier ⊆ G.openCapsCarrier ∪ G.bodyCarrier
  | 0, _, C => by
      rintro _ ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact Or.inl ⟨p, hp, rfl⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hp))
        exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).symm⟩
  | _ + 1, _, G => by
      rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hy⟩
        rcases uniDual_03B_capsCarrier_sub_openCaps_union_body (G.childA j) hy with ho | hb
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, ho⟩))
        · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
      · rcases mem_iUnion.mp hB with ⟨j, hy⟩
        rcases uniDual_03B_capsCarrier_sub_openCaps_union_body (G.childB j) hy with ho | hb
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ho⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hb⟩))

set_option maxHeartbeats 800000 in
/-- **Globally Pairwise-Disjoint `(+)`-Side Open Rooms (`p1bStep3_uniDual_half2_posRooms`)**:
Builds globally pairwise-disjoint open rooms `V_pos k t⁺` at exact mixed-chain radius `(3, 10)`
containing `(P2.G7_pos₂ k t⁺).grope.carrier \ Set.range (P2.G7_pos₂ k t⁺).b.map`, avoiding
`OG.obstacleWExt`, `Set.range (P2.G7_pos₂ k t⁺).b.map`, ALL `(P2.T6₂ l).baseCarrier`, ALL
`Set.range (P2.G7_neg l s⁻).disc.disc.core`, and ALL OTHER `(P2.G7_pos₂ l u⁺).grope.carrier`! -/
theorem p1bStep3_uniDual_half2_posRooms
    (P2 : P1BStep3Prop181Step2Data D H5) :
    ∃ V_pos : ∀ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} → Set M,
      (∀ k t, IsOpen (V_pos k t)) ∧
      (∀ k t, (P2.G7_pos₂ k t).grope.carrier \ Set.range (P2.G7_pos₂ k t).b.map ⊆ V_pos k t) ∧
      (∀ k t, Disjoint (V_pos k t) (Set.range (P2.G7_pos₂ k t).b.map)) ∧
      (∀ k t, Disjoint (V_pos k t) OG.obstacleWExt) ∧
      (∀ k t l, Disjoint (V_pos k t) (P2.T6₂ l).baseCarrier) ∧
      (∀ k t l s, Disjoint (V_pos k t) (Set.range (P2.G7_neg l s).disc.disc.core)) ∧
      (Pairwise fun a b : Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} =>
        Disjoint (V_pos a.1 a.2) (V_pos b.1 b.2)) ∧
      (Pairwise fun a b : Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} =>
        Disjoint (V_pos a.1 a.2) (P2.G7_pos₂ b.1 b.2).grope.carrier) ∧
      (∀ k t, ∀ x ∈ V_pos k t,
        P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let PlusIdx := Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}
  let MinusIdx := Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}
  have hBase_cl : IsClosed (⋃ l : OG.κ, (P2.T6₂ l).baseCarrier) :=
    (p1bStep3_t6_baseCarrier_locallyFinite P2.T6₂).isClosed_iUnion fun l =>
      (P2.T6₂ l).isCompact_baseCarrier.isClosed
  have hNeg_cl : IsClosed (⋃ a : MinusIdx, Set.range (P2.G7_neg a.1 a.2).disc.disc.core) := by
    have hlf : LocallyFinite (fun a : MinusIdx => Set.range (P2.G7_neg a.1 a.2).disc.disc.core) :=
      p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by norm_num) (by norm_num)
        (fun k t => Set.range (P2.G7_neg k t).disc.disc.core) P2.G7_neg_mixed
    exact hlf.isClosed_iUnion fun a => (isCompact_range (P2.G7_neg a.1 a.2).disc.disc.core.continuous).isClosed
  let Z_all : Set M :=
    OG.obstacleWExt ∪ (⋃ l : OG.κ, (P2.T6₂ l).baseCarrier) ∪
      (⋃ a : MinusIdx, Set.range (P2.G7_neg a.1 a.2).disc.disc.core)
  have hZall_cl : IsClosed Z_all := (OG.isClosed_obstacleWExt.union hBase_cl).union hNeg_cl
  have hPos_lf : LocallyFinite (fun a : PlusIdx => (P2.G7_pos₂ a.1 a.2).grope.carrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by norm_num) (by norm_num)
      (fun k t => (P2.G7_pos₂ k t).grope.carrier) P2.G7_pos_mixed
  let G_other (a : PlusIdx) : Set M := ⋃ b : {b : PlusIdx // b ≠ a}, (P2.G7_pos₂ b.1.1 b.1.2).grope.carrier
  have hGother_cl : ∀ a : PlusIdx, IsClosed (G_other a) := fun a =>
    (hPos_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun b =>
      ((SmoothModelGrope4D.isCompact_bodyCarrier (P2.G7_pos₂ b.1.1 b.1.2).grope).union
        (SmoothModelGrope4D.isCompact_capsCarrier (P2.G7_pos₂ b.1.1 b.1.2).grope)).isClosed
  have hb_cl : ∀ a : PlusIdx, IsClosed (Set.range (P2.G7_pos₂ a.1 a.2).b.map) := fun a => by
    let _ : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact (isCompact_range (P2.G7_pos₂ a.1 a.2).b.isEmbedding.continuous).isClosed
  let B310 (k : OG.κ) : Set M :=
    {x : M | P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hB310_o : ∀ k, IsOpen (B310 k) := fun k =>
    p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by norm_num)) _
  have hex_rad : ∀ (a : PlusIdx) (y : M),
      y ∈ (P2.G7_pos₂ a.1 a.2).grope.carrier \ Set.range (P2.G7_pos₂ a.1 a.2).b.map →
      ∃ ρ : ℝ, 0 < ρ ∧ ball y ρ ⊆ B310 a.1 \ (Z_all ∪ Set.range (P2.G7_pos₂ a.1 a.2).b.map) ∧
        ball y (3 * ρ) ⊆ (G_other a)ᶜ := by
    intro a y ⟨hyG, hynb⟩
    have hyB : y ∈ B310 a.1 := P2.G7_pos_mixed a.1 a.2 y hyG
    have hyZ : y ∉ Z_all ∪ Set.range (P2.G7_pos₂ a.1 a.2).b.map := by
      rintro (((hObs | hBase) | hNeg) | hb)
      · exact Set.disjoint_left.mp (P2.G7_pos₂ a.1 a.2).obs_clear hyG hObs
      · rcases mem_iUnion.mp hBase with ⟨l, hl⟩
        by_cases hkl : a.1 = l
        · subst hkl; exact Set.disjoint_left.mp (P2.G7_pos_open_own a.1 a.2) ⟨hyG, hynb⟩ hl
        · exact Set.disjoint_left.mp (P2.G7_pos_foreign_base a.1 a.2 l hkl) hyG hl
      · rcases mem_iUnion.mp hNeg with ⟨b, hb⟩
        exact Set.disjoint_left.mp (P2.G7_neg_disj_G7_pos b.1 b.2 a.1 a.2) hb hyG
      · exact hynb hb
    have hyO : y ∉ G_other a := by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨b, hba⟩, hyb⟩
      by_cases hk : b.1 = a.1
      · rcases a with ⟨ka, ta⟩; rcases b with ⟨kb, tb⟩; dsimp only at hk; subst hk
        have ht : tb ≠ ta := fun h => hba (by subst h; rfl)
        exact Set.disjoint_left.mp (P2.G7_pos_pw_same kb ht) hyb hyG
      · exact Set.disjoint_left.mp (P2.G7_pos_pw_cross b.1 a.1 hk b.2 a.2) hyb hyG
    obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.isOpen_iff.mp ((hB310_o a.1).sdiff (hZall_cl.union (hb_cl a))) y ⟨hyB, hyZ⟩
    obtain ⟨r₂, hr₂0, hr₂_sub⟩ := Metric.isOpen_iff.mp (hGother_cl a).isOpen_compl y hyO
    refine ⟨min r₁ (r₂ / 3), lt_min hr₁0 (by positivity),
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub,
      (Metric.ball_subset_ball (by linarith [min_le_right r₁ (r₂ / 3)])).trans hr₂_sub⟩
  let rad (a : PlusIdx) (y : M) : ℝ :=
    if h : y ∈ (P2.G7_pos₂ a.1 a.2).grope.carrier \ Set.range (P2.G7_pos₂ a.1 a.2).b.map
    then (hex_rad a y h).choose else 0
  let V_pos (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) : Set M :=
    ⋃ (y : M) (_ : y ∈ (P2.G7_pos₂ k t).grope.carrier \ Set.range (P2.G7_pos₂ k t).b.map), ball y (rad ⟨k, t⟩ y)
  refine ⟨V_pos, fun k t => isOpen_biUnion fun _ _ => isOpen_ball, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t y hy
    refine mem_biUnion hy ?_
    have hpos : 0 < rad ⟨k, t⟩ y := by dsimp [rad]; rw [dite_eq_left hy]; exact (hex_rad ⟨k, t⟩ y hy).choose_spec.1
    exact mem_ball_self hpos
  · intro k t; rw [Set.disjoint_left]; intro x hx hb
    rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    have hsub : ball y (rad ⟨k, t⟩ y) ⊆ B310 k \ (Z_all ∪ Set.range (P2.G7_pos₂ k t).b.map) := by
      dsimp [rad]; rw [dite_eq_left hy]; exact (hex_rad ⟨k, t⟩ y hy).choose_spec.2.1
    exact (hsub hxy).2 (Or.inr hb)
  · intro k t; rw [Set.disjoint_left]; intro x hx hObs
    rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    have hsub : ball y (rad ⟨k, t⟩ y) ⊆ B310 k \ (Z_all ∪ Set.range (P2.G7_pos₂ k t).b.map) := by
      dsimp [rad]; rw [dite_eq_left hy]; exact (hex_rad ⟨k, t⟩ y hy).choose_spec.2.1
    exact (hsub hxy).2 (Or.inl (Or.inl (Or.inl hObs)))
  · intro k t l; rw [Set.disjoint_left]; intro x hx hB
    rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    have hsub : ball y (rad ⟨k, t⟩ y) ⊆ B310 k \ (Z_all ∪ Set.range (P2.G7_pos₂ k t).b.map) := by
      dsimp [rad]; rw [dite_eq_left hy]; exact (hex_rad ⟨k, t⟩ y hy).choose_spec.2.1
    exact (hsub hxy).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hB⟩))))
  · intro k t l s; rw [Set.disjoint_left]; intro x hx hN
    rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    have hsub : ball y (rad ⟨k, t⟩ y) ⊆ B310 k \ (Z_all ∪ Set.range (P2.G7_pos₂ k t).b.map) := by
      dsimp [rad]; rw [dite_eq_left hy]; exact (hex_rad ⟨k, t⟩ y hy).choose_spec.2.1
    exact (hsub hxy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, s⟩, hN⟩)))
  · intro a b hab; rw [Set.disjoint_left]; intro z hzA hzB
    rcases mem_iUnion₂.mp hzA with ⟨y₁, hy₁, hzy₁⟩
    rcases mem_iUnion₂.mp hzB with ⟨y₂, hy₂, hzy₂⟩
    have hpos1 : 0 < rad a y₁ := by dsimp [rad]; rw [dite_eq_left hy₁]; exact (hex_rad a y₁ hy₁).choose_spec.1
    have hpos2 : 0 < rad b y₂ := by dsimp [rad]; rw [dite_eq_left hy₂]; exact (hex_rad b y₂ hy₂).choose_spec.1
    have hr₁_sub : ball y₁ (3 * rad a y₁) ⊆ (G_other a)ᶜ := by
      dsimp [rad]; rw [dite_eq_left hy₁]; exact (hex_rad a y₁ hy₁).choose_spec.2.2
    have hr₂_sub : ball y₂ (3 * rad b y₂) ⊆ (G_other b)ᶜ := by
      dsimp [rad]; rw [dite_eq_left hy₂]; exact (hex_rad b y₂ hy₂).choose_spec.2.2
    have hd1 : dist z y₁ < rad a y₁ := mem_ball.mp hzy₁
    have hd2 : dist z y₂ < rad b y₂ := mem_ball.mp hzy₂
    have htri : dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
    rw [dist_comm y₁ z] at htri
    rcases le_total (rad a y₁) (rad b y₂) with hle | hle
    · have hlt : dist y₁ y₂ < 3 * rad b y₂ := by linarith
      exact hr₂_sub (mem_ball.mpr hlt) (mem_iUnion.mpr ⟨⟨a, hab⟩, hy₁.1⟩)
    · have hlt : dist y₂ y₁ < 3 * rad a y₁ := by rw [dist_comm]; linarith
      exact hr₁_sub (mem_ball.mpr hlt) (mem_iUnion.mpr ⟨⟨b, hab.symm⟩, hy₂.1⟩)
  · intro a b hab; rw [Set.disjoint_left]; intro z hzV hzG
    rcases mem_iUnion₂.mp hzV with ⟨y₁, hy₁, hzy₁⟩
    have hpos : 0 < rad a y₁ := by dsimp [rad]; rw [dite_eq_left hy₁]; exact (hex_rad a y₁ hy₁).choose_spec.1
    have hr₁_sub : ball y₁ (3 * rad a y₁) ⊆ (G_other a)ᶜ := by
      dsimp [rad]; rw [dite_eq_left hy₁]; exact (hex_rad a y₁ hy₁).choose_spec.2.2
    exact hr₁_sub (Metric.ball_subset_ball (by linarith) hzy₁) (mem_iUnion.mpr ⟨⟨b, hab.symm⟩, hzG⟩)
  · intro k t x hx
    rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    have hsub : ball y (rad ⟨k, t⟩ y) ⊆ B310 k \ (Z_all ∪ Set.range (P2.G7_pos₂ k t).b.map) := by
      dsimp [rad]; rw [dite_eq_left hy]; exact (hex_rad ⟨k, t⟩ y hy).choose_spec.2.1
    exact (hsub hxy).1

/-- Complete Half-2 `(+)`-side contraction & parallel auxiliary-cap package on `P2 : P1BStep3Prop181Step2Data`. -/
structure P1BStep3UniDualHalf2PlusPkg
    (P2 : P1BStep3Prop181Step2Data D H5) where
  R : P1BStep3UniDualDualRoomsPkg P2
  V_pos : ∀ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} → Set M
  V_pos_open : ∀ k t, IsOpen (V_pos k t)
  V_pos_bdy : ∀ k t, Disjoint (V_pos k t) (Set.range (P2.G7_pos₂ k t).b.map)
  V_pos_sub_Udual : ∀ k t, V_pos k t ⊆ R.U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  V_pos_obs : ∀ k t, Disjoint (V_pos k t) OG.obstacleWExt
  V_pos_base : ∀ k t l, Disjoint (V_pos k t) (P2.T6₂ l).baseCarrier
  V_pos_neg : ∀ k t l s, Disjoint (V_pos k t) (Set.range (P2.G7_neg l s).disc.disc.core)
  V_pos_pw : Pairwise fun a b : Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} =>
    Disjoint (V_pos a.1 a.2) (V_pos b.1 b.2)
  V_pos_mixed : ∀ k t, ∀ x ∈ V_pos k t,
    P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  F7_pos : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1)
  F7_pos_fin_dp : ∀ k t,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (F7_pos k t).disc.disc.core p.1 = (F7_pos k t).disc.disc.core p.2}.Finite
  F7_pos_open_sub_V : ∀ k t (u : ClosedD2), ‖(u : Euc2)‖ < 1 →
    (F7_pos k t).disc.disc.core u ∈ V_pos k t
  F7_pos_col : ∀ k t, ∃ r_f : ℝ, r_f < 1 ∧ ∀ u : ClosedD2, r_f ≤ ‖(u : Euc2)‖ →
    (F7_pos k t).disc.disc.core u = (P2.G7_pos₂ k t).grope.stage.baseMap (euc2ProdToEuc4 (u.1, 0))
  F7_pos_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F7_pos k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier
  F7_pos_foreign_base : ∀ k t l, k ≠ l →
    Disjoint (Set.range (F7_pos k t).disc.disc.core) (P2.T6₂ l).baseCarrier
  F7_pos_obs : ∀ k t, Disjoint (Set.range (F7_pos k t).disc.disc.core) OG.obstacleWExt
  F7_pos_pw_same : ∀ k, Pairwise fun t₁ t₂ =>
    Disjoint (Set.range (F7_pos k t₁).disc.disc.core) (Set.range (F7_pos k t₂).disc.disc.core)
  F7_pos_pw_cross : ∀ k l, k ≠ l → ∀ t₁ t₂,
    Disjoint (Set.range (F7_pos k t₁).disc.disc.core) (Set.range (F7_pos l t₂).disc.disc.core)
  F7_pos_disj_neg : ∀ k t l s,
    Disjoint (Set.range (F7_pos k t).disc.disc.core) (Set.range (P2.G7_neg l s).disc.disc.core)
  F7_pos_mixed : ∀ k t, ∀ x ∈ Set.range (F7_pos k t).disc.disc.core,
    P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  Δ_par : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) (s : Bool),
    SmoothCap4D ((P2.G7_pos₂ k t).b.subDisc (R.hα₁_16 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t))
  r_col : ∀ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} → Bool → ℝ
  hr_col_lt : ∀ k t s, r_col k t s < 1
  Δ_par_col : ∀ k t s (p : StandardHandle), r_col k t s ≤ ‖(p.1 : Euc2)‖ →
    (Δ_par k t s).disc.framing p =
      ((P2.G7_pos₂ k t).grope.subGrope (R.hα₁_gb2 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t)).1.stage.baseMap (handleToEuc4 p)
  Δ_par_open_sub_V : ∀ k t s,
    (Δ_par k t s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_pos k t
  Δ_par_rng_sub : ∀ k t s,
    Set.range (Δ_par k t s).disc.framing ⊆
      V_pos k t ∪ Set.range ((P2.G7_pos₂ k t).b.subDisc (R.hα₁_16 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t)).map
  Δ_par_disj_F7_pos_all : ∀ k t s l u,
    Disjoint (Set.range (Δ_par k t s).disc.framing) (Set.range (F7_pos l u).disc.disc.core)
  Δ_par_disj_neg : ∀ k t s l u,
    Disjoint (Set.range (Δ_par k t s).disc.framing) (Set.range (P2.G7_neg l u).disc.disc.core)
  Δ_par_disj_foreign_base : ∀ k t s l, k ≠ l →
    Disjoint (Set.range (Δ_par k t s).disc.framing) (P2.T6₂ l).baseCarrier
  Δ_par_mixed : ∀ k t s, ∀ x ∈ Set.range (Δ_par k t s).disc.framing,
    P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)

set_option maxHeartbeats 1600000 in
/-- **Simultaneous `F7_pos` + Parallel `Δ_par ±` Contraction (`p1bStep3_uniDual_half2_contract_pos_and_par`)**:
Contracts `{G2.subGrope 0 ρ₁, G2.subGrope α₁ ρ₁, G2.subGrope (-α₁) ρ₁}` simultaneously inside each
pairwise-disjoint open room `V_pos k t⁺ ⊆ R.U_dual (s(k, t⁺))`, producing BOTH the final balanced
`F7_pos k t⁺` at `(3, 10)` AND the parallel `Δ_par k t⁺ (±)` completely disjoint from ALL
`range F7_pos.core`, `G7_neg`, and foreign `baseCarrier`! -/
theorem p1bStep3_uniDual_half2_contract_pos_and_par
    (P2 : P1BStep3Prop181Step2Data D H5) :
    Nonempty (P1BStep3UniDualHalf2PlusPkg P2) := by
  classical
  obtain ⟨R⟩ := p1bStep3_uniDual_half2_dualRooms P2
  obtain ⟨V_pos₀, hV₀_o, hV₀_subG, hV₀_bdy, hV₀_obs, hV₀_base, hV₀_neg, hV₀_pw, hV₀_otherG, hV₀_mixed⟩ :=
    p1bStep3_uniDual_half2_posRooms P2
  let V_pos (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) : Set M :=
    V_pos₀ k t ∩ R.U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  have hV_o : ∀ k t, IsOpen (V_pos k t) := fun k t => (hV₀_o k t).inter (R.U_dual_open _)
  have hV_bdy : ∀ k t, Disjoint (V_pos k t) (Set.range (P2.G7_pos₂ k t).b.map) :=
    fun k t => (hV₀_bdy k t).mono_left inter_subset_left
  have hV_obs : ∀ k t, Disjoint (V_pos k t) OG.obstacleWExt := fun k t => (hV₀_obs k t).mono_left inter_subset_left
  have hV_base : ∀ k t l, Disjoint (V_pos k t) (P2.T6₂ l).baseCarrier := fun k t l => (hV₀_base k t l).mono_left inter_subset_left
  have hV_neg : ∀ k t l s, Disjoint (V_pos k t) (Set.range (P2.G7_neg l s).disc.disc.core) :=
    fun k t l s => (hV₀_neg k t l s).mono_left inter_subset_left
  have hV_pw : Pairwise fun a b : Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} =>
      Disjoint (V_pos a.1 a.2) (V_pos b.1 b.2) :=
    fun _ _ hne => (hV₀_pw hne).mono inter_subset_left inter_subset_left
  have hV_otherG : Pairwise fun a b : Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} =>
      Disjoint (V_pos a.1 a.2) (P2.G7_pos₂ b.1 b.2).grope.carrier :=
    fun _ _ hne => (hV₀_otherG hne).mono_left inter_subset_left
  have hV_mixed : ∀ k t, ∀ x ∈ V_pos k t,
      P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    fun k t x hx => hV₀_mixed k t x hx.1
  have hPer : ∀ (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
      ∃ (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
        (Δ_p : ∀ s : Bool, SmoothCap4D ((P2.G7_pos₂ k t).b.subDisc (R.hα₁_16 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t)))
        (r_p : Bool → ℝ),
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ F.disc.disc.core p.1 = F.disc.disc.core p.2}.Finite ∧
        (∀ u : ClosedD2, ‖(u : Euc2)‖ < 1 → F.disc.disc.core u ∈ V_pos k t) ∧
        (∃ r_f : ℝ, r_f < 1 ∧ ∀ u : ClosedD2, r_f ≤ ‖(u : Euc2)‖ →
          F.disc.disc.core u = (P2.G7_pos₂ k t).grope.stage.baseMap (euc2ProdToEuc4 (u.1, 0))) ∧
        (∀ u : ClosedD2, F.disc.disc.core u ∈ (P2.G7_pos₂ k t).grope.carrier ∪ V_pos k t) ∧
        (∀ s : Bool, r_p s < 1) ∧
        (∀ s (p : StandardHandle), r_p s ≤ ‖(p.1 : Euc2)‖ →
          (Δ_p s).disc.framing p =
            ((P2.G7_pos₂ k t).grope.subGrope (R.hα₁_gb2 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t)).1.stage.baseMap (handleToEuc4 p)) ∧
        (∀ s, (Δ_p s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_pos k t) ∧
        (∀ s, Set.range (Δ_p s).disc.framing ⊆
          V_pos k t ∪ Set.range ((P2.G7_pos₂ k t).b.subDisc (R.hα₁_16 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t)).map) ∧
        (∀ s, Disjoint (Set.range (Δ_p s).disc.framing) (Set.range F.disc.disc.core)) := by
    intro k t
    let α₁ := R.α₁ k t
    let ρ₁ := R.ρ₁ k t
    have hα₁_pos : 0 < α₁ := R.hα₁_pos k t
    have hρ₁_pos : 0 < ρ₁ := R.hρ₁_pos k t
    have hρ₁_sep : 6 * ρ₁ ≤ α₁ := R.hρ₁_sep k t
    have hρ₁_32 : ρ₁ ≤ 1 / 32 := R.hρ₁_32 k t
    let α3 : Fin 3 → ℝ := fun
      | 0 => 0
      | 1 => α₁
      | 2 => -α₁
    have hα3_gb : ∀ q : Fin 3, |α3 q| ≤ gropeShiftBound 2 := fun q => by
      fin_cases q
      · simp only [α3, abs_zero]; dsimp [gropeShiftBound]; positivity
      · exact R.hα₁_gb2 k t true
      · exact R.hα₁_gb2 k t false
    have hα3_16 : ∀ q : Fin 3, |α3 q| ≤ 1 / 16 := fun q =>
      ((hα3_gb q).trans (gropeShiftBound_le_200 2)).trans (by norm_num)
    have hα3_sep : ∀ {q₁ q₂ : Fin 3}, q₁ ≠ q₂ → 5 * ρ₁ ≤ |α3 q₁ - α3 q₂| := by
      intro q₁ q₂ hne
      fin_cases q₁ <;> fin_cases q₂
      · exact absurd rfl hne
      · dsimp only [α3]; rw [zero_sub, abs_neg, abs_of_pos hα₁_pos]; linarith
      · dsimp only [α3]; rw [sub_neg_eq_add, zero_add, abs_of_pos hα₁_pos]; linarith
      · dsimp only [α3]; rw [sub_zero, abs_of_pos hα₁_pos]; linarith
      · exact absurd rfl hne
      · dsimp only [α3]; rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < α₁ + α₁)]; linarith
      · dsimp only [α3]; rw [sub_zero, abs_neg, abs_of_pos hα₁_pos]; linarith
      · dsimp only [α3]; rw [show -α₁ - α₁ = -(α₁ + α₁) by ring, abs_neg, abs_of_pos (by linarith : 0 < α₁ + α₁)]; linarith
      · exact absurd rfl hne
    let G2 := (P2.G7_pos₂ k t).grope
    let b := (P2.G7_pos₂ k t).b
    let b3 (q : Fin 3) : FramedDiskBoundary M OG.obstacleWExt := b.subDisc (hα3_16 q) hρ₁_pos hρ₁_32
    let G3 (q : Fin 3) : SmoothModelGrope4D (b3 q) 2 := (G2.subGrope (hα3_gb q) hρ₁_pos hρ₁_32).1
    have hOpen_body : Disjoint G2.openCapsCarrier G2.bodyCarrier :=
      uniDual_03B_openCaps_disj_body_of_leaf G2 (P2.G7_pos₂ k t).leaf_open_body
    have hBody_pw : Pairwise fun q₁ q₂ : Fin 3 => Disjoint (G3 q₁).bodyCarrier (G3 q₂).bodyCarrier :=
      fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint G2 (hα3_gb q₁) (hα3_gb q₂) hρ₁_pos hρ₁_32 (hα3_sep hne)
    have hCaps_body : ∀ q₁ q₂ : Fin 3, Disjoint (G3 q₁).openCapsCarrier (G3 q₂).bodyCarrier := fun q₁ q₂ =>
      hOpen_body.mono (G2.subGrope (hα3_gb q₁) hρ₁_pos hρ₁_32).2.2.2.1 (G2.subGrope (hα3_gb q₂) hρ₁_pos hρ₁_32).2.1
    have hG3_V : ∀ q : Fin 3, (G3 q).carrier \ Set.range (b3 q).map ⊆ V_pos k t \ (∅ : Set M) := by
      intro q y ⟨hyG, hynb⟩
      refine ⟨⟨hV₀_subG k t ⟨?_, fun hyb => hynb ?_⟩, ?_⟩, fun h => h.elim⟩
      · rcases hyG with hb | hc
        · exact Or.inl ((G2.subGrope (hα3_gb q) hρ₁_pos hρ₁_32).2.1 hb)
        · exact Or.inr ((G2.subGrope (hα3_gb q) hρ₁_pos hρ₁_32).2.2.1 hc)
      · rcases hyG with hb | hc
        · exact (G2.subGrope (hα3_gb q) hρ₁_pos hρ₁_32).2.2.2.2 ▸ ⟨hb, hyb⟩
        · rcases uniDual_03B_capsCarrier_sub_openCaps_union_body (G3 q) hc with ho | hb
          · exact (Set.disjoint_left.mp hOpen_body ((G2.subGrope (hα3_gb q) hρ₁_pos hρ₁_32).2.2.2.1 ho)
              (SmoothModelGrope4D.bdry_subset_bodyCarrier G2 hyb)).elim
          · exact (G2.subGrope (hα3_gb q) hρ₁_pos hρ₁_32).2.2.2.2 ▸ ⟨hb, hyb⟩
      · fin_cases q
        · exact R.hG0_sub_Udual k t (hα3_gb 0) hyG
        · exact R.hGpar_sub_Udual k t true hyG
        · exact R.hGpar_sub_Udual k t false hyG
    obtain ⟨Δ3, r_col3, hr_lt3, hΔ3_col, hΔ3_open, hΔ3_rng, hΔ3_pw, hΔ3_sign, hΔ3_fin, hΔ3_nt, hΔ3_bal⟩ :=
      p1bStep3_height2_family_balanced_contract P.orient G3 hBody_pw hCaps_body
        (V_pos k t) (hV_o k t) (hV_obs k t) ∅ isClosed_empty hG3_V
    have hΔ0_open_bdy : Disjoint ((Δ3 0).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range b.map) :=
      (hV_bdy k t).mono_left fun _ hy => (hΔ3_open 0 hy).1
    obtain ⟨b_G, F_cap, hF_core, hF_open, hF_sign, hF_col, _⟩ :=
      p1bStep3_uniDual_restore_subDisc0_collar G2 hρ₁_pos hρ₁_32 (hα3_gb 0) (hα3_16 0) (Δ3 0)
        (hr_lt3 0) (hΔ3_col 0) hΔ0_open_bdy
    have hF_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D F_cap.disc u = discCoreMap4D F_cap.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
      intro u hu v hv hne hEq
      have hcoreEq : (Δ3 0).disc.core ⟨u, hu⟩ = (Δ3 0).disc.core ⟨v, hv⟩ := by
        rw [← hF_core ⟨u, hu⟩, ← hF_core ⟨v, hv⟩, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hEq]
      have hlt_of : ∀ a b : ClosedD2, a ≠ b → (Δ3 0).disc.core a = (Δ3 0).disc.core b → ‖(a : Euc2)‖ < 1 := by
        intro a b hab hAB
        by_contra hge; push Not at hge
        have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) hge
        have ha_mem : (Δ3 0).disc.core a ∈ Set.range (b3 0).map :=
          ⟨⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩,
            ((Δ3 0).disc.agrees_boundary ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩).symm⟩
        by_cases hb1 : ‖(b : Euc2)‖ < 1
        · exact Set.disjoint_left.mp (Δ3 0).open_disj_bdy
            ⟨(b, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hb1, hAB.symm⟩ ha_mem
        · have hb1' : ‖(b : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp b.2) (not_lt.mp hb1)
          have hmapEq : (b3 0).map ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩ =
              (b3 0).map ⟨(b, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hb1'⟩ := by
            rw [← (Δ3 0).disc.agrees_boundary, ← (Δ3 0).disc.agrees_boundary]; exact hAB
          have hpair := (b3 0).isEmbedding.injective hmapEq
          exact hab (congrArg (fun q : attachingRegion => q.1.1) hpair)
      exact ⟨hlt_of ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h)) hcoreEq,
        hlt_of ⟨v, hv⟩ ⟨u, hu⟩ (fun h => hne (congrArg Subtype.val h).symm) hcoreEq.symm⟩
    have hF_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D F_cap.disc u = discCoreMap4D F_cap.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D F_cap.disc) (discCoreMap4D F_cap.disc) u v := by
      intro u hu v hv hne hEq
      obtain ⟨hu1, hv1⟩ := hF_dp_open u hu v hv hne hEq
      have hcoreEq : (Δ3 0).disc.core ⟨u, hu⟩ = (Δ3 0).disc.core ⟨v, hv⟩ := by
        rw [← hF_core ⟨u, hu⟩, ← hF_core ⟨v, hv⟩, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hEq]
      have hsign0 := hΔ3_sign 0 ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h)) hcoreEq
      have htr0 := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hcoreEq)).mp hsign0
      intro hhit
      have hfd1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D F_cap.disc u) ∘ discCoreMap4D F_cap.disc) u =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D (Δ3 0).disc u) ∘ discCoreMap4D (Δ3 0).disc) u := by
        have hpt : discCoreMap4D F_cap.disc u = discCoreMap4D (Δ3 0).disc u := by
          rw [discCoreMap4D_eq_core F_cap.disc ⟨u, hu⟩, discCoreMap4D_eq_core (Δ3 0).disc ⟨u, hu⟩, hF_core]
        rw [hpt]; exact ((hF_open u (mem_ball_zero_iff.mpr hu1)).fun_comp _).fderiv_eq
      have hfd2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D F_cap.disc u) ∘ discCoreMap4D F_cap.disc) v =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D (Δ3 0).disc u) ∘ discCoreMap4D (Δ3 0).disc) v := by
        have hpt : discCoreMap4D F_cap.disc u = discCoreMap4D (Δ3 0).disc u := by
          rw [discCoreMap4D_eq_core F_cap.disc ⟨u, hu⟩, discCoreMap4D_eq_core (Δ3 0).disc ⟨u, hu⟩, hF_core]
        rw [hpt]; exact ((hF_open v (mem_ball_zero_iff.mpr hv1)).fun_comp _).fderiv_eq
      dsimp only
      rw [hfd1, hfd2]
      exact htr0 (by rw [discCoreMap4D_eq_core (Δ3 0).disc ⟨u, hu⟩, discCoreMap4D_eq_core (Δ3 0).disc ⟨v, hv⟩]; exact hcoreEq)
    have hF_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D F_cap.disc u = discCoreMap4D F_cap.disc v →
        discCoreMap4D F_cap.disc u = discCoreMap4D F_cap.disc w → u = v ∨ u = w ∨ v = w := by
      intro u hu v hv w hw h1 h2
      by_contra hnot; push Not at hnot
      have hc1 : (Δ3 0).disc.core ⟨u, hu⟩ = (Δ3 0).disc.core ⟨v, hv⟩ := by
        rw [← hF_core, ← hF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, h1]
      have hc2 : (Δ3 0).disc.core ⟨u, hu⟩ = (Δ3 0).disc.core ⟨w, hw⟩ := by
        rw [← hF_core, ← hF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, h2]
      exact hΔ3_nt 0 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
        (fun h => hnot.1 (congrArg Subtype.val h))
        (fun h => hnot.2.1 (congrArg Subtype.val h))
        (fun h => hnot.2.2 (congrArg Subtype.val h)) hc1 hc2
    let F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1) :=
      { b := b_G
        disc := F_cap
        dp_open := hF_dp_open
        transverse := hF_transv
        no_triple := hF_nt
        balanced := by rw [hF_sign P.orient, hΔ3_bal 0]
        collar := (P2.G7_pos₂ k t).collar.trans hF_col.symm
        D_diffeo := (P2.T6₂ k).D_diffeo t.1
        D_germ := (P2.T6₂ k).D_germ t.1
        model_open := (P2.T6₂ k).model_open t.1
        model_disk := (P2.T6₂ k).model_disk t.1 }
    let Δ_p : ∀ s : Bool, SmoothCap4D ((P2.G7_pos₂ k t).b.subDisc (R.hα₁_16 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t)) :=
      fun s => match s with | true => Δ3 1 | false => Δ3 2
    let r_p : Bool → ℝ := fun s => match s with | true => r_col3 1 | false => r_col3 2
    refine ⟨F, Δ_p, r_p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hΔ3_fin 0 using 1; ext ⟨u, v⟩; simp [F, hF_core]
    · intro u hu
      rw [show F.disc.disc.core u = (Δ3 0).disc.core u from hF_core u]
      exact (hΔ3_open 0 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).1
    · refine ⟨max (3 / 4) (r_col3 0), max_lt (by norm_num) (hr_lt3 0), fun u hu => ?_⟩
      rw [show F.disc.disc.core u = (Δ3 0).disc.core u from hF_core u]
      change (Δ3 0).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hΔ3_col 0 (u, ⟨0, mem_closedBall_self zero_le_one⟩) (le_trans (le_max_right _ _) hu)]
      have hsub := uniDual_03B_subStage0_baseMap_eq G2.stage hρ₁_pos hρ₁_32
        ((hα3_gb 0).trans (gropeShiftBound_le_200 2)) (u := u.1) (v := 0) (le_trans (le_max_left _ _) hu)
      change (G2.stage.subStage ((hα3_gb 0).trans (gropeShiftBound_le_200 2)) hρ₁_pos hρ₁_32).baseMap
          (euc2ProdToEuc4 (u.1, 0)) = G2.stage.baseMap (euc2ProdToEuc4 (u.1, 0))
      simpa using hsub
    · intro u
      rw [show F.disc.disc.core u = (Δ3 0).disc.core u from hF_core u]
      rcases hΔ3_rng 0 ((Δ3 0).disc.range_core_subset (mem_range_self u)) with hV | hb
      · exact Or.inr hV.1
      · exact Or.inl (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier G2
          (Set.range_comp_subset_range (subDiscAttachingCoord (hα3_16 0) hρ₁_pos hρ₁_32) b.map hb)))
    · intro s; cases s <;> [exact hr_lt3 2; exact hr_lt3 1]
    · intro s p hge; cases s <;> [exact hΔ3_col 2 p hge; exact hΔ3_col 1 p hge]
    · intro s y hy; cases s <;> [exact (hΔ3_open 2 hy).1; exact (hΔ3_open 1 hy).1]
    · intro s y hy
      cases s
      · rcases hΔ3_rng 2 hy with hV | hb
        · exact Or.inl hV.1
        · exact Or.inr hb
      · rcases hΔ3_rng 1 hy with hV | hb
        · exact Or.inl hV.1
        · exact Or.inr hb
    · intro s
      have hF_sub : Set.range F.disc.disc.core ⊆ Set.range (Δ3 0).disc.framing := by
        rintro _ ⟨u, rfl⟩; rw [show F.disc.disc.core u = (Δ3 0).disc.core u from hF_core u]
        exact (Δ3 0).disc.range_core_subset (mem_range_self u)
      cases s
      · exact (hΔ3_pw (show (2 : Fin 3) ≠ 0 by decide)).mono_right hF_sub
      · exact (hΔ3_pw (show (1 : Fin 3) ≠ 0 by decide)).mono_right hF_sub
  let F7_pos (k) (t) := (hPer k t).choose
  let Δ_par (k) (t) := (hPer k t).choose_spec.choose
  let r_col (k) (t) := (hPer k t).choose_spec.choose_spec.choose
  have hSpec := fun k t => (hPer k t).choose_spec.choose_spec.choose_spec
  have hF7_sub : ∀ k t, Set.range (F7_pos k t).disc.disc.core ⊆ (P2.G7_pos₂ k t).grope.carrier ∪ V_pos k t := by
    rintro k t _ ⟨u, rfl⟩; exact (hSpec k t).2.2.2.1 u
  have hΔpar_sub : ∀ k t s, Set.range (Δ_par k t s).disc.framing ⊆ (P2.G7_pos₂ k t).grope.carrier ∪ V_pos k t := by
    intro k t s y hy
    rcases (hSpec k t).2.2.2.2.2.2.2.1 s hy with hV | hb
    · exact Or.inr hV
    · exact Or.inl (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier (P2.G7_pos₂ k t).grope
        (Set.range_comp_subset_range (subDiscAttachingCoord (R.hα₁_16 k t s) (R.hρ₁_pos k t) (R.hρ₁_32 k t))
          (P2.G7_pos₂ k t).b.map hb)))
  have hUnion_disj_other : ∀ {k l : OG.κ}
      {t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}}
      {u : {u : (P2.T6₂ l).tower.Terminal // (P2.dec₂ l).isPlusTerminal u = true}},
      (⟨k, t⟩ : Σ m, {x : (P2.T6₂ m).tower.Terminal // (P2.dec₂ m).isPlusTerminal x = true}) ≠ ⟨l, u⟩ →
      Disjoint ((P2.G7_pos₂ k t).grope.carrier ∪ V_pos k t) ((P2.G7_pos₂ l u).grope.carrier ∪ V_pos l u) := by
    intro k l t u hne
    refine Disjoint.union_left (Disjoint.union_right ?_ (hV_otherG hne.symm).symm)
      (Disjoint.union_right (hV_otherG hne) (hV_pw hne))
    by_cases hkl : k = l
    · subst hkl
      exact P2.G7_pos_pw_same k (fun h => hne (by subst h; rfl))
    · exact P2.G7_pos_pw_cross k l hkl t u
  exact ⟨{
    R := R
    V_pos := V_pos, V_pos_open := hV_o, V_pos_bdy := hV_bdy
    V_pos_sub_Udual := fun _ _ => inter_subset_right
    V_pos_obs := hV_obs, V_pos_base := hV_base,
    V_pos_neg := hV_neg, V_pos_pw := hV_pw, V_pos_mixed := hV_mixed
    F7_pos := F7_pos
    F7_pos_fin_dp := fun k t => (hSpec k t).1
    F7_pos_open_sub_V := fun k t => (hSpec k t).2.1
    F7_pos_col := fun k t => (hSpec k t).2.2.1
    F7_pos_open_own := fun k t u hu hB => by
      let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
      have hEq : (F7_pos k t).disc.disc.core uC = (F7_pos k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
        ((F7_pos k t).disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact Set.disjoint_left.mp (hV_base k t k) ((hSpec k t).2.1 uC hu) (hEq ▸ hB)
    F7_pos_foreign_base := fun k t l hkl =>
      (Disjoint.union_left (P2.G7_pos_foreign_base k t l hkl) (hV_base k t l)).mono_left (hF7_sub k t)
    F7_pos_obs := fun k t =>
      (Disjoint.union_left (P2.G7_pos₂ k t).obs_clear (hV_obs k t)).mono_left (hF7_sub k t)
    F7_pos_pw_same := fun k t₁ t₂ hne =>
      (hUnion_disj_other (show (⟨k, t₁⟩ : Σ m, {x : (P2.T6₂ m).tower.Terminal // (P2.dec₂ m).isPlusTerminal x = true}) ≠ ⟨k, t₂⟩ from
        fun h => hne (by cases h; rfl))).mono (hF7_sub k t₁) (hF7_sub k t₂)
    F7_pos_pw_cross := fun k l hkl t₁ t₂ =>
      (hUnion_disj_other (show (⟨k, t₁⟩ : Σ m, {x : (P2.T6₂ m).tower.Terminal // (P2.dec₂ m).isPlusTerminal x = true}) ≠ ⟨l, t₂⟩ from
        fun h => hkl (congrArg Sigma.fst h))).mono (hF7_sub k t₁) (hF7_sub l t₂)
    F7_pos_disj_neg := fun k t l s =>
      (Disjoint.union_left (P2.G7_neg_disj_G7_pos l s k t).symm (hV_neg k t l s)).mono_left (hF7_sub k t)
    F7_pos_mixed := fun k t x hx =>
      (hF7_sub k t hx).elim (P2.G7_pos_mixed k t x) (hV_mixed k t x)
    Δ_par := Δ_par, r_col := r_col
    hr_col_lt := fun k t => (hSpec k t).2.2.2.2.1
    Δ_par_col := fun k t => (hSpec k t).2.2.2.2.2.1
    Δ_par_open_sub_V := fun k t => (hSpec k t).2.2.2.2.2.2.1
    Δ_par_rng_sub := fun k t => (hSpec k t).2.2.2.2.2.2.2.1
    Δ_par_disj_F7_pos_all := fun k t s l u => by
      by_cases h : (⟨k, t⟩ : Σ m, {x : (P2.T6₂ m).tower.Terminal // (P2.dec₂ m).isPlusTerminal x = true}) = ⟨l, u⟩
      · cases h; exact (hSpec k t).2.2.2.2.2.2.2.2 s
      · exact (hUnion_disj_other h).mono (hΔpar_sub k t s) (hF7_sub l u)
    Δ_par_disj_neg := fun k t s l u =>
      (Disjoint.union_left (P2.G7_neg_disj_G7_pos l u k t).symm (hV_neg k t l u)).mono_left (hΔpar_sub k t s)
    Δ_par_disj_foreign_base := fun k t s l hkl =>
      (Disjoint.union_left (P2.G7_pos_foreign_base k t l hkl) (hV_base k t l)).mono_left (hΔpar_sub k t s)
    Δ_par_mixed := fun k t s x hx =>
      (hΔpar_sub k t s hx).elim (P2.G7_pos_mixed k t x) (hV_mixed k t x)
  }⟩

end Half2PlusRoomsAndContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_restore_subDisc0_collar
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_half2_posRooms
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_half2_contract_pos_and_par
