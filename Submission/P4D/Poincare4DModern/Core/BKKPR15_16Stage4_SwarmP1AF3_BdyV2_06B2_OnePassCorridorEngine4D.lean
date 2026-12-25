import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2A_CollarIsolationAndHitFin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_06B2: Generic Multi-Stage One-Pass Vertical-Corridor Push-Down Engine
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B2_OnePassCorridorEngine4D`)

Provides the pure geometric engine that clears ANY finite pairwise-disjoint family of
`SmoothModelSurfaceStage4D` stages simultaneously from a `K_bB`-free continuous map `f` on
`parabLens2D` in **ONE** cut-and-cap pass, preserving closed `K_keep`, boundary `Φ_col`, the strict
`(c, L)`-shell, and certifying **literal `03D2D` `c = 0` vertical corridor `hf_vert_corridor`**!

Exports:
1. `bdyV2_compose_disj_maps`: composes a finite family `P : Fin N → C(M, M)` supported in
   pairwise-disjoint `S a` (`P a '' S a ⊆ S a`, `P a = id` outside `S a`).
2. `bdyV2_collar_isolate_B_only`: `B_surf`-only collar sheet isolation (no `T_surf` required).
3. `bdyV2_local_transverse_pullback` & `bdyV2_torus_local_transverse_pullback`: smooth local
   transverse pullback coordinates `(a, b)` for base charts and `r2bTorusLocalMap` torus charts.
4. `bdyV2_transverse_pullback_model_homotopy` & `bdyV2_model_homotopy_to_corridor_cap_sq`:
   decouples hit-square radii `r_sq` from radial push-out thickness `ε_b / ε_t` cleanly!
5. `bdyV2_stage_family_onePass_corridor_pushdown`: master one-pass simultaneous vertical-corridor
   push-down over any finite pairwise-disjoint family of `SmoothModelSurfaceStage4D` stages!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

private lemma bdyV2_rotAngle2D_cont :
    Continuous (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) := by
  have hEq : (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) =
      fun p => WithLp.toLp 2
        ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
          Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1] := funext fun _ => rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
    fin_cases i
    · exact ((Real.continuous_cos.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
    · exact ((Real.continuous_sin.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))

/-! ## Section 1: Disjoint-Support Composition, `B_surf`-Only Collar Isolation & Local Pullbacks -/

section OnePassPrimitives

variable {M : Type} [MetricSpace M]

/-- Compose finitely many continuous self-maps supported in pairwise-disjoint invariant sets `S a`. -/
lemma bdyV2_compose_disj_maps
    {N : ℕ} (P : Fin N → C(M, M)) (S : Fin N → Set M)
    (hOut : ∀ a : Fin N, ∀ x : M, x ∉ S a → P a x = x)
    (hIn : ∀ a : Fin N, ∀ x : M, x ∈ S a → P a x ∈ S a)
    (hPw : Pairwise fun a b : Fin N => Disjoint (S a) (S b)) :
    ∃ P_all : C(M, M),
      (∀ x : M, (∀ a : Fin N, x ∉ S a) → P_all x = x) ∧
      (∀ a : Fin N, ∀ x : M, x ∈ S a → P_all x = P a x) := by
  have hStep : ∀ k : ℕ, k ≤ N → ∃ Q : C(M, M),
      (∀ x : M, (∀ a : Fin N, a.1 < k → x ∉ S a) → Q x = x) ∧
      (∀ a : Fin N, a.1 < k → ∀ x : M, x ∈ S a → Q x = P a x) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨ContinuousMap.id M, fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨Q, hQ_out, hQ_in⟩ := ih (Nat.le_of_succ_le hk)
      let a₀ : Fin N := ⟨k, hk⟩
      refine ⟨(P a₀).comp Q, fun x hx => ?_, fun a ha x hx => ?_⟩
      · change P a₀ (Q x) = x
        rw [hQ_out x fun b hb => hx b (Nat.lt_succ_of_lt hb), hOut a₀ x (hx a₀ (Nat.lt_succ_self k))]
      · change P a₀ (Q x) = P a x
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · rw [hQ_in a hlt x hx]
          have hne : a ≠ a₀ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          exact hOut a₀ (P a x) fun hm => Set.disjoint_left.mp (hPw hne) (hIn a x hx) hm
        · have : a = a₀ := Fin.ext heq; subst this
          have hout : ∀ b : Fin N, b.1 < k → x ∉ S b := fun b hb hm =>
            Set.disjoint_left.mp (hPw (show b ≠ a₀ from fun h => by subst h; exact Nat.lt_irrefl _ hb)) hm hx
          rw [hQ_out x hout]
  obtain ⟨Q, h1, h2⟩ := hStep N le_rfl
  exact ⟨Q, fun x hx => h1 x fun a _ => hx a, fun a => h2 a a.2⟩

/-- Pairwise positive separation distance between finitely many compact pairwise-disjoint sets. -/
lemma bdyV2_finite_compact_pairwise_sep
    {N : ℕ} {C : Fin N → Set M}
    (hC_cpt : ∀ a, IsCompact (C a))
    (hC_pw : Pairwise fun a b : Fin N => Disjoint (C a) (C b)) :
    ∃ d : ℝ, 0 < d ∧ Pairwise fun a b : Fin N =>
      Disjoint (Metric.thickening d (C a)) (Metric.thickening d (C b)) := by
  have heach : ∀ p : Fin N × Fin N, ∃ δ : ℝ, 0 < δ ∧
      (p.1 ≠ p.2 → ∀ x ∈ C p.1, ∀ y ∈ C p.2, δ ≤ dist x y) := fun ⟨a, b⟩ => by
    by_cases hab : a = b
    · exact ⟨1, zero_lt_one, fun h => (h hab).elim⟩
    · obtain ⟨δ, hδ0, hδ⟩ := bdyV2_exists_pos_dist_compact_closed (hC_cpt a) (hC_cpt b).isClosed (hC_pw hab)
      exact ⟨δ, hδ0, fun _ => hδ⟩
  choose δ hδ0 hδ using heach
  let S_d : Finset ℝ := insert 1 (Finset.univ.image δ)
  let d_min : ℝ := S_d.min' (Finset.insert_nonempty _ _)
  have hd0 : 0 < d_min := by
    dsimp only [d_min]; rw [Finset.lt_min'_iff]; rintro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩; exact hδ0 p
  refine ⟨d_min / 3, by positivity, fun a b hab => Set.disjoint_left.mpr fun z hza hzb => ?_⟩
  rcases Metric.mem_thickening_iff.mp hza with ⟨x, hx, hzx⟩
  rcases Metric.mem_thickening_iff.mp hzb with ⟨y, hy, hzy⟩
  have hle : d_min ≤ δ (a, b) :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ (a, b))))
  have hxy : δ (a, b) ≤ dist x y := hδ (a, b) hab x hx y hy
  have htri : dist x y ≤ dist z x + dist z y := by
    have := dist_triangle x z y; rwa [dist_comm x z] at this
  linarith

variable [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **`B_surf`-Only Collar Sheet Isolation (`bdyV2_collar_isolate_B_only`)**:
Shrinks `ρ_c` to `ρ₁ ∈ (0, min ρ_c (8 * δ_strip)]` so `Φ_col '' thickening ρ₁ parabLensBdry4D`
intersects `B_surf k '' ClosedD2` ONLY on `parabSheetF` (`k = k_self`)! -/
theorem bdyV2_collar_isolate_B_only
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    {φ_F : Euc 2 ≃ₜ Euc 2}
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cont : ∀ k, Continuous (B_surf k))
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) :
    ∃ ρ₁ : ℝ,
      0 < ρ₁ ∧ ρ₁ ≤ ρ_c ∧ ρ₁ ≤ 8 * δ_strip ∧
      ∀ z ∈ Metric.thickening ρ₁ parabLensBdry4D, ∀ k : Fin N_B,
        ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = B_surf k v →
          k = k_self ∧ ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
            z = parabSheetF (WithLp.toLp 2 ![s, t]) ∧ v = φ_F (WithLp.toLp 2 ![s, t]) := by
  classical
  let V_F : Set (Euc 2) := φ_F '' {q : Euc 2 | |q 0| < 1 + δ_strip ∧ |q 1| < δ_strip}
  have hVF_open : IsOpen V_F :=
    φ_F.isOpenMap _ ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
  let Z_B : Fin N_B → Set M := fun k =>
    if k = k_self then B_surf k '' (Metric.closedBall (0 : Euc 2) 1 \ V_F)
    else B_surf k '' Metric.closedBall (0 : Euc 2) 1
  have hZB_cl : ∀ k, IsClosed (Z_B k) := fun k => by
    dsimp only [Z_B]; split_ifs
    · exact ((isCompact_closedBall (0 : Euc 2) 1).diff hVF_open).image (hB_cont k) |>.isClosed
    · exact ((isCompact_closedBall (0 : Euc 2) 1).image (hB_cont k)).isClosed
  let Z_bad : Set M := ⋃ k : Fin N_B, Z_B k
  have hZbad_cl : IsClosed Z_bad := isClosed_iUnion_of_finite hZB_cl
  let U_good : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' Z_badᶜ
  have hUgood_open : IsOpen U_good :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hZbad_cl.isOpen_compl
  have hbdry_sub : parabLensBdry4D ⊆ U_good := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hρc0 _ hz, ?_⟩
    change Φ_col z ∉ Z_bad
    intro hB; rcases Set.mem_iUnion.mp hB with ⟨k, hk⟩
    have hcases : (∃ s : ℝ, |s| ≤ 1 ∧ z = parabSheetF (WithLp.toLp 2 ![s, 0])) ∨
        (∃ s : ℝ, |s| < 1 ∧ z = parabSheetG (WithLp.toLp 2 ![0, s])) := by
      rcases hz with ⟨hz0, hz3, hzs, hzy | hzy⟩
      · exact Or.inl ⟨z 1, hzs, by ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hzy]⟩
      · by_cases hlt : |z 1| < 1
        · exact Or.inr ⟨z 1, hlt, by ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, hzy]⟩
        · have heq1 : |z 1| = 1 := le_antisymm hzs (not_lt.mp hlt)
          have hsq : z 1 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          exact Or.inl ⟨z 1, hzs, by ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3]; linarith⟩
    rcases hcases with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · dsimp only [Z_B] at hk
      by_cases hks : k = k_self
      · rw [ite_eq_left hks] at hk
        rcases hk with ⟨v, ⟨hv_cb, hv_nV⟩, hEq⟩
        have hcl := hF_strip_clean k v hv_cb s 0 (by linarith) (by simp [hδ0.le]) hEq
        exact hv_nV ⟨WithLp.toLp 2 ![s, 0], ⟨by change |s| < 1 + δ_strip; linarith,
          by change |(0 : ℝ)| < δ_strip; simpa using hδ0⟩, hcl.2.symm⟩
      · rw [ite_eq_right hks] at hk
        rcases hk with ⟨v, hv_cb, hEq⟩
        exact hks (hF_strip_clean k v hv_cb s 0 (by linarith) (by simp [hδ0.le]) hEq).1
    · dsimp only [Z_B] at hk
      by_cases hks : k = k_self
      · rw [ite_eq_left hks] at hk; rcases hk with ⟨v, ⟨hv_cb, _⟩, hEq⟩
        exact hG_arc_off_B k v hv_cb s hs hEq
      · rw [ite_eq_right hks] at hk; rcases hk with ⟨v, hv_cb, hEq⟩
        exact hG_arc_off_B k v hv_cb s hs hEq
  obtain ⟨r₀, hr₀0, hr₀_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hUgood_open hbdry_sub
  let ρ₁ : ℝ := min r₀ (min ρ_c (8 * δ_strip))
  have hρ₁0 : 0 < ρ₁ := lt_min hr₀0 (lt_min hρc0 (by positivity))
  have hρ₁_rc : ρ₁ ≤ ρ_c := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ρ₁, hρ₁0, hρ₁_rc, (min_le_right _ _).trans (min_le_right _ _), fun z hz k v hv hEq => ?_⟩
  have hnotB : Φ_col z ∉ Z_bad := (hr₀_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2
  have hks : k = k_self := by
    by_contra hne
    exact hnotB (Set.mem_iUnion.mpr ⟨k, by dsimp only [Z_B]; rw [ite_eq_right hne]; exact ⟨v, hv, hEq.symm⟩⟩)
  subst k
  have hv_VF : v ∈ V_F := by
    by_contra hnotV
    exact hnotB (Set.mem_iUnion.mpr ⟨k_self, by dsimp only [Z_B]; rw [ite_eq_left rfl]; exact ⟨v, ⟨hv, hnotV⟩, hEq.symm⟩⟩)
  rcases hv_VF with ⟨q, ⟨hq0, hq1⟩, rfl⟩
  have hq_th := v6_parabSheetF_mem_thickening hρc1 hδ0 hδ_lt hq0.le hq1.le
  have hsh := hΦ_sheetF (q 0) (q 1) hq0.le hq1.le
  have hqeq : WithLp.toLp 2 ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
  rw [hqeq] at hsh
  have hz_eq : z = parabSheetF (WithLp.toLp 2 ![q 0, q 1]) := by
    rw [hqeq]
    exact hΦ_inj (Metric.thickening_mono hρ₁_rc _ hz) (hqeq ▸ hq_th) (hEq.trans hsh.symm)
  exact ⟨rfl, q 0, q 1, hq0, hq1, hz_eq, by rw [hqeq]⟩

private lemma bdyV2_transverse_normal_block_bij
    (L_Ψ : Euc4 ≃L[ℝ] Euc4) (Df : Euc 2 →L[ℝ] Euc4)
    (hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
      LinearMap.range Df.toLinearMap = ⊤) :
    Function.Bijective (euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)) := by
  let L_b : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)
  suffices hinj : Function.Injective L_b.toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let A : Submodule ℝ Euc4 := LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
    (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap
  let B : Submodule ℝ Euc4 := LinearMap.range Df.toLinearMap
  have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
  have hA_le : Module.finrank ℝ A ≤ 2 := (LinearMap.finrank_range_le _).trans_eq hfin2
  have hB_le : Module.finrank ℝ B ≤ 2 := (LinearMap.finrank_range_le _).trans_eq hfin2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hspan, finrank_top, hfin4] at hsum
  have hinf0 : Module.finrank ℝ (A ⊓ B : Submodule ℝ Euc4) = 0 := by omega
  have hB2 : Module.finrank ℝ B = 2 := by omega
  have hDf_inj : Function.Injective Df.toLinearMap := by
    have hker := LinearMap.finrank_range_add_finrank_ker Df.toLinearMap
    rw [hfin2] at hker
    have hk0 : Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 0 := by
      change Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 2 at hker; omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
  have hAB_bot : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hinf0
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have hLb0 : euc4SndCLM (L_Ψ.symm (Df w)) = 0 := hw
  let u : Euc 2 := euc4FstCLM (L_Ψ.symm (Df w))
  have hrecon : L_Ψ.symm (Df w) = euc2ProdToEuc4 (u, 0) := by
    have h1 := euc2ProdToEuc4_euc4ToEuc2Prod (L_Ψ.symm (Df w))
    rw [← h1]; congr 1; exact Prod.ext rfl hLb0
  have hDf_eq : Df w = L_Ψ (euc2ProdToEuc4 (u, 0)) := by rw [← hrecon, L_Ψ.apply_symm_apply]
  have hmem_bot : Df w ∈ (⊥ : Submodule ℝ Euc4) :=
    hAB_bot ▸ (⟨⟨u, hDf_eq.symm⟩, ⟨w, rfl⟩⟩ : Df w ∈ A ⊓ B)
  have hDf0 : Df w = 0 := hmem_bot
  exact hDf_inj (by change Df w = Df 0; rw [hDf0, map_zero])

/-- **Smooth Local Transverse Pullback (`bdyV2_local_transverse_pullback`)**:
Extracts local `C^∞` pullback coordinates `(a, b)` on `ball 0 r_dom` for a transverse intersection
`f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0))`, ready for `bdyV2_transverse_pullback_hit_homotopy`! -/
theorem bdyV2_local_transverse_pullback
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) {x₀ : Euc 2}
    (hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (x₀, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (x₀, 0))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x₀ p₀)
    {δ_x r_norm : ℝ} (hδx0 : 0 < δ_x) (hrnorm0 : 0 < r_norm) :
    ∃ (r_dom : ℝ) (a b : Euc 2 → Euc 2),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = x₀ ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ ≤ r_norm ∧
        f (p₀ + h) = Ψ (euc2ProdToEuc4 (a h, b h)) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hfΨ_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hff_cd : ContDiffAt ℝ ∞ (e ∘ f) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hhit.symm ▸ hΨz₀_src))).comp p₀
      (hf_cd.contMDiffAt (hUf_open.mem_nhds hp₀_mem)))
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap hΨ_bij).toContinuousLinearEquiv
  have hLΨ_st : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L_Ψ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hfΨ_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfΨ_cd.toOpenPartialHomeomorph (e ∘ Ψ) hLΨ_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hLΨ_st.hasFDerivAt (by simp)
  let τ : Euc 2 → Euc4 := fun h => ph.symm (e (f (p₀ + h)))
  let a : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).1
  let b : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).2
  have hτ0 : τ 0 = z₀ := by dsimp only [τ]; rw [add_zero, hhit]; exact ph.left_inv hz₀_ph
  have ha0 : a 0 = x₀ := by dsimp only [a]; rw [hτ0]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [hτ0]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f p₀)) := by
    rw [hhit]; exact hfΨ_cd.to_localInverse hLΨ_st.hasFDerivAt (by simp)
  have hshift_cd : ContDiffAt ℝ ∞ (fun h : Euc 2 => (e ∘ f) (p₀ + h)) 0 :=
    ContDiffAt.comp (g := e ∘ f) (f := fun h => p₀ + h) (0 : Euc 2) (by simpa using hff_cd)
      (contDiff_const.add contDiff_id).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 :=
    ContDiffAt.comp (g := ph.symm) (f := fun h => e (f (p₀ + h))) (0 : Euc 2)
      (by simpa [add_zero] using hph_symm_cd) hshift_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have ha_cd : ContDiffAt ℝ ∞ a 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have hinv_fd : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) (e (f p₀)) := by
    have hdiff_inv : DifferentiableAt ℝ ph.symm (e (Ψ z₀)) :=
      (hhit.symm ▸ hph_symm_cd).differentiableAt (by simp)
    have hev : (ph.symm ∘ e ∘ Ψ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz; exact ph.left_inv hz
    have hcomp_id : (fderiv ℝ ph.symm (e (Ψ z₀))).comp (L_Ψ : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (hdiff_inv.hasFDerivAt.comp z₀ hLΨ_st.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc; exact hc.symm
    have hfd_eq : fderiv ℝ ph.symm (e (Ψ z₀)) = (L_Ψ.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (L_Ψ.symm v)) hcomp_id
        simpa [ContinuousLinearMap.comp_apply] using h1
    rw [hhit, ← hfd_eq]; exact hdiff_inv.hasFDerivAt
  have hτ_fd : fderiv ℝ τ 0 = (L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀) := by
    have hadd_fd : HasFDerivAt (fun h : Euc 2 => p₀ + h) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (hasFDerivAt_const p₀ (0 : Euc 2)).add (hasFDerivAt_id (0 : Euc 2)) |>.congr_fderiv (zero_add _)
    have hef_fd : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) p₀) (p₀ + 0) := by
      rw [add_zero]; exact (hff_cd.differentiableAt (by simp)).hasFDerivAt
    have hinv_fd' : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) ((e ∘ f) (p₀ + 0)) := by
      simpa [add_zero] using hinv_fd
    exact (hinv_fd'.comp (0 : Euc 2) (hef_fd.comp (0 : Euc 2) hadd_fd)).fderiv.trans
      (by simp [ContinuousLinearMap.comp_id])
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀)) := by
      have hc := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hτ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rwa [hτ_fd] at hc
    rw [hb_fd]
    have hcore_fd : fderiv ℝ (e ∘ fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) x₀ =
        (L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (0 : Euc 2) x₀))
      exact (hLΨ_st.hasFDerivAt.comp x₀ h1).fderiv
    exact bdyV2_transverse_normal_block_bij L_Ψ (fderiv ℝ (e ∘ f) p₀) (by rw [← hcore_fd]; exact htr hhit.symm)
  have hnb : ∀ᶠ h in 𝓝 (0 : Euc 2),
      f (p₀ + h) ∈ e.source ∧ e (f (p₀ + h)) ∈ ph.target ∧
      τ h ∈ U_Ψ ∧ Ψ (τ h) ∈ e.source ∧
      a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ ≤ r_norm ∧
      ContinuousAt a h ∧ ContinuousAt b h := by
    have h1 : (fun h => f (p₀ + h)) ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
      (ContinuousAt.comp (g := f) (f := fun h : Euc 2 => p₀ + h)
        (by simpa [add_zero] using hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds hp₀_mem))
        (continuous_const.add continuous_id).continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by simpa [add_zero, hhit] using hΨz₀_src))
    have h2 : (fun h => e (f (p₀ + h))) ⁻¹' ph.target ∈ 𝓝 (0 : Euc 2) :=
      hshift_cd.continuousAt.preimage_mem_nhds
        (ph.open_target.mem_nhds (by change e (f (p₀ + 0)) ∈ ph.target; rw [add_zero, hhit]; exact ph.map_source hz₀_ph))
    have h3 : τ ⁻¹' U_Ψ ∈ 𝓝 (0 : Euc 2) :=
      hτ_cd.continuousAt.preimage_mem_nhds (hUΨ_open.mem_nhds (hτ0.symm ▸ hz₀_mem))
    have h4 : (Ψ ∘ τ) ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
      ((hΨ_cd.continuousOn.continuousAt (hUΨ_open.mem_nhds (hτ0.symm ▸ hz₀_mem))).comp hτ_cd.continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by change Ψ (τ 0) ∈ e.source; rw [hτ0]; exact hΨz₀_src))
    have h5 : a ⁻¹' Metric.ball x₀ δ_x ∈ 𝓝 (0 : Euc 2) :=
      ha_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (ha0.symm ▸ Metric.mem_ball_self hδx0))
    have h6 : b ⁻¹' Metric.ball (0 : Euc 2) r_norm ∈ 𝓝 (0 : Euc 2) :=
      hb_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hb0.symm ▸ Metric.mem_ball_self hrnorm0))
    have h7 : (fun h => p₀ + h) ⁻¹' U_f ∈ 𝓝 (0 : Euc 2) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (hUf_open.mem_nhds (by simpa using hp₀_mem))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with h c1 c2 c3 c4 c5 c6 c7
    have hτc : ContinuousAt τ h :=
      ContinuousAt.comp (g := ph.symm) (f := fun k => e (f (p₀ + k)))
        (ph.symm.continuousOn.continuousAt (ph.open_target.mem_nhds c2))
        (ContinuousAt.comp (g := e) (f := fun k => f (p₀ + k))
          (e.continuousOn.continuousAt (e.open_source.mem_nhds c1))
          ((hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds c7)).comp
            (continuous_const.add continuous_id).continuousAt))
    exact ⟨c1, c2, c3, c4, c5, (mem_ball_zero_iff.mp c6).le,
      euc4FstCLM.continuous.continuousAt.comp hτc, euc4SndCLM.continuous.continuousAt.comp hτc⟩
  obtain ⟨r_dom, hrdom0, hrdom⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨r_dom, a, b, hrdom0,
    fun h hh => (hrdom hh).2.2.2.2.2.2.1.continuousWithinAt, ha0,
    fun h hh => (hrdom hh).2.2.2.2.2.2.2.continuousWithinAt, hb0, hb_cd, hb_bij, fun h hh => ?_⟩
  have hi := hrdom hh
  refine ⟨hi.2.2.2.2.1, hi.2.2.2.2.2.1, ?_⟩
  have heq_e : e (Ψ (τ h)) = e (f (p₀ + h)) := ph.right_inv hi.2.1
  have hΨ_eq : Ψ (τ h) = f (p₀ + h) := e.injOn hi.2.2.2.1 hi.1 heq_e
  rw [← hΨ_eq]; congr 1; exact (euc2ProdToEuc4_euc4ToEuc2Prod (τ h)).symm

/-- Torus-chart specialization of `bdyV2_local_transverse_pullback` around `(θ₀, φ₀)`. -/
lemma bdyV2_torus_local_transverse_pullback
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {θ₀ φ₀ : BoundaryS1} (h0_UG : torusThickMap θ₀.1 φ₀.1 0 ∈ UG)
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = G (torusThickMap θ₀.1 φ₀.1 0))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (u, 0)))) f 0 p₀)
    {δ_x r_norm : ℝ} (hδx0 : 0 < δ_x) (hrnorm0 : 0 < r_norm) :
    ∃ (r_dom : ℝ) (a b : Euc 2 → Euc 2),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = 0 ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        a h ∈ Metric.ball (0 : Euc 2) δ_x ∧ ‖b h‖ ≤ r_norm ∧
        f (p₀ + h) = G (torusThickMap (s32cRotS1 ((a h) 0) θ₀).1 (s32cRotS1 ((a h) 1) φ₀).1 (b h)) := by
  let U_loc : Set Euc4 := (r2bTorusLocalMap θ₀ φ₀) ⁻¹' UG
  have hUloc_open : IsOpen U_loc := hUG_open.preimage (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous
  have h0_loc : euc2ProdToEuc4 (0, 0) ∈ U_loc := by
    change r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)) ∈ UG
    rwa [r2bTorusLocalMap_zero_left]
  have hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ₀ φ₀) U_loc :=
    hG_cd.comp (contDiff_r2bTorusLocalMap θ₀ φ₀).contMDiff.contMDiffOn fun _ hz => hz
  have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 ((G ∘ r2bTorusLocalMap θ₀ φ₀) (euc2ProdToEuc4 (0, 0))) ∘
      (G ∘ r2bTorusLocalMap θ₀ φ₀)) (euc2ProdToEuc4 (0, 0))) := by
    rw [hz0_eq]
    set e := chartAt Euc4 (G (r2bTorusLocalMap θ₀ φ₀ 0))
    have h0' : r2bTorusLocalMap θ₀ φ₀ 0 ∈ UG := by rwa [← hz0_eq]
    have heG_diff : DifferentiableAt ℝ (e ∘ G) (r2bTorusLocalMap θ₀ φ₀ 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G (r2bTorusLocalMap θ₀ φ₀ 0)))).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hG_cd.contMDiffAt (hUG_open.mem_nhds h0')))).differentiableAt (by simp)
    have hloc_diff : DifferentiableAt ℝ (r2bTorusLocalMap θ₀ φ₀) 0 :=
      (contDiff_r2bTorusLocalMap θ₀ φ₀).differentiable (by simp) 0
    have hcomp : fderiv ℝ (e ∘ (G ∘ r2bTorusLocalMap θ₀ φ₀)) 0 =
        (fderiv ℝ (e ∘ G) (r2bTorusLocalMap θ₀ φ₀ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0) :=
      (heG_diff.hasFDerivAt.comp 0 hloc_diff.hasFDerivAt).fderiv
    change Function.Bijective (fderiv ℝ (e ∘ G ∘ r2bTorusLocalMap θ₀ φ₀) 0)
    rw [hcomp]
    exact (hG_bij _ h0').comp (r2bTorusLocalMap_bij_fderiv_zero θ₀ φ₀)
  obtain ⟨r_dom, a, b, hr0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
    bdyV2_local_transverse_pullback hUloc_open h0_loc hcd hbij hUf_open hp₀_mem hf_cd
      (by change f p₀ = G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0))); rwa [r2bTorusLocalMap_zero_left])
      htr hδx0 hrnorm0
  refine ⟨r_dom, a, b, hr0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, fun h hh => ?_⟩
  obtain ⟨ha_in, hb_le, hfeq⟩ := hpull h hh
  refine ⟨ha_in, hb_le, hfeq.trans ?_⟩
  change G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a h, b h))) = _
  unfold r2bTorusLocalMap s32cRotS1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Decoupled Model Hit Homotopy (`bdyV2_transverse_pullback_model_homotopy`)**:
Applies `bdyV2_transverse_pullback_hit_homotopy` to the identity map on `Euc 2 × BoundaryS1`, so
`r_tay` and the model homotopy `PH_mod` depend ONLY on `(a, b, r_dom, δ_x)` (zero dependence on `ε`)! -/
lemma bdyV2_transverse_pullback_model_homotopy
    {x_hit : Euc 2} {δ_x : ℝ} (hδx0 : 0 < δ_x)
    {a b : Euc 2 → Euc 2} {r_dom : ℝ} (hrdom0 : 0 < r_dom)
    (ha_cont : ContinuousOn a (Metric.ball (0 : Euc 2) r_dom)) (ha0 : a 0 = x_hit)
    (hb_cont : ContinuousOn b (Metric.ball (0 : Euc 2) r_dom)) (hb0 : b 0 = 0)
    (hb_cd : ContDiffAt ℝ ∞ b 0) (hb_bij : Function.Bijective (fderiv ℝ b 0)) :
    ∃ (r_tay : ℝ) (sgn : Bool), 0 < r_tay ∧ 2 * r_tay < r_dom ∧
      ∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a (r_sq • u) ∈ Metric.ball x_hit δ_x) ∧
        (∀ u ∈ r2bUnitSq, u ≠ 0 → b (r_sq • u) ≠ 0) ∧
        ∃ PH_mod : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1),
          (∀ z : BoundaryS1, PH_mod (0, z) = (a (r_sq • bdyV2SqLift z), r2bProjS1 (b (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH_mod (1, z) = (x_hit, if sgn then z else r2bReflS1 z)) ∧
          (∀ p : unitInterval × BoundaryS1, (PH_mod p).1 ∈ Metric.ball x_hit δ_x) := by
  obtain ⟨r_tay, sgn, hrt0, hrt_dom, hPull⟩ := bdyV2_transverse_pullback_hit_homotopy
    (fun (u : Euc 2) (z : BoundaryS1) => (u, z)) hδx0 continuousOn_id hrdom0
    ha_cont ha0 hb_cont hb0 hb_cd hb_bij
  refine ⟨r_tay, sgn, hrt0, hrt_dom, fun r_sq hr0 hrle => ?_⟩
  obtain ⟨ha_in, hb_ne, PH, hP0, hP1, hP_sub⟩ := hPull r_sq hr0 hrle
  exact ⟨ha_in, hb_ne, PH, hP0, hP1, fun p => by
    have hm := hP_sub ⟨p, rfl⟩
    rcases hm with ⟨q, hq, hqe⟩; rw [← hqe]; exact hq.1⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Post-compose a pure model homotopy `PH_mod` with any continuous normal-sphere map `Ψ_norm`
and feed directly into `bdyV2_hit_homotopy_to_corridor_cap_sq`! -/
lemma bdyV2_model_homotopy_to_corridor_cap_sq
    (Ψ_norm : Euc 2 → BoundaryS1 → M) {x_hit : Euc 2} {δ_x : ℝ} (hδx0 : 0 < δ_x)
    (hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball x_hit δ_x ×ˢ Set.univ))
    {K_bad K_bB K_MB U_shell : Set M}
    (hΨ_clear : ∀ u ∈ Metric.ball x_hit δ_x, ∀ z : BoundaryS1,
      Ψ_norm u z ∉ K_bad ∧ Ψ_norm u z ∉ K_bB ∧ Ψ_norm u z ∉ K_MB ∧ Ψ_norm u z ∈ U_shell)
    {a b : Euc 2 → Euc 2} {r_sq : ℝ} {sgn : Bool}
    (PH_mod : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1))
    (hP0 : ∀ z : BoundaryS1, PH_mod (0, z) = (a (r_sq • bdyV2SqLift z), r2bProjS1 (b (r_sq • bdyV2SqLift z))))
    (hP1 : ∀ z : BoundaryS1, PH_mod (1, z) = (x_hit, if sgn then z else r2bReflS1 z))
    (hP_in : ∀ p : unitInterval × BoundaryS1, (PH_mod p).1 ∈ Metric.ball x_hit δ_x)
    (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
    {θ₀ δ_arc : ℝ} (hδa0 : 0 < δ_arc)
    (hH0 : ∀ z : BoundaryS1, H_all (0, z) = Ψ_norm x_hit z)
    (hH1 : ∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z))
    (hHD_av : Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad)
    (hHD_sh : Set.range H_all ∪ Set.range D_outer ⊆ U_shell)
    (hH_noMB : Disjoint (Set.range H_all) K_MB)
    (hD_nobB : Disjoint (Set.range D_outer) K_bB)
    (hArc : ∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = Ψ_norm (a (r_sq • u)) (r2bProjS1 (b (r_sq • u)))) ∧
      Disjoint (G '' r2bUnitSq) K_bad ∧
      G '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let g_col : C(BoundaryS1, M) :=
    ⟨fun z => Ψ_norm x_hit z,
     hΨ_cont.comp_continuous (continuous_const.prodMk continuous_id)
       fun _ => ⟨Metric.mem_ball_self hδx0, trivial⟩⟩
  let PH : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (PH_mod p).1 (PH_mod p).2,
     hΨ_cont.comp_continuous PH_mod.continuous fun p => ⟨hP_in p, trivial⟩⟩
  refine bdyV2_hit_homotopy_to_corridor_cap_sq
    (fun u => Ψ_norm (a (r_sq • u)) (r2bProjS1 (b (r_sq • u))))
    g_col sgn PH H_all D_outer hδa0
    (fun z => by change Ψ_norm (PH_mod (0, z)).1 (PH_mod (0, z)).2 = _; rw [hP0 z])
    (fun z => by change Ψ_norm (PH_mod (1, z)).1 (PH_mod (1, z)).2 = _; rw [hP1 z]; rfl)
    (Set.disjoint_left.mpr fun _ ⟨p, hEq⟩ => hEq ▸ (hΨ_clear _ (hP_in p) _).1)
    (Set.disjoint_left.mpr fun _ ⟨p, hEq⟩ => hEq ▸ (hΨ_clear _ (hP_in p) _).2.1)
    (Set.disjoint_left.mpr fun _ ⟨p, hEq⟩ => hEq ▸ (hΨ_clear _ (hP_in p) _).2.2.1)
    (by rintro _ ⟨p, rfl⟩; exact (hΨ_clear _ (hP_in p) _).2.2.2)
    (Set.disjoint_left.mpr fun _ ⟨z, hEq⟩ => hEq ▸ (hΨ_clear _ (Metric.mem_ball_self hδx0) z).1)
    (Set.disjoint_left.mpr fun _ ⟨z, hEq⟩ => hEq ▸ (hΨ_clear _ (Metric.mem_ball_self hδx0) z).2.1)
    (Set.disjoint_left.mpr fun _ ⟨z, hEq⟩ => hEq ▸ (hΨ_clear _ (Metric.mem_ball_self hδx0) z).2.2.1)
    (by rintro _ ⟨z, rfl⟩; exact (hΨ_clear _ (Metric.mem_ball_self hδx0) z).2.2.2)
    hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc

end OnePassPrimitives

/-! ## Section 2: Master Generic One-Pass Simultaneous Vertical-Corridor Push-Down -/

section GenericOnePassCorridorPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma bdyV2_lensInner_closedBall_cpt {ε τ : ℝ} (hε : 0 < ε) (hτ1 : τ ≤ 1) :
    IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) τ) := by
  refine (isCompact_closedBall (0 : Euc 2) τ).image_of_continuousOn
    ((lensInnerMap_contDiffOn hε).continuousOn.mono fun u hu => ?_)
  have h0 : |u 0| ≤ ‖u‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)
  have hb : ‖u‖ ≤ τ := mem_closedBall_zero_iff.mp hu
  change u 0 ^ 2 < 1 + ε ^ 2
  rw [← sq_abs]; nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε]

private lemma bdyV2_lensInner_closedBall_sub {ε τ : ℝ} (hε : 0 < ε) (hεlt : ε < 1 / 4) (hτ1 : τ ≤ 1) :
    lensInnerMap ε '' Metric.closedBall (0 : Euc 2) τ ⊆ parabLens2D := by
  rintro _ ⟨u, hu, rfl⟩
  have h := lensInnerMap_mem_intLens hε hεlt (Metric.closedBall_subset_closedBall hτ1 hu)
  exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

private lemma bdyV2_euc2Prod_norm_v_dist (u v : Euc 2) {ε : ℝ} (hε0 : 0 < ε) (hv : ‖v‖ ≤ 1 + 2 * ε) :
    ∃ v0 : Euc 2, v0 ∈ ClosedD2 ∧ ‖v0‖ = min ‖v‖ 1 ∧
      dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, v0)) ≤ 2 * ε := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, mem_closedBall_zero_iff.mpr h1, (min_eq_left h1).symm, by simp; linarith⟩
  · push Not at h1
    let v0 : Euc 2 := ‖v‖⁻¹ • v
    have hv0_norm : ‖v0‖ = 1 := by
      dsimp only [v0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    refine ⟨v0, mem_closedBall_zero_iff.mpr hv0_norm.le, by rw [hv0_norm, min_eq_right h1.le], ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v0) = euc2ProdToEuc4 (0, v - v0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (0, v - v0)‖ ^ 2 = ‖v - v0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have hvn : ‖v - v0‖ = ‖v‖ - 1 := by
      have : v - v0 = (‖v‖ - 1) • v0 := by
        dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith), hv0_norm, mul_one]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v0)), norm_nonneg (v - v0)]

private lemma bdyV2_torus_v_dist (q : BoundaryS1 × BoundaryS1) (v : Euc 2) {ε : ℝ}
    (hε0 : 0 < ε) (hv : ‖v‖ ≤ 1 + 2 * ε) :
    ∃ v0 : ClosedD2, dist (torusThickMap q.1.1 q.2.1 v) (torusThickMap q.1.1 q.2.1 v0.1) ≤ ε := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨⟨v, mem_closedBall_zero_iff.mpr h1⟩, by simp; linarith⟩
  · push Not at h1
    let v0 : ClosedD2 := ⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])⟩
    have hvn : ‖v - v0.1‖ = ‖v‖ - 1 := by
      have : v - v0.1 = (‖v‖ - 1) • v0.1 := by
        dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
        show ‖v0.1‖ = 1 by dsimp only [v0]; rw [norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)], mul_one]
    refine ⟨v0, (s24c_euc2Prod_dist_le _ _ _ _).trans ?_⟩
    have h0 : dist ((1 + (1 / 4 : ℝ) * v 0) • q.1.1) ((1 + (1 / 4 : ℝ) * v0.1 0) • q.1.1) ≤
        (1 / 4 : ℝ) * ‖v - v0.1‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
        show (1 + (1 / 4 : ℝ) * v 0) - (1 + (1 / 4 : ℝ) * v0.1 0) = (1 / 4) * (v - v0.1) 0 by simp; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - v0.1) 0; nlinarith
    have h1' : dist ((1 + (1 / 4 : ℝ) * v 1) • q.2.1) ((1 + (1 / 4 : ℝ) * v0.1 1) • q.2.1) ≤
        (1 / 4 : ℝ) * ‖v - v0.1‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
        show (1 + (1 / 4 : ℝ) * v 1) - (1 + (1 / 4 : ℝ) * v0.1 1) = (1 / 4) * (v - v0.1) 1 by simp; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - v0.1) 1; nlinarith
    linarith [hvn]

private lemma bdyV2_torus_seam_in_base {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus)
    (q : BoundaryS1 × BoundaryS1) (v : ClosedD2) (hq : q ∈ torusPuncturedBdry) :
    st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) ∈
      st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) := by
  let g := st.toThickened.genus
  let α := (st.seamParam j₂).symm ⟨q, hq⟩
  have hsp : (st.seamParam j₂ α).1 = q := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
  have hgl := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, v), α.2⟩
  have hd : ‖(punctureCenter g j₂ + punctureRadius g • α.1) - punctureCenter g j₂‖ = punctureRadius g := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos st.genus_pos).le,
      norm_eq_one_of_boundaryS1, mul_one]
  have hgl' : st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • α.1, v.1)) =
      st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) := by
    refine hgl.trans ?_
    congr 1; apply congrArg (fun p : BoundaryS1 × BoundaryS1 => torusThickMap p.1.1 p.2.1 v.1) hsp
  rw [← hgl']
  exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr
      ((punctureBall_norm_lt_quarter st.genus_pos j₂ hd.le).le.trans (by norm_num))⟩, v),
    punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hd, rfl⟩, rfl⟩

private lemma bdyV2_base_annulus_disj_torusCore {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus)
    {u v : Euc 2} (hu : ‖u‖ ≤ 1)
    (hup : ∀ j₃ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₃‖)
    (hv0 : 0 < ‖v‖) (hv1 : ‖v‖ ≤ 1)
    (θ φ : BoundaryS1) (hQ : (θ, φ) ∈ torusPunctured2D) :
    st.baseMap (euc2ProdToEuc4 (u, v)) ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 0) := by
  intro hEq
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
  have hmod0 : torusThickMap θ.1 φ.1 0 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ, trivial⟩, rfl⟩
  have hsm : st.baseMap (handleToEuc4 p) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 p, ⟨p, hup, rfl⟩, rfl⟩, ⟨_, hmod0, hEq.symm⟩⟩
  rcases hsm with ⟨_, ⟨p', hp's, rfl⟩, hpe⟩
  have hp'e := st.injOn_base ⟨p', punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hp's, rfl⟩
    ⟨p, hup, rfl⟩ hpe
  have hp_seam : ‖u - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus := by
    have hu' : (p'.1 : Euc 2) = u := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hp'e
    rw [← hu']; exact hp's
  have hρ0 : 0 < punctureRadius st.toThickened.genus := punctureRadius_pos st.genus_pos
  let α : BoundaryS1 := ⟨(punctureRadius st.toThickened.genus)⁻¹ • (u - punctureCenter st.toThickened.genus j₂), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hp_seam,
      inv_mul_cancel₀ hρ0.ne']⟩
  have hqu : punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • α.1 = u := by
    dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
  have hgl : st.baseMap (euc2ProdToEuc4 (u, v)) =
      st.torusMap j₂ (torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 v) :=
    (congrArg (fun w : Euc 2 => st.baseMap (euc2ProdToEuc4 (w, v))) hqu.symm).trans
      (st.seam_glue j₂ ⟨(boundaryS1ToD2 α, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), α.2⟩)
  have hmod_s : torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 v ∈ modelPuncturedTorus4D :=
    ⟨((st.seamParam j₂ α).1, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨le_of_eq (st.seamParam j₂ α).2.symm, trivial⟩, rfl⟩
  have hze := st.injOn_torus j₂ hmod_s hmod0 (hgl.symm.trans hEq)
  have hv_gt : ∀ i : Fin 2, -4 < v i := fun i => by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv1; linarith [(abs_le.mp h1).1]
  have hu1 := r2bTorusUnpack_torusThickMap (θ := (st.seamParam j₂ α).1.1) (φ := (st.seamParam j₂ α).1.2)
    (v := v) (hv_gt 0) (hv_gt 1)
  have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := (0 : Euc 2)) (by norm_num) (by norm_num)
  have hvz : v = 0 := hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hze).trans hu2.2.1)
  rw [hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma bdyV2_transv_comp_diffeo_symm
    {g f : Euc 2 → M} {ψ : SmoothEucDiffeo 2} {x q : Euc 2}
    (hψ_cd : ContDiff ℝ ∞ ψ.toEquiv.symm)
    (hψ_bij : Function.Bijective (fderiv ℝ ψ.toEquiv.symm q))
    (hf_at : DifferentiableAt ℝ (chartAt Euc4 (f (ψ.toEquiv.symm q)) ∘ f) (ψ.toEquiv.symm q))
    (htr : IsManifoldTransverseAt 4 g f x (ψ.toEquiv.symm q)) :
    IsManifoldTransverseAt 4 g (f ∘ ψ.toEquiv.symm) x q := by
  intro hEq
  have hraw := htr hEq
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (g x) ∘ g) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (g x) ∘ (f ∘ ψ.toEquiv.symm)) q).toLinearMap = ⊤
  have hcomp : fderiv ℝ (chartAt Euc4 (g x) ∘ (f ∘ ψ.toEquiv.symm)) q =
      (fderiv ℝ (chartAt Euc4 (g x) ∘ f) (ψ.toEquiv.symm q)).comp (fderiv ℝ ψ.toEquiv.symm q) := by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (g x) ∘ f) (ψ.toEquiv.symm q) := by
      have : g x = f (ψ.toEquiv.symm q) := hEq; rwa [this]
    exact (h1.hasFDerivAt.comp q ((hψ_cd.differentiable (by simp) q).hasFDerivAt)).fderiv
  rw [hcomp]
  have hrange : LinearMap.range
      ((fderiv ℝ (chartAt Euc4 (g x) ∘ f) (ψ.toEquiv.symm q)).comp (fderiv ℝ ψ.toEquiv.symm q)).toLinearMap =
      LinearMap.range (fderiv ℝ (chartAt Euc4 (g x) ∘ f) (ψ.toEquiv.symm q)).toLinearMap := by
    ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ ψ.toEquiv.symm q w, rfl⟩
    · rintro ⟨w, rfl⟩; obtain ⟨u, hu⟩ := hψ_bij.2 w; exact ⟨u, by simp [hu]⟩
  rw [hrange]; exact hraw

set_option maxHeartbeats 2400000 in
/-- **Master Generic One-Pass Multi-Stage Vertical-Corridor Push-Down
(`bdyV2_stage_family_onePass_corridor_pushdown`)**:
Clears **100%** of a finite pairwise-disjoint family `st : Fin N → SmoothModelSurfaceStage4D (b a)`
from a `K_bB`-free continuous map `f` on `parabLens2D` in ONE simultaneous vertical-corridor
cut-and-cap pass (`r2b_exists_distinct_x_shear_parabLens2D` + `v0_parabLens_sq_cut_and_cap_vert_corridor`),
preserving closed `K_keep`, boundary `Φ_col`, the strict `(c, L)`-shell, and certifying **literal
`03D2D` `c = 0` vertical corridor** against `(K_MB_near, K_bB)`! -/
theorem bdyV2_stage_family_onePass_corridor_pushdown
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2}
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip) (hδs_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N : ℕ} {K' : Fin N → Set M} {b : ∀ a : Fin N, FramedDiskBoundary M (K' a)}
    (st : ∀ a : Fin N, SmoothModelSurfaceStage4D (b a))
    (hSt_pw : Pairwise fun a c_a : Fin N =>
      Disjoint (st a).toThickened.thickening (st c_a).toThickened.thickening)
    {K_keep K_bB : Set M} (hKkeep_cl : IsClosed K_keep) (hKbB_cl : IsClosed K_bB)
    (hBdry_sub_keep : ∀ a : Fin N, Set.range (b a).map ⊆ K_keep)
    (hOpen_disj_keep : ∀ a : Fin N, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) K_keep)
    (hOpen_disj_bB : ∀ a : Fin N, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) K_bB)
    (hSt_disj_MB : ∀ a : Fin N, Disjoint (st a).toThickened.thickening
      (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1))
    (hSt_shell : ∀ a : Fin N, ∀ y ∈ (st a).toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_keep ∪ K_bB))
    (hΦ_disj_st : ∀ a : Fin N, Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (st a).toThickened.thickening)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_keep ∪ K_bB))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBaseCor : ∀ (a : Fin N) (u₀ : Euc 2), ‖u₀‖ < 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖u₀ - punctureCenter (st a).toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_keep ∪ ⋃ b : Fin N, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hTorCor : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_keep ∪ ⋃ b : Fin N, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    let K_MB_near : Set M := ⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_core '' parabLens2D) (K_keep ∪ ⋃ a : Fin N, (st a).toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB_near →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  classical
  let K_MB_near : Set M := ⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1
  have hKMB_cl : IsClosed K_MB_near :=
    isClosed_iUnion_of_finite fun k => ((isCompact_closedBall (0 : Euc 2) 1).image (hB_cd k).continuous).isClosed
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let K_st_all : Set M := ⋃ a : Fin N, (st a).toThickened.thickening
  have hKst_cpt : ∀ a : Fin N, IsCompact (st a).toThickened.thickening :=
    fun a => bdyV2_surfaceStage_thickening_isCompact (st a)
  have hKst_all_cl : IsClosed K_st_all := isClosed_iUnion_of_finite fun a => (hKst_cpt a).isClosed
  -- Step 1: Collar isolation for `B_surf` (`ρ₁ ≤ ρ_c`) + per-stage rim guards `η_rim a` & `A_base a`.
  obtain ⟨ρ₁, hρ₁0, hρ₁_rc, _, hCol_iso_B⟩ := bdyV2_collar_isolate_B_only
    hρc0 hρc1 hΦ_sm hΦ_inj hδs0 hδs_lt k_self (fun k => (hB_cd k).continuous)
    hΦ_sheetF hF_strip_clean hG_arc_off_B
  have hρ₁1 : ρ₁ < 1 / 4 := lt_of_le_of_lt hρ₁_rc hρc1
  have hth_sub : Metric.thickening ρ₁ parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρ₁_rc _
  let A_full (a : Fin N) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin (st a).toThickened.genus,
      punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  have hAfull_eq : ∀ a : Fin N, euc2ProdToEuc4 '' (A_full a ×ˢ ClosedD2) =
      handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos := fun a => by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hAfull_cpt : ∀ a : Fin N, IsCompact (A_full a) := fun a => by
    have hcl : IsClosed (A_full a) := by
      have hEq : A_full a = {u : Euc 2 | ‖u‖ ≤ 1} ∩
          ⋂ j₂ : Fin (st a).toThickened.genus,
            {u : Euc 2 | punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by
        ext; simp [A_full]
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1
  have hPB_cpt : ∀ a : Fin N, IsCompact (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos) :=
    fun a => by rw [← hAfull_eq a]; exact ((hAfull_cpt a).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let K_base (a : Fin N) : Set M := (st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)
  have hKbase_cpt : ∀ a : Fin N, IsCompact (K_base a) := fun a =>
    (hPB_cpt a).image_of_continuousOn ((st a).contMDiffOn_baseMap.continuousOn.mono (st a).base_subset_dom)
  have hKbase_sub_st : ∀ a : Fin N, K_base a ⊆ (st a).toThickened.thickening := fun a => by
    rw [(st a).thickening_eq]; exact Set.subset_union_left
  have hf_cpt : IsCompact (f '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
  have hRim_ex : ∀ a : Fin N, ∃ η_rim : ℝ, 0 < η_rim ∧ η_rim ≤ 1 / 4 ∧
      Disjoint (f '' parabLens2D)
        ((st a).baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2))) := by
    intro a
    let S_bdy : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2)
    have hSbdy_cpt : IsCompact S_bdy :=
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hSbdy_sub : S_bdy ⊆ (st a).baseOpenDom ∩ (st a).baseMap ⁻¹' (f '' parabLens2D)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let q : attachingRegion := ⟨(⟨u, Metric.sphere_subset_closedBall hu⟩, ⟨v, hv⟩), hu⟩
      have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase (st a).genus_pos (p := q.1)
        (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
      refine ⟨(st a).base_subset_dom ⟨q.1, hq_pb, rfl⟩, fun hm => ?_⟩
      exact Set.disjoint_left.mp hf_disj hm (Or.inl (hBdry_sub_keep a ⟨q, ((st a).agrees_b q).symm⟩))
    obtain ⟨r_rim, hrrim0, hrrim_sub⟩ := hSbdy_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom
        hf_cpt.isClosed.isOpen_compl) hSbdy_sub
    refine ⟨min (1 / 4 : ℝ) (r_rim / 2), lt_min (by norm_num) (half_pos hrrim0), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1, min_le_left (1 / 4 : ℝ) (r_rim / 2)]
    let u1 : Euc 2 := ‖u‖⁻¹ • u
    have hu1_s : u1 ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) < r_rim := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u1, v) = euc2ProdToEuc4 (u - u1, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u - u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have heq : u - u1 = (‖u‖ - 1) • u1 := by
        dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      have hnu : ‖u - u1‖ = 1 - ‖u‖ := by
        rw [heq, norm_smul, mem_sphere_zero_iff_norm.mp hu1_s, mul_one, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hu.2])]; ring
      have hne : ‖euc2ProdToEuc4 (u - u1, 0)‖ = 1 - ‖u‖ := by
        rw [← hnu]; nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u1, 0)), norm_nonneg (u - u1)]
      rw [hne]; linarith [hu.1, min_le_right (1 / 4 : ℝ) (r_rim / 2)]
    exact (hrrim_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u1, v), ⟨hu1_s, hv⟩, rfl⟩, hdist⟩)).2 hy
  choose η_rim hηr0 hηr_le hBg_disj_f using hRim_ex
  let B_guard (a : Fin N) : Set (Euc 2) := {u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  let A_base (a : Fin N) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2 ∧ ∀ j₂ : Fin (st a).toThickened.genus,
      punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  have hBg_cpt : ∀ a, IsCompact (B_guard a) := fun a =>
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  have hBg_sub_Afull : ∀ a, B_guard a ⊆ A_full a := fun a u hu => ⟨hu.2, fun j₂ => by
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter (st a).genus_pos j₂ hlt.le, hu.1, hηr_le a]⟩
  have hAbase_sub_full : ∀ a, A_base a ⊆ A_full a := fun a u hu => ⟨by linarith [hu.1, hηr0 a], hu.2⟩
  have hRim_guard : ∀ a, A_full a \ A_base a ⊆ B_guard a := fun a u ⟨h1, h2⟩ =>
    ⟨by by_contra hlt; push Not at hlt; exact h2 ⟨by linarith [hηr0 a], h1.2⟩, h1.1⟩
  have hAbase_cpt : ∀ a, IsCompact (A_base a) := fun a => by
    have hcl : IsClosed (A_base a) := by
      have hEq : A_base a = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2} ∩
          ⋂ j₂ : Fin (st a).toThickened.genus,
            {u : Euc 2 | punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by
        ext; simp [A_base]
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (hAfull_cpt a).of_isClosed_subset hcl (hAbase_sub_full a)
  have hAbase_ne : ∀ a, (A_base a).Nonempty := fun a => by
    refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, fun j₂ => ?_⟩
    · have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      have hn : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
      linarith [hηr_le a]
    · by_contra hlt; push Not at hlt
      have hq := punctureBall_norm_lt_quarter (st a).genus_pos j₂ hlt.le
      have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
  let K_guard_all : Set M := ⋃ a : Fin N, (st a).baseMap '' (euc2ProdToEuc4 '' (B_guard a ×ˢ ClosedD2))
  have hKguard_cl : IsClosed K_guard_all := isClosed_iUnion_of_finite fun a =>
    (((hBg_cpt a).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous |>.image_of_continuousOn
      ((st a).contMDiffOn_baseMap.continuousOn.mono fun _ ⟨p, hp, hpe⟩ =>
        (st a).base_subset_dom (hAfull_eq a ▸ ⟨p, ⟨hBg_sub_Afull a hp.1, hp.2⟩, hpe⟩))).isClosed
  obtain ⟨δ_g, hδg0, hδg⟩ := bdyV2_exists_pos_dist_compact_closed hf_cpt hKguard_cl
    (Set.disjoint_iUnion_right.mpr hBg_disj_f)
  -- Step 2: Finite smooth covers of all `A_base a` & all `torusPunctured2D`, plus single re-smoothing!
  have hBaseCov_ex : ∀ a : Fin N, ∃ (nB : ℕ) (sB : Fin nB → Euc 2 → M),
      (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sB b)) ∧
      (∀ (g_f : Euc 2 → M) (p : Euc 2),
        (∀ b : Fin nB, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 g_f (sB b) p u) →
        ∀ x ∈ A_base a, IsManifoldTransverseAt 4 (fun u => (st a).baseMap (euc2ProdToEuc4 (u, 0))) g_f x p) := fun a => by
    let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' (st a).baseOpenDom
    have hUg_open : IsOpen U_g :=
      (st a).isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hAUg : A_base a ⊆ U_g := fun u hu => (st a).base_subset_dom (hAfull_eq a ▸
      ⟨(u, 0), ⟨hAbase_sub_full a hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
    exact r2b_chart_local_transv_cover hUg_open (hAbase_cpt a) hAUg
      ((st a).contMDiffOn_baseMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn fun _ hu => hu)
  choose nB sB hsB_cd hsB_tr using hBaseCov_ex
  have hTorCov_ex : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus),
      ∃ (nT : ℕ) (sT : Fin nT → Euc 2 → M),
        (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sT b)) ∧
        (∀ (g_f : Euc 2 → M) (p : Euc 2),
          (∀ b : Fin nT, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 g_f (sT b) p u) →
          ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
            IsManifoldTransverseAt 4 (fun u => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) g_f 0 p) :=
    fun a j₂ => r2b_torus_local_transv_cover ((st a).isOpen_torusOpenDom j₂) ((st a).contMDiffOn_torusMap j₂)
      v0_isCompact_torusPunctured2D (fun q hq => (st a).torus_subset_dom j₂
        ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩)
  choose nT sT hsT_cd hsT_tr using hTorCov_ex
  let SurfIdx := Fin N_B ⊕ (Σ a : Fin N, Fin (nB a)) ⊕ (Σ (a : Fin N) (j₂ : Fin (st a).toThickened.genus), Fin (nT a j₂))
  let eS : SurfIdx ≃ Fin (Fintype.card SurfIdx) := Fintype.equivFin SurfIdx
  let surfAll : Fin (Fintype.card SurfIdx) → Euc 2 → M := fun idx =>
    match eS.symm idx with
    | Sum.inl k => B_surf k
    | Sum.inr (Sum.inl ⟨a, b⟩) => sB a b
    | Sum.inr (Sum.inr ⟨a, j₂, b⟩) => sT a j₂ b
  have hsurfAll_cd : ∀ idx, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surfAll idx) := fun idx => by
    dsimp only [surfAll]; cases eS.symm idx with
    | inl k => exact hB_cd k
    | inr x => cases x with
      | inl ab => exact hsB_cd ab.1 ab.2
      | inr ajb => exact hsT_cd ajb.1 ajb.2.1 ajb.2.2
  let TorIdx := Σ a : Fin N, Fin (st a).toThickened.genus
  let eC : TorIdx ≃ Fin (Fintype.card TorIdx) := Fintype.equivFin TorIdx
  let seamCur : Fin (Fintype.card TorIdx) → Euc 1 → M := fun idx s =>
    let aj := eC.symm idx
    (st aj.1).baseMap (euc2ProdToEuc4 (punctureCenter (st aj.1).toThickened.genus aj.2 +
      punctureRadius (st aj.1).toThickened.genus • (r2bUnitCircle (s 0)).1, 0))
  have hseam_eval : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (s : Euc 1),
      seamCur (eC ⟨a, j₂⟩) s = (st a).baseMap (euc2ProdToEuc4 (punctureCenter (st a).toThickened.genus j₂ +
        punctureRadius (st a).toThickened.genus • (r2bUnitCircle (s 0)).1, 0)) := fun a j₂ s => by
    dsimp only [seamCur]; rw [Equiv.symm_apply_apply]
  let Q_all : Set M := K_MB_near ∪ K_st_all
  have hQall_cl : IsClosed Q_all := hKMB_cl.union hKst_all_cl
  have hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ₁ parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q_all := fun p hp hth hQ => by
    rcases hQ with hMB | hSt
    · rcases Set.mem_iUnion.mp hMB with ⟨k, v, hv, hEq⟩
      obtain ⟨_, s, t, _, _, hz_eq, _⟩ := hCol_iso_B _ hth k v hv hEq.symm
      have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun w : Euc4 => w 1) hz_eq
      have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun w : Euc4 => w 2) hz_eq
      have hhp := hp.2.1; rw [h1, h2] at hhp; exact lt_irrefl _ hhp
    · rcases Set.mem_iUnion.mp hSt with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hΦ_disj_st a) ⟨_, hth_sub hth, rfl⟩ ha
  obtain ⟨W, τ, hW_shell, hτ1, hτ2, _, _, hW_tr, _, hW_cur, hW_bandQ, hW_outer_th, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip
      (hKkeep_cl.union hKbB_cl) hρ₁0 hρ₁1 (hΦ_sm.mono hth_sub) (hΦ_inj.mono hth_sub)
      (fun z hz => hΦ_bij z (hth_sub hz)) (hΦ_disj_keep.mono_left (Set.image_mono hth_sub))
      (fun y hy => hΦ_shell y (Set.image_mono hth_sub hy)) hf_cont hf_bdry hf_disj hf_shell
      (half_pos hδg0) hQall_cl hQ_col_clear hsurfAll_cd Set.finite_empty
      (K_c := fun _ => Metric.closedBall (0 : Euc 1) Real.pi) (curve := seamCur)
      (fun _ => isCompact_closedBall _ _)
      (fun idx => (bdyV2_stage_seam_curve_smooth (st (eC.symm idx).1) (eC.symm idx).2).1)
  let U_f : Set (Euc 2) := (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
    Metric.thickening W.r_W parabLens4D
  obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
    fun p hp => r2b_wCore_bdry_eq W hp
  have hW_disj_keep : Disjoint (W.wCore '' parabLens2D) (K_keep ∪ K_bB) :=
    Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ hK =>
      Set.disjoint_left.mp W.disj_K ⟨_, hLens_Uf hp, hEq⟩ hK
  have hW_sh : ∀ p ∈ parabLens2D, W.wCore p ∈ U_sh := fun p hp =>
    hW_shell (W.wCore p) ⟨_, hLens_Uf hp, rfl⟩
  have hW_disj_guard : Disjoint (W.wCore '' parabLens2D) K_guard_all := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
    linarith [dist_comm (W.wCore p) (f p), hW_c0 p hp, hδg (f p) ⟨p, hp, rfl⟩ (W.wCore p) hy]
  let K_in : Set (Euc 2) := lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
  let U_band : Set (Euc 2) := lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
  have hKin_cpt : IsCompact K_in := bdyV2_lensInner_closedBall_cpt W.hε_pos (by linarith [sq_nonneg W.ε])
  have hKin_sub : K_in ⊆ parabLens2D :=
    bdyV2_lensInner_closedBall_sub W.hε_pos (by linarith [W.hε_le.trans (min_le_right _ _)]) (by linarith [sq_nonneg W.ε])
  have hIn_of_st : ∀ p ∈ parabLens2D, W.wCore p ∈ K_st_all → p ∈ K_in := fun p hp hst => by
    by_contra hnin
    by_cases hbd : p ∈ U_band
    · exact hW_bandQ p hbd hnin (Or.inr hst)
    · have hct : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W.core_outer_eq_collarTwist p hp hbd
      rw [hct] at hst; rcases Set.mem_iUnion.mp hst with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hΦ_disj_st a) ⟨_, hth_sub (hW_outer_th p hp hbd), rfl⟩ ha
  have hIn_of_MB_int : ∀ p ∈ parabLensInt2D, W.wCore p ∈ K_MB_near → p ∈ K_in := fun p hp hMB => by
    by_contra hnin
    by_cases hbd : p ∈ U_band
    · exact hW_bandQ p hbd hnin (Or.inl hMB)
    · have hp_l := parabLensInt2D_subset_parabLens2D hp
      have hct : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W.core_outer_eq_collarTwist p hp_l hbd
      rw [hct] at hMB; rcases Set.mem_iUnion.mp hMB with ⟨k, v, hv, hEq⟩
      obtain ⟨_, s, t, _, _, hz_eq, _⟩ := hCol_iso_B _ (hW_outer_th p hp_l hbd) k v hv hEq.symm
      exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hp.1 hp.2.1 hp.2.2).1
        (WithLp.toLp 2 ![s, t]) hz_eq
  -- Finiteness of `P_MB_int` via `finite_manifold_transverse_intersections`!
  let P_MB_int : Set (Euc 2) := {p ∈ parabLensInt2D | W.wCore p ∈ K_MB_near}
  have hPMB_fin : P_MB_int.Finite := by
    have hfin_k : ∀ k : Fin N_B, {pv : Euc 2 × Euc 2 | pv.1 ∈ K_in ∧ pv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore pv.1 = B_surf k pv.2}.Finite := fun k =>
      finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        hKin_cpt hUf_open (hKin_sub.trans hLens_Uf) hW_cd
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _) (hB_cd k).contMDiffOn
        (fun p hp v hv => by
          have h := hW_tr (eS (Sum.inl k)) p hp v hv
          simpa [surfAll, eS] using h)
    refine (Set.finite_iUnion fun k : Fin N_B => (hfin_k k).image Prod.fst).subset fun p ⟨hp, hMB⟩ => ?_
    rcases Set.mem_iUnion.mp hMB with ⟨k, v, hv, hEq⟩
    exact Set.mem_iUnion.mpr ⟨k, (p, v), ⟨hIn_of_MB_int p hp ⟨_, ⟨k, rfl⟩, v, hv, hEq⟩, hv, hEq.symm⟩, rfl⟩
  -- Every `W.wCore` hit with `A_base a × {0}` lies in `interior (A_base a)` & is transverse; every torus hit has `Q > 1/16` & is transverse!
  have hW_seam_miss : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (p : Euc 2), p ∈ parabLens2D →
      ∀ s ∈ Metric.closedBall (0 : Euc 1) Real.pi, W.wCore p ≠ seamCur (eC ⟨a, j₂⟩) s := fun a j₂ p hp s hs heq => by
    have hst_m : seamCur (eC ⟨a, j₂⟩) s ∈ K_st_all := by
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      rw [hseam_eval a j₂ s]
      exact (bdyV2_stage_seam_curve_smooth (st a) j₂).2.1 s |>.1
    exact hW_cur (eC ⟨a, j₂⟩) p (hIn_of_st p hp (heq ▸ hst_m)) s hs heq
  have hAbase_int_eq : ∀ (a : Fin N) (u : Euc 2), u ∈ A_base a → ‖u‖ < 1 - η_rim a / 2 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖u - punctureCenter (st a).toThickened.genus j₂‖) →
      u ∈ interior (A_base a) := fun a u _ h1 h2 =>
    mem_interior.mpr ⟨{w : Euc 2 | ‖w‖ < 1 - η_rim a / 2} ∩
        ⋂ j₂ : Fin (st a).toThickened.genus,
          {w : Euc 2 | punctureRadius (st a).toThickened.genus < ‖w - punctureCenter (st a).toThickened.genus j₂‖},
      fun w ⟨hw1, hw2⟩ => ⟨hw1.le, fun j₂ => (Set.mem_iInter.mp hw2 j₂).le⟩,
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm),
      ⟨h1, Set.mem_iInter.mpr h2⟩⟩
  have hBaseHit_props : ∀ (a : Fin N) (p : Euc 2), p ∈ parabLens2D → ∀ x ∈ A_base a,
      W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0)) →
      x ∈ interior (A_base a) ∧ p ∈ parabLensInt2D ∧
      IsManifoldTransverseAt 4 (fun u => (st a).baseMap (euc2ProdToEuc4 (u, 0))) W.wCore x p := by
    intro a p hp x hx hEq
    have hx1 : ‖x‖ < 1 - η_rim a / 2 := lt_of_le_of_ne hx.1 fun heq =>
      Set.disjoint_left.mp hW_disj_guard ⟨p, hp, rfl⟩ (Set.mem_iUnion.mpr ⟨a, _,
        ⟨(x, 0), ⟨⟨by linarith [hηr0 a], by linarith [hηr0 a]⟩, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hEq.symm⟩)
    have hx2 : ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖x - punctureCenter (st a).toThickened.genus j₂‖ := fun j₂ =>
      lt_of_le_of_ne (hx.2 j₂) fun heq => by
        obtain ⟨s, hs, hse⟩ := (bdyV2_stage_seam_curve_smooth (st a) j₂).2.2 x heq.symm
        exact hW_seam_miss a j₂ p hp s hs (hEq.trans (hse.trans (hseam_eval a j₂ s).symm))
    have hmem_st : W.wCore p ∈ K_st_all := Set.mem_iUnion.mpr ⟨a, hKbase_sub_st a
      ⟨_, hAfull_eq a ▸ ⟨(x, 0), ⟨hAbase_sub_full a hx, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hEq.symm⟩⟩
    have hp_in := hIn_of_st p hp hmem_st
    have hp_int : p ∈ parabLensInt2D := by
      rcases hp_in with ⟨u, hu, rfl⟩
      exact lensInnerMap_mem_intLens W.hε_pos (by linarith [W.hε_le.trans (min_le_right _ _)])
        (Metric.closedBall_subset_closedBall (by linarith [sq_nonneg W.ε]) hu)
    refine ⟨hAbase_int_eq a x hx hx1 hx2, hp_int, hsB_tr a W.wCore p (fun b u hu => ?_) x hx⟩
    simpa [surfAll, eS] using hW_tr (eS (Sum.inr (Sum.inl ⟨a, b⟩))) p hp_in u hu
  have hTorHit_props : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (p : Euc 2), p ∈ parabLens2D →
      ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧ p ∈ parabLensInt2D ∧
      IsManifoldTransverseAt 4 (fun u => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) W.wCore 0 p := by
    intro a j₂ p hp θ φ hQ hEq
    have hQgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 :=
      lt_of_le_of_ne hQ fun heq => by
        let α := ((st a).seamParam j₂).symm ⟨(θ, φ), heq.symm⟩
        have hsp : ((st a).seamParam j₂ α).1 = (θ, φ) :=
          congrArg Subtype.val (((st a).seamParam j₂).apply_symm_apply _)
        let v0 : ClosedD2 := ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩
        have hgl := (st a).seam_glue j₂ ⟨(boundaryS1ToD2 α, v0), α.2⟩
        let u_s := punctureCenter (st a).toThickened.genus j₂ + punctureRadius (st a).toThickened.genus • α.1
        have hd : ‖u_s - punctureCenter (st a).toThickened.genus j₂‖ = punctureRadius (st a).toThickened.genus := by
          dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (punctureRadius_pos (st a).genus_pos).le, norm_eq_one_of_boundaryS1, mul_one]
        obtain ⟨s, hs, hse⟩ := (bdyV2_stage_seam_curve_smooth (st a) j₂).2.2 u_s hd
        have hgl' : (st a).baseMap (euc2ProdToEuc4 (u_s, 0)) = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) :=
          hgl.trans (by congr 1; apply congrArg (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) hsp)
        exact hW_seam_miss a j₂ p hp s hs (hEq.trans (hgl'.symm.trans (hse.trans (hseam_eval a j₂ s).symm)))
    have hmem_st : W.wCore p ∈ K_st_all := Set.mem_iUnion.mpr ⟨a, by
      rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
        ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ, trivial⟩, rfl⟩, hEq.symm⟩)⟩
    have hp_in := hIn_of_st p hp hmem_st
    have hp_int : p ∈ parabLensInt2D := by
      rcases hp_in with ⟨u, hu, rfl⟩
      exact lensInnerMap_mem_intLens W.hε_pos (by linarith [W.hε_le.trans (min_le_right _ _)])
        (Metric.closedBall_subset_closedBall (by linarith [sq_nonneg W.ε]) hu)
    refine ⟨hQgt, hp_int, hsT_tr a j₂ W.wCore p (fun b u hu => ?_) θ φ hQ⟩
    simpa [surfAll, eS] using hW_tr (eS (Sum.inr (Sum.inr ⟨a, j₂, b⟩))) p hp_in u hu
  -- Define finite hit sets `P_hits_base a` and `P_hits_tor a j₂` (compact + isolated via local pullback!):
  let P_hits_base (a : Fin N) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ x ∈ A_base a, W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0))}
  let P_hits_tor (a : Fin N) (j₂ : Fin (st a).toThickened.genus) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
      W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0)}
  have hPb_fin : ∀ a : Fin N, (P_hits_base a).Finite := fun a => by
    let K_c : Set M := (st a).baseMap '' (euc2ProdToEuc4 '' (A_base a ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))
    have hKc_cpt : IsCompact K_c :=
      (((hAbase_cpt a).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        ((st a).contMDiffOn_baseMap.continuousOn.mono fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, hpe⟩ =>
          (st a).base_subset_dom (hAfull_eq a ▸ ⟨(u, v), ⟨hAbase_sub_full a hu, by
            rw [Set.mem_singleton_iff.mp hv]; exact mem_closedBall_zero_iff.mpr (by simp)⟩, hpe⟩))
    have hP_cpt : IsCompact (P_hits_base a) := by
      have hEq : P_hits_base a = parabLens2D ∩ W.wCore ⁻¹' K_c := by
        ext p; constructor
        · rintro ⟨hp, x, hx, he⟩; exact ⟨hp, _, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, he.symm⟩
        · rintro ⟨hp, _, ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩, he⟩; exact ⟨hp, x, hx, he.symm⟩
      rw [hEq]
      exact isCompact_parabLens2D.of_isClosed_subset
        ((hW_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hKc_cpt.isClosed)
        (fun _ h => h.1)
    have hiso : ∀ p ∈ P_hits_base a, ∃ ρ > 0, Metric.ball p ρ ∩ P_hits_base a ⊆ {p} := fun p ⟨hpL, x, hx, hEq⟩ => by
      obtain ⟨hx_int, _, htr⟩ := hBaseHit_props a p hpL x hx hEq
      obtain ⟨δ_x, hδx0, hδx_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
      obtain ⟨r_dom, fa, fb, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
        bdyV2_local_transverse_pullback (st a).isOpen_baseOpenDom
          ((st a).base_subset_dom (hAfull_eq a ▸ ⟨(x, 0), ⟨hAbase_sub_full a hx, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩))
          (st a).contMDiffOn_baseMap ((st a).bij_fderiv_baseMap _ ((st a).base_subset_dom
            (hAfull_eq a ▸ ⟨(x, 0), ⟨hAbase_sub_full a hx, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)))
          hUf_open (hLens_Uf hpL) hW_cd hEq htr hδx0 (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨r_tay, _, hrt0, hrt_dom, hMod⟩ :=
        bdyV2_transverse_pullback_model_homotopy hδx0 hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
      obtain ⟨_, hb_ne, _⟩ := hMod r_tay hrt0 le_rfl
      refine ⟨r_tay, hrt0, fun q ⟨hqB, _, x', hx', hfq⟩ => ?_⟩
      by_contra hne
      have hdiff_lt : ‖q - p‖ < r_tay := by simpa [Metric.mem_ball, dist_eq_norm] using hqB
      have hu_sq : r_tay⁻¹ • (q - p) ∈ r2bUnitSq := by
        have hn : ‖r_tay⁻¹ • (q - p)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt0.le), inv_mul_le_iff₀ hrt0, mul_one]; exact hdiff_lt.le
        exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r_tay⁻¹ • (q - p)) (0 : Fin 2)).trans hn,
               (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r_tay⁻¹ • (q - p)) (1 : Fin 2)).trans hn⟩
      have hu_ne : r_tay⁻¹ • (q - p) ≠ 0 := smul_ne_zero (inv_ne_zero hrt0.ne') (sub_ne_zero.mpr hne)
      have hsc : r_tay • (r_tay⁻¹ • (q - p)) = q - p := by rw [smul_smul, mul_inv_cancel₀ hrt0.ne', one_smul]
      have hfb_ne : fb (q - p) ≠ 0 := by rw [← hsc]; exact hb_ne _ hu_sq hu_ne
      obtain ⟨ha_in, hb_le, hfeq⟩ := hpull (q - p) (by rw [mem_ball_zero_iff]; linarith)
      rw [add_sub_cancel] at hfeq
      have hze := (st a).injOn_base
        (hAfull_eq a ▸ ⟨(fa (q - p), fb (q - p)), ⟨hAbase_sub_full a (interior_subset (hδx_sub ha_in)),
          mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)
        (hAfull_eq a ▸ ⟨(x', 0), ⟨hAbase_sub_full a hx', mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
        (hfeq.symm.trans hfq)
      have hbv0 : fb (q - p) = 0 := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hze
      exact hfb_ne hbv0
    choose ρ hρ0 hρ using hiso
    obtain ⟨s, hs⟩ := hP_cpt.elim_finite_subcover (fun p : P_hits_base a => Metric.ball p.1 (ρ p.1 p.2))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ0 p hp)⟩)
    refine (s.image Subtype.val).finite_toSet.subset fun p hp => ?_
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqs, (hρ q.1 q.2 ⟨hpq, hp⟩).symm⟩)
  have hPt_fin : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus), (P_hits_tor a j₂).Finite := fun a j₂ => by
    let K_c : Set M := (st a).torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)
    have hKc_cpt : IsCompact K_c :=
      (v0_isCompact_torusPunctured2D.image (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))).image_of_continuousOn
        (((st a).contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨q, hq, hqe⟩ =>
          (st a).torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, hqe⟩)
    have hP_cpt : IsCompact (P_hits_tor a j₂) := by
      have hEq : P_hits_tor a j₂ = parabLens2D ∩ W.wCore ⁻¹' K_c := by
        ext p; constructor
        · rintro ⟨hp, θ, φ, hQ, he⟩; exact ⟨hp, _, ⟨(θ, φ), hQ, rfl⟩, he.symm⟩
        · rintro ⟨hp, _, ⟨⟨θ, φ⟩, hQ, rfl⟩, he⟩; exact ⟨hp, θ, φ, hQ, he.symm⟩
      rw [hEq]
      exact isCompact_parabLens2D.of_isClosed_subset
        ((hW_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hKc_cpt.isClosed)
        (fun _ h => h.1)
    have hiso : ∀ p ∈ P_hits_tor a j₂, ∃ ρ > 0, Metric.ball p ρ ∩ P_hits_tor a j₂ ⊆ {p} := fun p ⟨hpL, θ, φ, hQ, hEq⟩ => by
      obtain ⟨hQgt, _, htr⟩ := hTorHit_props a j₂ p hpL θ φ hQ hEq
      have hQcont : Continuous (fun u : Euc 2 =>
          ‖(s32cRotS1 (u 0) θ).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ).1 - torusBaseE0‖ ^ 2) :=
        (((bdyV2_rotAngle2D_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk continuous_const)).sub
          continuous_const).norm.pow 2).add
        (((bdyV2_rotAngle2D_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.prodMk continuous_const)).sub
          continuous_const).norm.pow 2)
      obtain ⟨δ_x, hδx0, hδx_Q⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hQcont) (0 : Euc 2)
        (by simpa [s32cRotS1, rotAngle2D_zero] using hQgt)
      obtain ⟨r_dom, fa, fb, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
        bdyV2_torus_local_transverse_pullback ((st a).isOpen_torusOpenDom j₂) ((st a).contMDiffOn_torusMap j₂)
          ((st a).bij_fderiv_torusMap j₂) ((st a).torus_subset_dom j₂
            ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ, trivial⟩, rfl⟩)
          hUf_open (hLens_Uf hpL) hW_cd hEq htr hδx0 (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨r_tay, _, hrt0, hrt_dom, hMod⟩ :=
        bdyV2_transverse_pullback_model_homotopy hδx0 hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
      obtain ⟨_, hb_ne, _⟩ := hMod r_tay hrt0 le_rfl
      refine ⟨r_tay, hrt0, fun q ⟨hqB, _, θ', φ', hQ', hfq⟩ => ?_⟩
      by_contra hne
      have hdiff_lt : ‖q - p‖ < r_tay := by simpa [Metric.mem_ball, dist_eq_norm] using hqB
      have hu_sq : r_tay⁻¹ • (q - p) ∈ r2bUnitSq := by
        have hn : ‖r_tay⁻¹ • (q - p)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt0.le), inv_mul_le_iff₀ hrt0, mul_one]; exact hdiff_lt.le
        exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r_tay⁻¹ • (q - p)) (0 : Fin 2)).trans hn,
               (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r_tay⁻¹ • (q - p)) (1 : Fin 2)).trans hn⟩
      have hsc : r_tay • (r_tay⁻¹ • (q - p)) = q - p := by rw [smul_smul, mul_inv_cancel₀ hrt0.ne', one_smul]
      have hfb_ne : fb (q - p) ≠ 0 := by rw [← hsc]; exact hb_ne _ hu_sq (smul_ne_zero (inv_ne_zero hrt0.ne') (sub_ne_zero.mpr hne))
      obtain ⟨ha_in, hb_le, hfeq⟩ := hpull (q - p) (by rw [mem_ball_zero_iff]; linarith)
      rw [add_sub_cancel] at hfeq
      have hQfa : (1 / 16 : ℝ) < ‖(s32cRotS1 ((fa (q - p)) 0) θ).1 - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 ((fa (q - p)) 1) φ).1 - torusBaseE0‖ ^ 2 := by
        have hq := hδx_Q ha_in; change (16 : ℝ)⁻¹ < _ at hq; linarith
      have hze := (st a).injOn_torus j₂
        ⟨((s32cRotS1 ((fa (q - p)) 0) θ, s32cRotS1 ((fa (q - p)) 1) φ),
          ⟨fb (q - p), mem_closedBall_zero_iff.mpr (by linarith)⟩), ⟨hQfa.le, trivial⟩, rfl⟩
        ⟨((θ', φ'), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ', trivial⟩, rfl⟩
        (hfeq.symm.trans hfq)
      have hv_gt : ∀ i : Fin 2, -4 < (fb (q - p)) i := fun i => by
        have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (fb (q - p)) i).trans hb_le; linarith [(abs_le.mp h1).1]
      have hu1 := r2bTorusUnpack_torusThickMap (θ := s32cRotS1 ((fa (q - p)) 0) θ) (φ := s32cRotS1 ((fa (q - p)) 1) φ)
        (v := fb (q - p)) (hv_gt 0) (hv_gt 1)
      have hu2 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (v := (0 : Euc 2)) (by norm_num) (by norm_num)
      exact hfb_ne (hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hze).trans hu2.2.1))
    choose ρ hρ0 hρ using hiso
    obtain ⟨s, hs⟩ := hP_cpt.elim_finite_subcover (fun p : P_hits_tor a j₂ => Metric.ball p.1 (ρ p.1 p.2))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ0 p hp)⟩)
    refine (s.image Subtype.val).finite_toSet.subset fun p hp => ?_
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqs, (hρ q.1 q.2 ⟨hpq, hp⟩).symm⟩)
  -- Step 3: Distinct-`x` shear `ψ` on `P_hits ∪ P_MB_int`!
  let P_hits : Set (Euc 2) := (⋃ a : Fin N, P_hits_base a) ∪ ⋃ (a : Fin N) (j₂ : Fin (st a).toThickened.genus), P_hits_tor a j₂
  have hPhits_fin : P_hits.Finite :=
    (Set.finite_iUnion hPb_fin).union (Set.finite_iUnion fun a => Set.finite_iUnion (hPt_fin a))
  have hPhits_int : P_hits ⊆ parabLensInt2D := by
    rintro p (hB | hT)
    · rcases Set.mem_iUnion.mp hB with ⟨a, hpL, x, hx, hEq⟩; exact (hBaseHit_props a p hpL x hx hEq).2.1
    · rcases Set.mem_iUnion.mp hT with ⟨a, hja⟩; rcases Set.mem_iUnion.mp hja with ⟨j₂, hpL, θ, φ, hQ, hEq⟩
      exact (hTorHit_props a j₂ p hpL θ φ hQ hEq).2.1
  have hDisj_hit_MB : Disjoint P_hits P_MB_int := Set.disjoint_left.mpr fun p hp hMB => by
    rcases hp with hB | hT
    · rcases Set.mem_iUnion.mp hB with ⟨a, _, x, hx, hEq⟩
      exact Set.disjoint_left.mp (hSt_disj_MB a) (hKbase_sub_st a ⟨_, hAfull_eq a ▸
        ⟨(x, 0), ⟨hAbase_sub_full a hx, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hEq.symm⟩) hMB.2
    · rcases Set.mem_iUnion.mp hT with ⟨a, hja⟩; rcases Set.mem_iUnion.mp hja with ⟨j₂, _, θ, φ, hQ, hEq⟩
      exact Set.disjoint_left.mp (hSt_disj_MB a) (by
        rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
          ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ, trivial⟩, rfl⟩, hEq.symm⟩)) hMB.2
  let P_all : Set (Euc 2) := P_hits ∪ P_MB_int
  have hPall_fin : P_all.Finite := hPhits_fin.union hPMB_fin
  obtain ⟨δ_bdry, ψ, hδb0, hψ_fix, hψ_lens, hψ_int, hψ_injX⟩ :=
    r2b_exists_distinct_x_shear_parabLens2D hPall_fin (Set.union_subset hPhits_int fun _ h => h.1)
  have hψsymm_lens : ∀ q, q ∈ parabLens2D → ψ.toEquiv.symm q ∈ parabLens2D := fun q hq => by rw [hψ_lens]; simpa using hq
  have hψsymm_int : ∀ q, q ∈ parabLensInt2D → ψ.toEquiv.symm q ∈ parabLensInt2D := fun q hq => by rw [hψ_int]; simpa using hq
  have hψsymm_bdry : ∀ q ∈ parabLensBdry2D, ψ.toEquiv.symm q = q := fun q hq =>
    (Equiv.symm_apply_eq ψ.toEquiv).mpr (hψ_fix q (Or.inl (Metric.self_subset_thickening hδb0 _ hq))).symm
  let f₁ : Euc 2 → M := fun q => W.wCore (ψ.toEquiv.symm q)
  let U_f1 : Set (Euc 2) := ψ.toEquiv.symm ⁻¹' U_f
  have hUf1_open : IsOpen U_f1 := hUf_open.preimage ψ.contDiff_invFun.continuous
  have hLens_Uf1 : parabLens2D ⊆ U_f1 := fun q hq => hLens_Uf (hψsymm_lens q hq)
  have hf₁_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f₁ U_f1 :=
    hW_cd.comp ψ.contDiff_invFun.contMDiff.contMDiffOn fun _ h => h
  have hf₁_cont : ContinuousOn f₁ parabLens2D := hf₁_cd.continuousOn.mono hLens_Uf1
  have hf₁_bdry : ∀ q ∈ parabLensBdry2D, f₁ q = Φ_col (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) := fun q hq => by
    dsimp only [f₁]; rw [hψsymm_bdry q hq]; exact hW_bdry q hq
  have hf₁_img_sub : f₁ '' parabLens2D ⊆ W.wCore '' parabLens2D := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨ψ.toEquiv.symm q, hψsymm_lens q hq, rfl⟩
  have hψsymm_bij : ∀ q : Euc 2, Function.Bijective (fderiv ℝ ψ.toEquiv.symm q) := fun q => by
    have h1 := ((ψ.contDiff_toFun.differentiable (by simp) (ψ.toEquiv.symm q)).hasFDerivAt.comp q
      (ψ.contDiff_invFun.differentiable (by simp) q).hasFDerivAt).fderiv
    have h2 := ((ψ.contDiff_invFun.differentiable (by simp) (ψ.toEquiv (ψ.toEquiv.symm q))).hasFDerivAt.comp
      (ψ.toEquiv.symm q) (ψ.contDiff_toFun.differentiable (by simp) (ψ.toEquiv.symm q)).hasFDerivAt).fderiv
    have hid1 : (fun x => ψ.toEquiv (ψ.toEquiv.symm x)) = id := funext fun x => ψ.toEquiv.apply_symm_apply x
    have hid2 : (fun x => ψ.toEquiv.symm (ψ.toEquiv x)) = id := funext fun x => ψ.toEquiv.symm_apply_apply x
    change fderiv ℝ (fun x => ψ.toEquiv (ψ.toEquiv.symm x)) q = _ at h1
    rw [hid1, fderiv_id] at h1
    change fderiv ℝ (fun x => ψ.toEquiv.symm (ψ.toEquiv x)) (ψ.toEquiv.symm q) = _ at h2
    rw [hid2, fderiv_id, Equiv.apply_symm_apply] at h2
    exact ⟨Function.LeftInverse.injective (f := fderiv ℝ ψ.toEquiv.symm q) (g := fderiv ℝ ψ.toEquiv (ψ.toEquiv.symm q))
      fun v => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) h1.symm,
      Function.RightInverse.surjective (f := fderiv ℝ ψ.toEquiv.symm q) (g := fderiv ℝ ψ.toEquiv (ψ.toEquiv.symm q))
      fun v => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) h2.symm⟩
  -- Enumerate `P_hits` via `Fin M_hits` and classify each hit as base `(a, x)` or torus `(a, j₂, θ, φ)`:
  let S_hits : Finset (Euc 2) := hPhits_fin.toFinset
  let M_hits : ℕ := S_hits.card
  let eH : Fin M_hits ≃ S_hits := S_hits.equivFin.symm
  let p_orig : Fin M_hits → Euc 2 := fun h => (eH h).1
  let q_h : Fin M_hits → Euc 2 := fun h => ψ.toEquiv (p_orig h)
  have hp_orig_mem : ∀ h, p_orig h ∈ P_hits := fun h => hPhits_fin.mem_toFinset.mp (eH h).2
  have hqh_int : ∀ h, q_h h ∈ parabLensInt2D := fun h => (hψ_int (p_orig h)).mp (hPhits_int (hp_orig_mem h))
  -- Step 4: For EVERY hit `h : Fin M_hits`, extract `r_max h`, local chart pullback `(a_h, b_h)`, `r_sq h`, & pure model homotopy `PH_mod h`!
  have hr_max_each : ∀ h : Fin M_hits, ∃ r_max : ℝ, 0 < r_max ∧
      r2bClosedSq (q_h h) r_max ⊆ parabLensInt2D ∧
      ∀ z ∈ P_all, z ≠ p_orig h → 2 * r_max < |(ψ.toEquiv z) 0 - (q_h h) 0| := by
    intro h
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D (q_h h) (hqh_int h)
    let S_other : Finset (Euc 2) := hPall_fin.toFinset.erase (p_orig h)
    have hgap : ∃ d_x : ℝ, 0 < d_x ∧ ∀ z ∈ S_other, d_x < |(ψ.toEquiv z) 0 - (q_h h) 0| := by
      by_cases hne : S_other.Nonempty
      · obtain ⟨z_m, hz_m, hmin⟩ := S_other.exists_min_image (fun z => |(ψ.toEquiv z) 0 - (q_h h) 0|) hne
        have hz_ne : z_m ≠ p_orig h := (Finset.mem_erase.mp hz_m).1
        have hz_all : z_m ∈ P_all := hPall_fin.mem_toFinset.mp (Finset.mem_erase.mp hz_m).2
        have hpos : 0 < |(ψ.toEquiv z_m) 0 - (q_h h) 0| := abs_pos.mpr (sub_ne_zero.mpr fun heq =>
          hz_ne (hψ_injX hz_all (Or.inl (hp_orig_mem h)) heq))
        exact ⟨|(ψ.toEquiv z_m) 0 - (q_h h) 0| / 2, half_pos hpos,
          fun z hz => lt_of_lt_of_le (half_lt_self hpos) (hmin z hz)⟩
      · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨d_x, hdx0, hdx⟩ := hgap
    refine ⟨min (r_b / 4) (d_x / 4), lt_min (by positivity) (by positivity), fun q hq => hrb_sub ?_, fun z hz hne => ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - q_h h‖ ^ 2 = (q 0 - (q_h h) 0) ^ 2 + (q 1 - (q_h h) 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : |q 0 - (q_h h) 0| ≤ r_b / 4 := hq.1.trans (min_le_left _ _)
      have h1 : |q 1 - (q_h h) 1| ≤ r_b / 4 := hq.2.trans (min_le_left _ _)
      have h0s : (q 0 - (q_h h) 0) ^ 2 ≤ (r_b / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 - (q_h h) 0)]
      have h1s : (q 1 - (q_h h) 1) ^ 2 ≤ (r_b / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1 - (q_h h) 1)]
      nlinarith [norm_nonneg (q - q_h h)]
    · have := hdx z (Finset.mem_erase.mpr ⟨hne, hPall_fin.mem_toFinset.mpr hz⟩)
      linarith [min_le_right (r_b / 4) (d_x / 4)]
  choose r_max hrmax0 hrmax_int hrmax_gap using hr_max_each
  -- Extract tagged local data + `r_sq h` + pure model homotopy `PH_mod h` for each hit `h`:
  let HitData (h : Fin M_hits) : Prop :=
    ∃ (tag : (Σ a : Fin N, Euc 2) ⊕ (Σ (a : Fin N) (j₂ : Fin (st a).toThickened.genus), BoundaryS1 × BoundaryS1))
      (δ_x r_sq : ℝ) (fa fb : Euc 2 → Euc 2) (sgn : Bool) (PH_mod : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1)),
      0 < δ_x ∧ 0 < r_sq ∧ r_sq ≤ r_max h ∧
      (∀ u ∈ r2bUnitSq, u ≠ 0 → fb (r_sq • u) ≠ 0) ∧
      (∀ u ∈ r2bUnitSq, ‖fb (r_sq • u)‖ ≤ 1 / 2) ∧
      (∀ z : BoundaryS1, PH_mod (0, z) = (fa (r_sq • bdyV2SqLift z), r2bProjS1 (fb (r_sq • bdyV2SqLift z)))) ∧
      (match tag with
       | Sum.inl ⟨a, x₀⟩ =>
           Metric.closedBall x₀ δ_x ⊆ interior (A_base a) ∧
           (∀ u ∈ r2bUnitSq, fa (r_sq • u) ∈ Metric.ball x₀ δ_x ∧
             f₁ (q_h h + r_sq • u) = (st a).baseMap (euc2ProdToEuc4 (fa (r_sq • u), fb (r_sq • u)))) ∧
           (∀ z : BoundaryS1, PH_mod (1, z) = (x₀, if sgn then z else r2bReflS1 z)) ∧
           (∀ p : unitInterval × BoundaryS1, (PH_mod p).1 ∈ Metric.ball x₀ δ_x)
       | Sum.inr ⟨a, j₂, θ₀, φ₀⟩ =>
           (∃ η_h : ℝ, 0 < η_h ∧ ∀ u ∈ Metric.closedBall (0 : Euc 2) δ_x,
             1 / 16 + η_h ≤ ‖(s32cRotS1 (u 0) θ₀).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ₀).1 - torusBaseE0‖ ^ 2) ∧
           (∀ u ∈ r2bUnitSq, fa (r_sq • u) ∈ Metric.ball (0 : Euc 2) δ_x ∧
             f₁ (q_h h + r_sq • u) = (st a).torusMap j₂
               (torusThickMap (s32cRotS1 ((fa (r_sq • u)) 0) θ₀).1 (s32cRotS1 ((fa (r_sq • u)) 1) φ₀).1 (fb (r_sq • u)))) ∧
           (∀ z : BoundaryS1, PH_mod (1, z) = (0, if sgn then z else r2bReflS1 z)) ∧
           (∀ p : unitInterval × BoundaryS1, (PH_mod p).1 ∈ Metric.ball (0 : Euc 2) δ_x))
  have hHitData : ∀ h : Fin M_hits, HitData h := fun h => by
    rcases hp_orig_mem h with hB | hT
    · rcases Set.mem_iUnion.mp hB with ⟨a, hpL, x₀, hx₀, hEq⟩
      obtain ⟨hx_int, _, htrW⟩ := hBaseHit_props a (p_orig h) hpL x₀ hx₀ hEq
      obtain ⟨δ_0, hδ0, hδ0_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx_int
      let δ_x : ℝ := δ_0 / 2
      have hδx0 : 0 < δ_x := half_pos hδ0
      have hcb_sub : Metric.closedBall x₀ δ_x ⊆ interior (A_base a) :=
        (Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hδ0_sub
      have hf1_eq : f₁ (q_h h) = (st a).baseMap (euc2ProdToEuc4 (x₀, 0)) := by
        dsimp only [f₁, q_h]; rw [Equiv.symm_apply_apply]; exact hEq
      have htr1 : IsManifoldTransverseAt 4 (fun u => (st a).baseMap (euc2ProdToEuc4 (u, 0))) f₁ x₀ (q_h h) := by
        refine bdyV2_transv_comp_diffeo_symm ψ.contDiff_invFun (hψsymm_bij (q_h h)) ?_ (by simpa [q_h] using htrW)
        have hq_mem_Uf : ψ.toEquiv.symm (q_h h) ∈ U_f := hLens_Uf (by simpa [q_h] using hpL)
        have hW_at := hW_cd.contMDiffAt (hUf_open.mem_nhds hq_mem_Uf)
        let y_c : M := W.wCore (ψ.toEquiv.symm (q_h h))
        have he_at := (contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y_c)).contMDiffAt
          ((chartAt Euc4 y_c).open_source.mem_nhds (mem_chart_source Euc4 y_c))
        exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp (ψ.toEquiv.symm (q_h h)) hW_at)).differentiableAt (by simp)
      obtain ⟨r_dom, fa, fb, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
        bdyV2_local_transverse_pullback (st a).isOpen_baseOpenDom
          ((st a).base_subset_dom (hAfull_eq a ▸ ⟨(x₀, 0), ⟨hAbase_sub_full a hx₀, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩))
          (st a).contMDiffOn_baseMap ((st a).bij_fderiv_baseMap _ ((st a).base_subset_dom
            (hAfull_eq a ▸ ⟨(x₀, 0), ⟨hAbase_sub_full a hx₀, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)))
          hUf1_open (hLens_Uf1 (parabLensInt2D_subset_parabLens2D (hqh_int h))) hf₁_cd hf1_eq htr1
          hδx0 (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨r_tay, sgn, hrt0, hrt_dom, hMod⟩ :=
        bdyV2_transverse_pullback_model_homotopy hδx0 hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
      let r_sq : ℝ := min (r_max h) r_tay
      have hrsq0 : 0 < r_sq := lt_min (hrmax0 h) hrt0
      obtain ⟨_, hb_ne, PH_mod, hP0, hP1, hP_in⟩ := hMod r_sq hrsq0 (min_le_right _ _)
      have hsq_in_dom : ∀ u ∈ r2bUnitSq, r_sq • u ∈ Metric.ball (0 : Euc 2) r_dom := fun u hu => by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrsq0.le]
        have hu2 : ‖u‖ ≤ 2 := by
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
          have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
          nlinarith [norm_nonneg u]
        nlinarith [min_le_right (r_max h) r_tay]
      exact ⟨Sum.inl ⟨a, x₀⟩, δ_x, r_sq, fa, fb, sgn, PH_mod, hδx0, hrsq0, min_le_left _ _, hb_ne,
        fun u hu => (hpull _ (hsq_in_dom u hu)).2.1, hP0, hcb_sub,
        fun u hu => ⟨(hpull _ (hsq_in_dom u hu)).1, (hpull _ (hsq_in_dom u hu)).2.2⟩, hP1, hP_in⟩
    · rcases Set.mem_iUnion.mp hT with ⟨a, hja⟩; rcases Set.mem_iUnion.mp hja with ⟨j₂, hpL, θ₀, φ₀, hQ, hEq⟩
      obtain ⟨hQgt, _, htrW⟩ := hTorHit_props a j₂ (p_orig h) hpL θ₀ φ₀ hQ hEq
      let η_h : ℝ := (‖θ₀.1 - torusBaseE0‖ ^ 2 + ‖φ₀.1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2
      have hηh0 : 0 < η_h := by dsimp only [η_h]; linarith
      have hQcont : Continuous (fun u : Euc 2 =>
          ‖(s32cRotS1 (u 0) θ₀).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ₀).1 - torusBaseE0‖ ^ 2) :=
        (((bdyV2_rotAngle2D_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk continuous_const)).sub
          continuous_const).norm.pow 2).add
        (((bdyV2_rotAngle2D_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.prodMk continuous_const)).sub
          continuous_const).norm.pow 2)
      obtain ⟨δ_0, hδ0, hδ0_Q⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hQcont) (0 : Euc 2)
        (by simpa [s32cRotS1, rotAngle2D_zero, η_h] using show (1 / 16 : ℝ) + η_h < _ by dsimp only [η_h]; linarith)
      let δ_x : ℝ := δ_0 / 2
      have hδx0 : 0 < δ_x := half_pos hδ0
      have hf1_eq : f₁ (q_h h) = (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 0) := by
        dsimp only [f₁, q_h]; rw [Equiv.symm_apply_apply]; exact hEq
      have htr1 : IsManifoldTransverseAt 4
          (fun u => (st a).torusMap j₂ (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (u, 0)))) f₁ 0 (q_h h) := by
        refine bdyV2_transv_comp_diffeo_symm ψ.contDiff_invFun (hψsymm_bij (q_h h)) ?_ (by simpa [q_h] using htrW)
        have hq_mem_Uf : ψ.toEquiv.symm (q_h h) ∈ U_f := hLens_Uf (by simpa [q_h] using hpL)
        have hW_at := hW_cd.contMDiffAt (hUf_open.mem_nhds hq_mem_Uf)
        let y_c : M := W.wCore (ψ.toEquiv.symm (q_h h))
        have he_at := (contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y_c)).contMDiffAt
          ((chartAt Euc4 y_c).open_source.mem_nhds (mem_chart_source Euc4 y_c))
        exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp (ψ.toEquiv.symm (q_h h)) hW_at)).differentiableAt (by simp)
      obtain ⟨r_dom, fa, fb, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
        bdyV2_torus_local_transverse_pullback ((st a).isOpen_torusOpenDom j₂) ((st a).contMDiffOn_torusMap j₂)
          ((st a).bij_fderiv_torusMap j₂) ((st a).torus_subset_dom j₂
            ⟨((θ₀, φ₀), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ, trivial⟩, rfl⟩)
          hUf1_open (hLens_Uf1 (parabLensInt2D_subset_parabLens2D (hqh_int h))) hf₁_cd hf1_eq htr1
          hδx0 (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨r_tay, sgn, hrt0, hrt_dom, hMod⟩ :=
        bdyV2_transverse_pullback_model_homotopy hδx0 hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
      let r_sq : ℝ := min (r_max h) r_tay
      have hrsq0 : 0 < r_sq := lt_min (hrmax0 h) hrt0
      obtain ⟨_, hb_ne, PH_mod, hP0, hP1, hP_in⟩ := hMod r_sq hrsq0 (min_le_right _ _)
      have hsq_in_dom : ∀ u ∈ r2bUnitSq, r_sq • u ∈ Metric.ball (0 : Euc 2) r_dom := fun u hu => by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrsq0.le]
        have hu2 : ‖u‖ ≤ 2 := by
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
          have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
          nlinarith [norm_nonneg u]
        nlinarith [min_le_right (r_max h) r_tay]
      exact ⟨Sum.inr ⟨a, j₂, θ₀, φ₀⟩, δ_x, r_sq, fa, fb, sgn, PH_mod, hδx0, hrsq0, min_le_left _ _, hb_ne,
        fun u hu => (hpull _ (hsq_in_dom u hu)).2.1, hP0,
        ⟨η_h, hηh0, fun u hu => by
          have hq := hδ0_Q (Metric.closedBall_subset_ball (half_lt_self hδ0) hu)
          change (16 : ℝ)⁻¹ + _ < _ at hq; dsimp only [η_h]; linarith⟩,
        fun u hu => ⟨(hpull _ (hsq_in_dom u hu)).1, (hpull _ (hsq_in_dom u hu)).2.2⟩, hP1, hP_in⟩
  choose tag δ_x r_sq fa fb sgn PH_mod hδx0 hrsq0 hrsq_le hfb_ne hfb_le hPH0 hTagProps using hHitData
  have hSq_int : ∀ h, r2bClosedSq (q_h h) (r_sq h) ⊆ parabLensInt2D := fun h q hq =>
    hrmax_int h ⟨hq.1.trans (hrsq_le h), hq.2.trans (hrsq_le h)⟩
  have hStrip_pw : Pairwise fun h₁ h₂ : Fin M_hits =>
      Disjoint (Set.Icc ((q_h h₁) 0 - r_sq h₁) ((q_h h₁) 0 + r_sq h₁))
        (Set.Icc ((q_h h₂) 0 - r_sq h₂) ((q_h h₂) 0 + r_sq h₂)) := by
    intro h₁ h₂ hne; rw [Set.disjoint_left]; intro x hx1 hx2
    have hpne : p_orig h₁ ≠ p_orig h₂ := fun heq => hne (eH.injective (Subtype.ext heq))
    have hg1 := hrmax_gap h₁ (p_orig h₂) (Or.inl (hp_orig_mem h₂)) hpne.symm
    have hg2 := hrmax_gap h₂ (p_orig h₁) (Or.inl (hp_orig_mem h₁)) hpne
    have hdiff : |(q_h h₂) 0 - (q_h h₁) 0| ≤ r_sq h₁ + r_sq h₂ := abs_le.mpr ⟨by linarith [hx1.1, hx1.2, hx2.1, hx2.2], by linarith [hx1.1, hx1.2, hx2.1, hx2.2]⟩
    have hdiff' : |(q_h h₁) 0 - (q_h h₂) 0| ≤ r_sq h₁ + r_sq h₂ := by rwa [abs_sub_comm]
    linarith [hrsq_le h₁, hrsq_le h₂]
  have hSq_pw : Pairwise fun h₁ h₂ : Fin M_hits =>
      Disjoint (r2bClosedSq (q_h h₁) (r_sq h₁)) (r2bClosedSq (q_h h₂) (r_sq h₂)) := by
    intro h₁ h₂ hne; rw [Set.disjoint_left]; intro q hq1 hq2
    have hx1 : q 0 ∈ Set.Icc ((q_h h₁) 0 - r_sq h₁) ((q_h h₁) 0 + r_sq h₁) :=
      ⟨by linarith [(abs_le.mp hq1.1).1], by linarith [(abs_le.mp hq1.1).2]⟩
    have hx2 : q 0 ∈ Set.Icc ((q_h h₂) 0 - r_sq h₂) ((q_h h₂) 0 + r_sq h₂) :=
      ⟨by linarith [(abs_le.mp hq2.1).1], by linarith [(abs_le.mp hq2.1).2]⟩
    exact Set.disjoint_left.mp (hStrip_pw hne) hx1 hx2
  -- Compact complement `K_rem := parabLens2D \ ⋃ h, r2bOpenSq (q_h h) (r_sq h)`:
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ h : Fin M_hits, r2bOpenSq (q_h h) (r_sq h)
  have hOpenSq : ∀ h : Fin M_hits, IsOpen (r2bOpenSq (q_h h) (r_sq h)) := fun h =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hKrem_cpt : IsCompact K_rem := isCompact_parabLens2D.diff (isOpen_iUnion hOpenSq)
  have hf1Krem_cpt : IsCompact (f₁ '' K_rem) := hKrem_cpt.image_of_continuousOn (hf₁_cont.mono Set.sdiff_subset)
  have hBdrySq_sub_Krem : ∀ (h : Fin M_hits) (u : Euc 2), u ∈ r2bUnitSqBdry → q_h h + r_sq h • u ∈ K_rem := by
    intro h u hu
    have hu_sq := r2bUnitSqBdry_subset hu
    have hcl : q_h h + r_sq h • u ∈ r2bClosedSq (q_h h) (r_sq h) := by
      constructor
      · change |(q_h h 0 + r_sq h * u 0) - q_h h 0| ≤ r_sq h
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 h)]; nlinarith [hu_sq.1, hrsq0 h]
      · change |(q_h h 1 + r_sq h * u 1) - q_h h 1| ≤ r_sq h
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 h)]; nlinarith [hu_sq.2, hrsq0 h]
    refine ⟨parabLensInt2D_subset_parabLens2D (hSq_int h hcl), ?_⟩
    intro hm; rcases Set.mem_iUnion.mp hm with ⟨h', hh'⟩
    by_cases heq : h' = h
    · subst h'
      have h0 : |u 0| < 1 := by
        have h1 : |r_sq h * u 0| < r_sq h := by simpa [add_sub_cancel_left] using hh'.1
        rw [abs_mul, abs_of_pos (hrsq0 h)] at h1; nlinarith [hrsq0 h]
      have h1 : |u 1| < 1 := by
        have h2 : |r_sq h * u 1| < r_sq h := by simpa [add_sub_cancel_left] using hh'.2
        rw [abs_mul, abs_of_pos (hrsq0 h)] at h2; nlinarith [hrsq0 h]
      have hm1 : max |u 0| |u 1| = 1 := hu
      linarith [max_lt h0 h1]
    · exact Set.disjoint_left.mp (hSq_pw heq) ⟨hh'.1.le, hh'.2.le⟩ hcl
  have hBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
    rcases hq.2 with h | h <;> exact ⟨hq.1, by linarith, by linarith⟩
  have hKbdry1_cpt : IsCompact (f₁ '' parabLensBdry2D) :=
    (isCompact_parabLens2D.of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
      hBdry2D_sub).image_of_continuousOn (hf₁_cont.mono hBdry2D_sub)
  have hf1_cpt : IsCompact (f₁ '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf₁_cont
  -- Pairwise positive separation across the `N` stages!
  obtain ⟨d_st, hdst0, hdst_pw⟩ := bdyV2_finite_compact_pairwise_sep hKst_cpt hSt_pw
  -- Step 5: Construct pairwise-disjoint base push-outs `P_base a` (`a : Fin N`) and `f₂ := P_base_all ∘ f₁`!
  let K_torSq_all : Set M := ⋃ h : Fin M_hits, match tag h with
    | Sum.inl _ => ∅
    | Sum.inr _ => f₁ '' r2bClosedSq (q_h h) (r_sq h)
  have hClosedSq_cpt : ∀ h, IsCompact (r2bClosedSq (q_h h) (r_sq h)) := fun h =>
    isCompact_parabLens2D.of_isClosed_subset
      ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
      (fun _ hq => parabLensInt2D_subset_parabLens2D (hSq_int h hq))
  have hKtorSq_cl : IsClosed K_torSq_all := isClosed_iUnion_of_finite fun h => by
    cases tag h
    · exact isClosed_empty
    · exact ((hClosedSq_cpt h).image_of_continuousOn
        (hf₁_cont.mono fun _ hq => parabLensInt2D_subset_parabLens2D (hSq_int h hq))).isClosed
  have hBasePush_ex : ∀ a : Fin N, ∃ (r_lo_b δ_u ε_b : ℝ) (P_b : C(M, M)),
      0 < r_lo_b ∧ r_lo_b < 1 / 2 ∧ 0 < δ_u ∧ 0 < ε_b ∧
      let N_full := euc2ProdToEuc4 '' (Metric.cthickening δ_u (A_base a) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))
      let B_box := euc2ProdToEuc4 '' (Metric.cthickening δ_u (A_base a) ×ˢ {v : Euc 2 | r_lo_b / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_b})
      (euc2ProdToEuc4 '' ((A_full a ∪ Metric.cthickening δ_u (A_base a)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)) ⊆ (st a).baseOpenDom) ∧
      Set.InjOn (st a).baseMap (euc2ProdToEuc4 '' ((A_full a ∪ Metric.cthickening δ_u (A_base a)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))) ∧
      (st a).baseMap '' N_full ⊆ U_sh ∧
      (st a).baseMap '' N_full ⊆ Metric.thickening d_st (st a).toThickened.thickening ∧
      Disjoint ((st a).baseMap '' N_full) (K_keep ∪ K_bB ∪ K_MB_near ∪ f₁ '' parabLensBdry2D ∪ K_torSq_all) ∧
      Disjoint ((st a).baseMap '' B_box)
        (⋃ j₂ : Fin (st a).toThickened.genus,
          (st a).torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)) ∧
      Disjoint (f₁ '' parabLens2D) ((st a).baseMap '' (euc2ProdToEuc4 '' (B_guard a ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)))) ∧
      (∀ y ∈ f₁ '' K_rem, y ∉ (st a).baseMap '' (euc2ProdToEuc4 '' (A_base a ×ˢ {v : Euc 2 | ‖v‖ < r_lo_b}))) ∧
      (∀ h : Fin M_hits, ∀ x₀ : Euc 2, tag h = Sum.inl ⟨a, x₀⟩ →
        Disjoint ((st a).baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall x₀ (δ_x h) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))))
          (⋃ j₂ : Fin (st a).toThickened.genus, (st a).torusMap j₂ '' modelPuncturedTorus4D)) ∧
      (∀ x ∉ (st a).baseMap '' B_box, P_b x = x) ∧
      (∀ u ∈ A_base a, ∀ v : Euc 2, r_lo_b ≤ ‖v‖ → ‖v‖ ≤ 1 + ε_b →
        P_b ((st a).baseMap (euc2ProdToEuc4 (u, v))) = (st a).baseMap (euc2ProdToEuc4 (u, ((1 + ε_b) / ‖v‖) • v))) ∧
      (∀ z ∈ B_box, ∃ t : ℝ, 1 ≤ t ∧ euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, t • (euc4ToEuc2Prod z).2) ∈ B_box ∧
        P_b ((st a).baseMap z) = (st a).baseMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, t • (euc4ToEuc2Prod z).2))) ∧
      (∀ x : M, x ∉ (st a).baseMap '' (euc2ProdToEuc4 '' (A_base a ×ˢ {v : Euc 2 | ‖v‖ < r_lo_b})) →
        P_b x ∉ (st a).baseMap '' (euc2ProdToEuc4 '' (A_base a ×ˢ ClosedD2))) := by
    intro a
    -- First pick `r_lo_b ∈ (0, 1/2)` below `f₁ '' K_rem` over `A_base a`:
    have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A_base a ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      ((hAbase_cpt a).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hA0_sub : euc2ProdToEuc4 '' (A_base a ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆
        (st a).baseOpenDom ∩ (st a).baseMap ⁻¹' (f₁ '' K_rem)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hv0 : v = 0 := Set.mem_singleton_iff.mp hv; subst hv0
      refine ⟨(st a).base_subset_dom (hAfull_eq a ▸ ⟨(u, 0), ⟨hAbase_sub_full a hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩), ?_⟩
      rintro ⟨q, ⟨hqL, hqout⟩, hfq⟩
      have hmemP : ψ.toEquiv.symm q ∈ P_hits_base a := ⟨hψsymm_lens q hqL, u, hu, hfq⟩
      let h : Fin M_hits := eH.symm ⟨ψ.toEquiv.symm q, hPhits_fin.mem_toFinset.mpr (Or.inl (Set.mem_iUnion.mpr ⟨a, hmemP⟩))⟩
      have hqh_eq : q_h h = q := by dsimp only [q_h, p_orig, h]; simp
      exact hqout (Set.mem_iUnion.mpr ⟨h, hqh_eq ▸ ⟨by simp [hrsq0 h], by simp [hrsq0 h]⟩⟩)
    obtain ⟨r_t, hrt0, hrt_sub⟩ := hA0_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom hf1Krem_cpt.isClosed.isOpen_compl)
      hA0_sub
    let r_lo_b : ℝ := min (1 / 4 : ℝ) (r_t / 2)
    have hrlob0 : 0 < r_lo_b := lt_min (by norm_num) (half_pos hrt0)
    have hrlob_half : r_lo_b < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hno_lo : ∀ y ∈ f₁ '' K_rem, y ∉ (st a).baseMap '' (euc2ProdToEuc4 '' (A_base a ×ˢ {v : Euc 2 | ‖v‖ < r_lo_b})) := by
      rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_t (euc2ProdToEuc4 '' (A_base a ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, v) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
        have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have hn : ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
        rw [hn]; linarith [show ‖v‖ < r_lo_b from hv, min_le_right (1 / 4 : ℝ) (r_t / 2)]
      exact (hrt_sub hth).2 hy
    -- Now pick `δ_u, ε_b > 0` small enough for injectivity, `U_sh`, `d_st`, avoidance, torus-core, guard, and hit-balls!
    obtain ⟨r_inj, hrinj0, hrinj_dom, hrinj⟩ := r2b_injOn_open_nhds_of_compact
      (st a).isOpen_baseOpenDom (hPB_cpt a) (st a).base_subset_dom
      (st a).contMDiffOn_baseMap (st a).bij_fderiv_baseMap (st a).injOn_base
    let K_av_base : Set M := K_keep ∪ K_bB ∪ K_MB_near ∪ f₁ '' parabLensBdry2D ∪ K_torSq_all
    have hKav_cl : IsClosed K_av_base :=
      (((hKkeep_cl.union hKbB_cl).union hKMB_cl).union hKbdry1_cpt.isClosed).union hKtorSq_cl
    let U_col : Set Euc4 := (st a).baseOpenDom ∩ (st a).baseMap ⁻¹'
      (U_sh ∩ Metric.thickening d_st (st a).toThickened.thickening ∩ K_av_baseᶜ)
    have hUcol_open : IsOpen U_col := (st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
      (st a).isOpen_baseOpenDom ((hUsh_open.inter Metric.isOpen_thickening).inter hKav_cl.isOpen_compl)
    have hAD_cpt : IsCompact (euc2ProdToEuc4 '' (A_base a ×ˢ ClosedD2)) :=
      ((hAbase_cpt a).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r_col, hrcol0, hrcol_sub⟩ := hAD_cpt.exists_thickening_subset_open hUcol_open (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hAbase_sub_full a hu).1⟩, ⟨v, hv⟩)
      have hth : (st a).baseMap (handleToEuc4 p) ∈ (st a).toThickened.thickening := hKbase_sub_st a ⟨_, ⟨p, hu.2, rfl⟩, rfl⟩
      have hnb : (st a).baseMap (handleToEuc4 p) ∉ Set.range (b a).map :=
        bdyV2_stage_basePt_not_bdry' (st a) hu.2 (by linarith [hu.1, hηr0 a])
      refine ⟨(st a).base_subset_dom ⟨p, hu.2, rfl⟩, ⟨⟨hSt_shell a _ hth,
        Metric.self_subset_thickening hdst0 _ hth⟩, ?_⟩⟩
      rintro ((((hk | hkb) | hmb) | hbd) | hts)
      · exact Set.disjoint_left.mp (hOpen_disj_keep a) ⟨hth, hnb⟩ hk
      · exact Set.disjoint_left.mp (hOpen_disj_bB a) ⟨hth, hnb⟩ hkb
      · exact Set.disjoint_left.mp (hSt_disj_MB a) hth hmb
      · rcases hbd with ⟨q, hq, hqe⟩; rw [hf₁_bdry q hq] at hqe
        exact Set.disjoint_left.mp (hΦ_disj_st a)
          ⟨_, Metric.self_subset_thickening hρc0 _ ⟨by simp, by simp, hq.1, hq.2⟩, rfl⟩ (hqe ▸ hth)
      · rcases Set.mem_iUnion.mp hts with ⟨h, hh⟩
        cases htag : tag h with
        | inl _ => rw [htag] at hh; exact hh.elim
        | inr ajt =>
          rw [htag] at hh; rcases hh with ⟨q, hq, hqe⟩
          obtain ⟨⟨η_h, hηh0, hQ_cb⟩, hPull_t, _, _⟩ := htag ▸ hTagProps h
          let uq : Euc 2 := (r_sq h)⁻¹ • (q - q_h h)
          have huq : uq ∈ r2bUnitSq := ⟨by
            change |(r_sq h)⁻¹ * (q 0 - (q_h h) 0)| ≤ 1
            rw [abs_mul, abs_of_pos (inv_pos.mpr (hrsq0 h)), inv_mul_le_iff₀ (hrsq0 h), mul_one]; exact hq.1, by
            change |(r_sq h)⁻¹ * (q 1 - (q_h h) 1)| ≤ 1
            rw [abs_mul, abs_of_pos (inv_pos.mpr (hrsq0 h)), inv_mul_le_iff₀ (hrsq0 h), mul_one]; exact hq.2⟩
          have hqeq : q_h h + r_sq h • uq = q := by
            dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ (hrsq0 h).ne', one_smul, add_sub_cancel]
          obtain ⟨hfa_b, hfeq⟩ := hPull_t uq huq; rw [hqeq] at hfeq
          have hQgt : (1 / 16 : ℝ) < ‖(s32cRotS1 ((fa h (r_sq h • uq)) 0) ajt.2.2.1).1 - torusBaseE0‖ ^ 2 +
              ‖(s32cRotS1 ((fa h (r_sq h • uq)) 1) ajt.2.2.2).1 - torusBaseE0‖ ^ 2 := by
            linarith [hQ_cb _ (Metric.ball_subset_closedBall hfa_b)]
          have hfb1 : ‖fb h (r_sq h • uq)‖ ≤ 1 := (hfb_le h uq huq).trans (by norm_num)
          have hmt : f₁ q ∈ (st ajt.1).torusMap ajt.2.1 '' modelPuncturedTorus4D := by
            rw [hfeq]; exact ⟨_, ⟨((s32cRotS1 _ ajt.2.2.1, s32cRotS1 _ ajt.2.2.2),
              ⟨fb h (r_sq h • uq), mem_closedBall_zero_iff.mpr hfb1⟩), ⟨hQgt.le, trivial⟩, rfl⟩, rfl⟩
          by_cases hab : ajt.1 = a
          · rcases ajt with ⟨a₁, j₁, θ₁, φ₁⟩; dsimp only at hab hQgt hfeq hmt; subst hab
            exact bdyV2_stage_torusPt_not_base (st a₁) j₁ hQgt
              ⟨fb h (r_sq h • uq), mem_closedBall_zero_iff.mpr hfb1⟩ (by rw [← hfeq, hqe]; exact ⟨_, ⟨p, hu.2, rfl⟩, rfl⟩)
          · exact Set.disjoint_left.mp (hSt_pw hab)
              (by rw [(st ajt.1).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨ajt.2.1, hmt⟩)) (hqe ▸ hth))
    -- Annulus `A_base a × {r_lo_b / 2 ≤ ‖v‖ ≤ 1}` avoids `K_torCore a`:
    let K_torCore : Set M := ⋃ j₂ : Fin (st a).toThickened.genus,
      (st a).torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)
    have hKtc_cl : IsClosed K_torCore := isClosed_iUnion_of_finite fun j₂ =>
      ((v0_isCompact_torusPunctured2D.image (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))).image_of_continuousOn
        (((st a).contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨q, hq, hqe⟩ =>
          (st a).torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, hqe⟩)).isClosed
    have hAnn_cpt : IsCompact (euc2ProdToEuc4 '' (A_base a ×ˢ {v : Euc 2 | r_lo_b / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1})) :=
      ((hAbase_cpt a).prod ((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ h => mem_closedBall_zero_iff.mpr h.2)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r_tc, hrtc0, hrtc_sub⟩ := hAnn_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom hKtc_cl.isOpen_compl)
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
          refine ⟨(st a).base_subset_dom (hAfull_eq a ▸ ⟨(u, v), ⟨hAbase_sub_full a hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩), ?_⟩
          intro hm; rcases Set.mem_iUnion.mp hm with ⟨j₂, _, ⟨⟨θ, φ⟩, hQ, rfl⟩, hEq⟩
          exact bdyV2_base_annulus_disj_torusCore (st a) j₂ (hAbase_sub_full a hu).1 hu.2 (by linarith) hv2 θ φ hQ hEq.symm)
    -- Rim guard margin `r_bg` for `B_guard a × ClosedD2` avoiding `f₁ '' parabLens2D`:
    have hBgD_cpt : IsCompact (euc2ProdToEuc4 '' (B_guard a ×ˢ ClosedD2)) :=
      ((hBg_cpt a).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r_bg, hrbg0, hrbg_sub⟩ := hBgD_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom hf1_cpt.isClosed.isOpen_compl)
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact ⟨(st a).base_subset_dom (hAfull_eq a ▸ ⟨(u, v), ⟨hBg_sub_Afull a hu, hv⟩, rfl⟩), fun hm =>
            Set.disjoint_left.mp (hW_disj_guard.mono_left hf₁_img_sub) hm
              (Set.mem_iUnion.mpr ⟨a, _, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩)⟩)
    -- Base-hit balls `closedBall x₀ (δ_x h) × ClosedD2` avoid `⋃ j₂, torusMap j₂ '' modelPuncturedTorus4D`:
    let K_torAll_a : Set M := ⋃ j₂ : Fin (st a).toThickened.genus, (st a).torusMap j₂ '' modelPuncturedTorus4D
    have hKtorA_cl : IsClosed K_torAll_a := isClosed_iUnion_of_finite fun j₂ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((st a).contMDiffOn_torusMap j₂).continuousOn.mono ((st a).torus_subset_dom j₂))).isClosed
    let S_hitBalls : Set Euc4 := ⋃ h : Fin M_hits, match tag h with
      | Sum.inl ⟨a', x₀⟩ => if a' = a then euc2ProdToEuc4 '' (Metric.closedBall x₀ (δ_x h) ×ˢ ClosedD2) else ∅
      | Sum.inr _ => ∅
    have hShitB_cpt : IsCompact S_hitBalls := isCompact_iUnion fun h => by
      cases htag : tag h with
      | inl ax =>
        rcases ax with ⟨a', x₀⟩; dsimp only; split_ifs
        · exact ((isCompact_closedBall x₀ (δ_x h)).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
        · exact isCompact_empty
      | inr _ => exact isCompact_empty
    obtain ⟨r_hb, hrhb0, hrhb_sub⟩ := hShitB_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom hKtorA_cl.isOpen_compl)
      (by rintro _ hm; rcases Set.mem_iUnion.mp hm with ⟨h, hh⟩
          cases htag : tag h with
          | inr _ => rw [htag] at hh; exact hh.elim
          | inl ax =>
            rcases ax with ⟨a', x₀⟩
            rw [htag] at hh; dsimp only at hh; split_ifs at hh with hae
            · subst hae; rcases hh with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
              obtain ⟨hcb_sub, _, _, _⟩ := htag ▸ hTagProps h
              have hu_int : u ∈ interior (A_base a') := hcb_sub hu
              have huA := interior_subset hu_int
              refine ⟨(st a').base_subset_dom (hAfull_eq a' ▸ ⟨(u, v), ⟨hAbase_sub_full a' huA, hv⟩, rfl⟩), ?_⟩
              intro hmt; rcases Set.mem_iUnion.mp hmt with ⟨j₂, hj₂⟩
              have hsm : (st a').baseMap (euc2ProdToEuc4 (u, v)) ∈
                  (st a').baseMap '' (handleToEuc4 '' punctureSeam (st a').toThickened.genus j₂) := by
                rw [← (st a').base_inter_torus j₂]
                exact ⟨⟨_, hAfull_eq a' ▸ ⟨(u, v), ⟨hAbase_sub_full a' huA, hv⟩, rfl⟩, rfl⟩, hj₂⟩
              rcases hsm with ⟨_, ⟨p, hps, rfl⟩, hpe⟩
              have hze := (st a').injOn_base
                ⟨p, punctureSeam_subset_puncturedDiscBase (st a').genus_pos j₂ hps, rfl⟩
                (hAfull_eq a' ▸ ⟨(u, v), ⟨hAbase_sub_full a' huA, hv⟩, rfl⟩) hpe
              have hue : (p.1 : Euc 2) = u := by
                simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hze
              have hps' : ‖u - punctureCenter (st a').toThickened.genus j₂‖ =
                  punctureRadius (st a').toThickened.genus := by rw [← hue]; exact hps
              obtain ⟨δ_o, hδo0, hδo⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
              have hne : u - punctureCenter (st a').toThickened.genus j₂ ≠ 0 :=
                norm_pos_iff.mp (by rw [hps']; exact punctureRadius_pos (st a').genus_pos)
              let t := min (δ_o / 2) (punctureRadius (st a').toThickened.genus / 2)
              have ht0 : 0 < t := lt_min (half_pos hδo0) (half_pos (punctureRadius_pos (st a').genus_pos))
              let u' := u - (t / punctureRadius (st a').toThickened.genus) • (u - punctureCenter (st a').toThickened.genus j₂)
              have hu'A : u' ∈ A_base a' := interior_subset (hδo (by
                rw [Metric.mem_ball, dist_eq_norm, show u' - u = -((t / punctureRadius (st a').toThickened.genus) •
                    (u - punctureCenter (st a').toThickened.genus j₂)) by dsimp only [u']; abel,
                  norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg ht0.le (punctureRadius_pos (st a').genus_pos).le), hps',
                  div_mul_cancel₀ _ (punctureRadius_pos (st a').genus_pos).ne']
                linarith [min_le_left (δ_o / 2) (punctureRadius (st a').toThickened.genus / 2)]))
              have hd' : ‖u' - punctureCenter (st a').toThickened.genus j₂‖ =
                  punctureRadius (st a').toThickened.genus - t := by
                have : u' - punctureCenter (st a').toThickened.genus j₂ =
                    (1 - t / punctureRadius (st a').toThickened.genus) • (u - punctureCenter (st a').toThickened.genus j₂) := by
                  dsimp only [u']; module
                have hnn : 0 ≤ 1 - t / punctureRadius (st a').toThickened.genus := by
                  rw [sub_nonneg, div_le_one (punctureRadius_pos (st a').genus_pos)]
                  linarith [min_le_right (δ_o / 2) (punctureRadius (st a').toThickened.genus / 2)]
                rw [this, norm_smul, Real.norm_of_nonneg hnn, hps', sub_mul, one_mul,
                  div_mul_cancel₀ _ (punctureRadius_pos (st a').genus_pos).ne']
              linarith [hu'A.2 j₂]
            · exact hh.elim)
    let δ_u : ℝ := min (r_inj / 4) (min (r_col / 4) (r_tc / 4))
    let ε_b : ℝ := min (r_inj / 8) (min (r_col / 8) (min (r_tc / 8) (min (r_bg / 4) (r_hb / 4))))
    have hδu0 : 0 < δ_u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hεb0 : 0 < ε_b := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
    have hcth_dist : ∀ u ∈ Metric.cthickening δ_u (A_base a), ∃ u₀ ∈ A_base a, dist u u₀ ≤ δ_u := fun u hu => by
      obtain ⟨u₀, hu₀, heq⟩ := (hAbase_cpt a).exists_infDist_eq_dist (hAbase_ne a) u
      exact ⟨u₀, hu₀, heq ▸ ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)⟩
    have hdu_euc : ∀ (u u₀ v : Euc 2), dist u u₀ ≤ δ_u → dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u₀, v)) ≤ δ_u := fun u u₀ v hd => by
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u₀, v) = euc2ProdToEuc4 (u - u₀, 0) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
      have hsq : ‖euc2ProdToEuc4 (u - u₀, 0)‖ ^ 2 = ‖u - u₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have : ‖u - u₀‖ ≤ δ_u := by simpa [dist_eq_norm] using hd
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u₀, 0)), norm_nonneg (u - u₀)]
    have hNf_in : ∀ z ∈ euc2ProdToEuc4 '' (Metric.cthickening δ_u (A_base a) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)),
        z ∈ U_col ∧ z ∈ Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      obtain ⟨u₀, hu₀, huu⟩ := hcth_dist u hu
      obtain ⟨v₀, hv₀, _, hvv⟩ := bdyV2_euc2Prod_norm_v_dist u₀ v hεb0 (mem_closedBall_zero_iff.mp hv)
      have hdt := (dist_triangle _ (euc2ProdToEuc4 (u₀, v)) _).trans (add_le_add (hdu_euc u u₀ v huu) hvv)
      have h1 : δ_u ≤ r_col / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ_u ≤ r_inj / 4 := min_le_left _ _
      have h3 : ε_b ≤ r_col / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have h4 : ε_b ≤ r_inj / 8 := min_le_left _ _
      exact ⟨hrcol_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u₀, v₀), ⟨hu₀, hv₀⟩, rfl⟩, hdt.trans_lt (by linarith)⟩),
        Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq a ▸ ⟨(u₀, v₀), ⟨hAbase_sub_full a hu₀, hv₀⟩, rfl⟩, hdt.trans_lt (by linarith)⟩⟩
    have hBig_in_rinj : euc2ProdToEuc4 '' ((A_full a ∪ Metric.cthickening δ_u (A_base a)) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)) ⊆
        Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu | hu, hv⟩, rfl⟩
      · obtain ⟨v₀, hv₀, _, hvv⟩ := bdyV2_euc2Prod_norm_v_dist u v hεb0 (mem_closedBall_zero_iff.mp hv)
        exact Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq a ▸ ⟨(u, v₀), ⟨hu, hv₀⟩, rfl⟩,
          hvv.trans_lt (by linarith [min_le_left (r_inj / 8) (min (r_col / 8) (min (r_tc / 8) (min (r_bg / 4) (r_hb / 4))))])⟩
      · exact (hNf_in _ ⟨(u, v), ⟨hu, hv⟩, rfl⟩).2
    have hNf_sub_big : euc2ProdToEuc4 '' (Metric.cthickening δ_u (A_base a) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)) ⊆
        euc2ProdToEuc4 '' ((A_full a ∪ Metric.cthickening δ_u (A_base a)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, hv⟩, rfl⟩
    obtain ⟨P_b, hPb_out, hPb_push, hPb_box, hPb_clr⟩ := r2b_chart_radial_pushout_box
      (st a).isOpen_baseOpenDom (st a).contMDiffOn_baseMap (st a).bij_fderiv_baseMap
      (hAbase_cpt a) (hAbase_ne a) hδu0 hrlob0 (by linarith) hεb0
      (hNf_sub_big.trans (hBig_in_rinj.trans hrinj_dom)) ((hrinj.mono hBig_in_rinj).mono hNf_sub_big)
    refine ⟨r_lo_b, δ_u, ε_b, P_b, hrlob0, hrlob_half, hδu0, hεb0, hBig_in_rinj.trans hrinj_dom, hrinj.mono hBig_in_rinj,
      fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hNf_in z hz).1.2.1.1,
      fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hNf_in z hz).1.2.1.2,
      Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hK => (hNf_in z hz).1.2.2 (hEq ▸ hK),
      Set.disjoint_left.mpr fun _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩, hEq⟩ htc => ?_,
      Set.disjoint_left.mpr fun y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩ => ?_,
      hno_lo, fun h x₀ htag => Set.disjoint_left.mpr fun _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩ hmt => ?_,
      hPb_out, hPb_push, hPb_box, hPb_clr⟩
    · obtain ⟨u₀, hu₀, huu⟩ := hcth_dist u hu
      obtain ⟨v₀, hv₀, hv₀n, hvv⟩ := bdyV2_euc2Prod_norm_v_dist u₀ v hεb0 hv2
      have hv₀_ge : r_lo_b / 2 ≤ ‖v₀‖ := by rw [hv₀n]; exact le_min hv1 (by linarith)
      have hdt := (dist_triangle _ (euc2ProdToEuc4 (u₀, v)) _).trans (add_le_add (hdu_euc u u₀ v huu) hvv)
      have hδ_tc : δ_u ≤ r_tc / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hε_tc : ε_b ≤ r_tc / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (hrtc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u₀, v₀), ⟨hu₀, hv₀_ge, mem_closedBall_zero_iff.mp hv₀⟩, rfl⟩,
        hdt.trans_lt (by linarith)⟩)).2 (hEq ▸ htc)
    · obtain ⟨v₀, hv₀, _, hvv⟩ := bdyV2_euc2Prod_norm_v_dist u v hεb0 (mem_closedBall_zero_iff.mp hv)
      have hε_bg : ε_b ≤ r_bg / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      exact (hrbg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v₀), ⟨hu, hv₀⟩, rfl⟩, hvv.trans_lt (by linarith)⟩)).2 (hEq ▸ hy)
    · obtain ⟨v₀, hv₀, _, hvv⟩ := bdyV2_euc2Prod_norm_v_dist u v hεb0 (mem_closedBall_zero_iff.mp hv)
      have hε_hb : ε_b ≤ r_hb / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hmem_S : euc2ProdToEuc4 (u, v₀) ∈ S_hitBalls :=
        Set.mem_iUnion.mpr ⟨h, by rw [htag]; simp only [↓reduceIte]; exact ⟨(u, v₀), ⟨hu, hv₀⟩, rfl⟩⟩
      exact (hrhb_sub (Metric.mem_thickening_iff.mpr ⟨_, hmem_S, hvv.trans_lt (by linarith)⟩)).2 (hEq ▸ hmt)
  choose r_lo_b δ_u ε_b P_b hrlob0 hrlob_half hδu0 hεb0 hBig_dom hBig_inj hNf_sh hNf_dst hNf_av
    hBbox_torCore hf1_bg hno_lo_b hHb_disj_tor hPb_out hPb_push hPb_box hPb_clr using hBasePush_ex
  let B_box_a (a : Fin N) : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening (δ_u a) (A_base a) ×ˢ {v : Euc 2 | r_lo_b a / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_b a})
  have hBbox_sub_Nf : ∀ a, B_box_a a ⊆ euc2ProdToEuc4 ''
      (Metric.cthickening (δ_u a) (A_base a) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b a)) := fun a => by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  let S_base (a : Fin N) : Set M := (st a).baseMap '' B_box_a a
  have hSbase_pw : Pairwise fun a c_a : Fin N => Disjoint (S_base a) (S_base c_a) := fun a c_a hne =>
    (hdst_pw hne).mono ((Set.image_mono (hBbox_sub_Nf a)).trans (hNf_dst a))
      ((Set.image_mono (hBbox_sub_Nf c_a)).trans (hNf_dst c_a))
  obtain ⟨P_base_all, hPball_out, hPball_in⟩ := bdyV2_compose_disj_maps P_b S_base hPb_out
    (fun a _ ⟨z, hz, hEq⟩ => by
      obtain ⟨t, _, htz, hPz⟩ := hPb_box a z hz
      rw [← hEq, hPz]; exact ⟨_, htz, rfl⟩)
    hSbase_pw
  let f₂ : Euc 2 → M := fun q => P_base_all (f₁ q)
  have hf₂_cont : ContinuousOn f₂ parabLens2D := P_base_all.continuous.comp_continuousOn hf₁_cont
  have hf₂_img_cases : ∀ q : Euc 2, f₂ q = f₁ q ∨ ∃ a : Fin N, f₁ q ∈ S_base a ∧ f₂ q ∈ S_base a := fun q => by
    by_cases h : ∃ a : Fin N, f₁ q ∈ S_base a
    · rcases h with ⟨a, ha⟩
      refine Or.inr ⟨a, ha, ?_⟩
      dsimp only [f₂]; rw [hPball_in a _ ha]
      rcases ha with ⟨z, hz, hEq⟩; obtain ⟨_, _, htz, hPz⟩ := hPb_box a z hz
      rw [← hEq, hPz]; exact ⟨_, htz, rfl⟩
    · push Not at h; exact Or.inl (hPball_out _ h)
  have hf₂_bdry : ∀ q ∈ parabLensBdry2D, f₂ q = Φ_col (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) := fun q hq => by
    rw [← hf₁_bdry q hq]; exact hPball_out (f₁ q) fun a hm =>
      Set.disjoint_left.mp (hNf_av a) (Set.image_mono (hBbox_sub_Nf a) hm) (Or.inl (Or.inr ⟨q, hq, rfl⟩))
  have hf₂_disj_keep_bB : Disjoint (f₂ '' parabLens2D) (K_keep ∪ K_bB) :=
    Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hk => by
      rw [← hEq] at hk; rcases hf₂_img_cases q with hsame | ⟨a, _, ha⟩
      · rw [hsame] at hk; exact Set.disjoint_left.mp (hW_disj_keep.mono_left hf₁_img_sub) ⟨q, hq, rfl⟩ hk
      · exact Set.disjoint_left.mp (hNf_av a) (Set.image_mono (hBbox_sub_Nf a) ha) (Or.inl (Or.inl (Or.inl hk)))
  have hf₂_shell : ∀ q ∈ parabLens2D, f₂ q ∈ U_sh := fun q hq => by
    rcases hf₂_img_cases q with hsame | ⟨a, _, ha⟩
    · rw [hsame]; exact hW_sh _ (hψsymm_lens q hq)
    · exact hNf_sh a (Set.image_mono (hBbox_sub_Nf a) ha)
  have hf₂_MB_iff : ∀ q ∈ parabLens2D, f₂ q ∈ K_MB_near ↔ f₁ q ∈ K_MB_near := fun q _ => by
    rcases hf₂_img_cases q with hsame | ⟨a, ha1, ha2⟩
    · rw [hsame]
    · constructor
      · intro hm; exact (Set.disjoint_left.mp (hNf_av a) (Set.image_mono (hBbox_sub_Nf a) ha2) (Or.inl (Or.inl (Or.inr hm)))).elim
      · intro hm; exact (Set.disjoint_left.mp (hNf_av a) (Set.image_mono (hBbox_sub_Nf a) ha1) (Or.inl (Or.inl (Or.inr hm)))).elim
  have hf₂_Krem_disj_base : ∀ a : Fin N, Disjoint (f₂ '' K_rem) (K_base a) := fun a =>
    Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hkb => by
      rw [← hEq] at hkb
      have hkb_f : f₂ q ∈ (st a).baseMap '' (euc2ProdToEuc4 '' (A_full a ×ˢ ClosedD2)) := by rwa [hAfull_eq a]
      rcases hkb_f with ⟨_, ⟨⟨u₀, v₀⟩, ⟨hu₀F, hv₀⟩, rfl⟩, hpe⟩
      have hSub_big : ∀ (u v : Euc 2), u ∈ A_full a → v ∈ ClosedD2 →
          euc2ProdToEuc4 (u, v) ∈ euc2ProdToEuc4 '' ((A_full a ∪ Metric.cthickening (δ_u a) (A_base a)) ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b a)) := fun u v hu hv =>
        ⟨(u, v), ⟨Or.inl hu, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv, hεb0 a])⟩, rfl⟩
      by_cases hS : ∃ a' : Fin N, f₁ q ∈ S_base a'
      · rcases hS with ⟨a', ha'⟩
        by_cases haa : a' = a
        · subst haa
          have hfeq : f₂ q = P_b a' (f₁ q) := hPball_in a' _ ha'
          rw [hfeq] at hpe
          by_cases hu₀A : u₀ ∈ A_base a'
          · exact hPb_clr a' (f₁ q) (hno_lo_b a' _ ⟨q, hq, rfl⟩) ⟨_, ⟨(u₀, v₀), ⟨hu₀A, hv₀⟩, rfl⟩, hpe⟩
          · have hu₀G : u₀ ∈ B_guard a' := hRim_guard a' ⟨hu₀F, hu₀A⟩
            rcases ha' with ⟨z, hz, hfz⟩
            obtain ⟨t, _, htz, hPz⟩ := hPb_box a' z hz
            have hze := hBig_inj a' (by
              rcases htz with ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, htz_eq⟩
              rw [← htz_eq]
              exact ⟨(u, v), ⟨Or.inr hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩)
              (hSub_big u₀ v₀ hu₀F hv₀) (hPz.symm.trans ((congrArg (P_b a') hfz).trans hpe.symm))
            have hue : (euc4ToEuc2Prod z).1 = u₀ := by
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hze
            rcases hz with ⟨⟨u, v⟩, ⟨_, _, hv2⟩, rfl⟩
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hue; subst hue
            exact Set.disjoint_left.mp (hf1_bg a') ⟨q, hq.1, rfl⟩
              ⟨_, ⟨(u, v), ⟨hu₀G, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩, hfz⟩
        · have hf2_in : f₂ q ∈ S_base a' := by
            dsimp only [f₂]; rw [hPball_in a' _ ha']
            rcases ha' with ⟨z, hz, hfz⟩; obtain ⟨_, _, htz, hPz⟩ := hPb_box a' z hz
            rw [← hfz, hPz]; exact ⟨_, htz, rfl⟩
          exact Set.disjoint_left.mp (hdst_pw haa) (hNf_dst a' (Set.image_mono (hBbox_sub_Nf a') hf2_in))
            (Metric.self_subset_thickening hdst0 _ (hKbase_sub_st a hkb))
      · push Not at hS
        have hfeq : f₂ q = f₁ q := hPball_out _ hS
        rw [hfeq] at hpe
        by_cases hu₀A : u₀ ∈ A_base a
        · have hp_same : P_b a (f₁ q) = f₁ q := hPb_out a _ (hS a)
          exact hPb_clr a (f₁ q) (hno_lo_b a _ ⟨q, hq, rfl⟩) ⟨_, ⟨(u₀, v₀), ⟨hu₀A, hv₀⟩, rfl⟩, hpe.trans hp_same.symm⟩
        · exact Set.disjoint_left.mp (hf1_bg a) ⟨q, hq.1, rfl⟩
            ⟨_, ⟨(u₀, v₀), ⟨hRim_guard a ⟨hu₀F, hu₀A⟩,
              mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv₀, hεb0 a])⟩, rfl⟩, hpe⟩
  have hf₂_Krem_disj_torCore : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus),
      Disjoint (f₂ '' K_rem) ((st a).torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)) :=
    fun a j₂ => Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ htc => by
      rw [← hEq] at htc
      rcases hf₂_img_cases q with hsame | ⟨a', _, ha'⟩
      · rw [hsame] at htc; rcases htc with ⟨_, ⟨⟨θ, φ⟩, hQ, rfl⟩, hfeq⟩
        have hmemP : ψ.toEquiv.symm q ∈ P_hits_tor a j₂ := ⟨hψsymm_lens q hq.1, θ, φ, hQ, hfeq.symm⟩
        let h : Fin M_hits := eH.symm ⟨ψ.toEquiv.symm q, hPhits_fin.mem_toFinset.mpr
          (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨j₂, hmemP⟩⟩))⟩
        have hqh_eq : q_h h = q := by dsimp only [q_h, p_orig, h]; simp
        exact hq.2 (Set.mem_iUnion.mpr ⟨h, hqh_eq ▸ ⟨by simp [hrsq0 h], by simp [hrsq0 h]⟩⟩)
      · by_cases haa : a' = a
        · subst haa; exact Set.disjoint_left.mp (hBbox_torCore a') ha' (Set.mem_iUnion.mpr ⟨j₂, htc⟩)
        · rcases htc with ⟨_, ⟨⟨θ, φ⟩, hQ, rfl⟩, hfeq⟩
          have hmt : f₂ q ∈ (st a).toThickened.thickening := by
            rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
              ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hQ, trivial⟩, rfl⟩, hfeq⟩)
          exact Set.disjoint_left.mp (hdst_pw haa) (hNf_dst a' (Set.image_mono (hBbox_sub_Nf a') ha'))
            (Metric.self_subset_thickening hdst0 _ hmt)
  have hf₂_baseHit_bdry : ∀ (h : Fin M_hits) (a : Fin N) (x₀ : Euc 2), tag h = Sum.inl ⟨a, x₀⟩ →
      ∀ u ∈ r2bUnitSqBdry,
        f₂ (q_h h + r_sq h • u) =
          (st a).baseMap (euc2ProdToEuc4 (fa h (r_sq h • u), (1 + ε_b a) • (r2bProjS1 (fb h (r_sq h • u))).1)) := by
    intro h a x₀ htag u hu
    have hu_sq := r2bUnitSqBdry_subset hu
    have hu_ne : u ≠ 0 := by intro h0; subst h0; simp [r2bUnitSqBdry] at hu
    obtain ⟨hcb_sub, hPull_b, _, _⟩ := htag ▸ hTagProps h
    obtain ⟨hfa_b, hfeq⟩ := hPull_b u hu_sq
    have hfa_A : fa h (r_sq h • u) ∈ A_base a := interior_subset (hcb_sub (Metric.ball_subset_closedBall hfa_b))
    have hfb_ne0 : fb h (r_sq h • u) ≠ 0 := hfb_ne h u hu_sq hu_ne
    have hfb_ge : r_lo_b a ≤ ‖fb h (r_sq h • u)‖ := by
      by_contra hlt; push Not at hlt
      exact hno_lo_b a _ ⟨q_h h + r_sq h • u, hBdrySq_sub_Krem h u hu, rfl⟩
        ⟨_, ⟨(fa h (r_sq h • u), fb h (r_sq h • u)), ⟨hfa_A, hlt⟩, rfl⟩, hfeq.symm⟩
    have hfb_le1 : ‖fb h (r_sq h • u)‖ ≤ 1 + ε_b a := by linarith [hfb_le h u hu_sq, hεb0 a]
    have hmem_Sb : f₁ (q_h h + r_sq h • u) ∈ S_base a :=
      ⟨_, ⟨(fa h (r_sq h • u), fb h (r_sq h • u)), ⟨Metric.self_subset_cthickening _ hfa_A,
        by linarith [hrlob0 a], by linarith [hfb_le h u hu_sq, hεb0 a]⟩, rfl⟩, hfeq.symm⟩
    dsimp only [f₂]; rw [hPball_in a _ hmem_Sb, hfeq, hPb_push a _ hfa_A _ hfb_ge hfb_le1]
    congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    have hproj : (r2bProjS1 (fb h (r_sq h • u)) : Euc 2) = ‖fb h (r_sq h • u)‖⁻¹ • fb h (r_sq h • u) := by
      unfold r2bProjS1; split_ifs with h0; exact (hfb_ne0 h0).elim; rfl
    rw [hproj, smul_smul, div_eq_mul_inv]
  have hf₂_torHit_eq : ∀ (h : Fin M_hits) (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      tag h = Sum.inr ⟨a, j₂, θ₀, φ₀⟩ → ∀ q ∈ r2bClosedSq (q_h h) (r_sq h), f₂ q = f₁ q := fun h a j₂ θ₀ φ₀ htag q hq =>
    hPball_out (f₁ q) fun a' hm => Set.disjoint_left.mp (hNf_av a') (Set.image_mono (hBbox_sub_Nf a') hm)
      (Or.inr (Set.mem_iUnion.mpr ⟨h, by rw [htag]; exact ⟨q, hq, rfl⟩⟩))
  -- Step 6: Construct pairwise-disjoint torus push-outs `P_tor k` (`k : Fin M_tor`) and `f₃ := P_tor_all ∘ f₂`!
  let M_tor : ℕ := Fintype.card TorIdx
  let T_set (k : Fin M_tor) : Set M := (st (eC.symm k).1).torusMap (eC.symm k).2 '' modelPuncturedTorus4D
  have hTset_cpt : ∀ k : Fin M_tor, IsCompact (T_set k) := fun k =>
    s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((st (eC.symm k).1).contMDiffOn_torusMap (eC.symm k).2).continuousOn.mono ((st (eC.symm k).1).torus_subset_dom (eC.symm k).2))
  have hTset_pw : Pairwise fun k₁ k₂ : Fin M_tor => Disjoint (T_set k₁) (T_set k₂) := fun k₁ k₂ hne => by
    rcases h1 : eC.symm k₁ with ⟨a₁, j₁⟩
    rcases h2 : eC.symm k₂ with ⟨a₂, j₂⟩
    have hne' : (⟨a₁, j₁⟩ : TorIdx) ≠ ⟨a₂, j₂⟩ := fun h => hne (eC.symm.injective (h1.trans (h.trans h2.symm)))
    dsimp only [T_set]; rw [h1, h2]
    by_cases ha : a₁ = a₂
    · subst ha
      have hj : j₁ ≠ j₂ := fun h => hne' (congrArg (Sigma.mk a₁) h)
      exact (st a₁).torus_pw_disjoint hj
    · exact (hSt_pw ha).mono
        (fun y hy => by rw [(st a₁).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₁, hy⟩))
        (fun y hy => by rw [(st a₂).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩))
  obtain ⟨d_tor, hdtor0, hdtor_pw⟩ := bdyV2_finite_compact_pairwise_sep hTset_cpt hTset_pw
  have hf2Krem_cpt : IsCompact (f₂ '' K_rem) := hKrem_cpt.image_of_continuousOn (hf₂_cont.mono Set.sdiff_subset)
  let K_base_all : Set M := ⋃ a : Fin N, K_base a
  have hKbaseAll_cl : IsClosed K_base_all := isClosed_iUnion_of_finite fun a => (hKbase_cpt a).isClosed
  let K_baseHitShell : Set M := ⋃ h : Fin M_hits, match tag h with
    | Sum.inl ⟨a, x₀⟩ => (st a).baseMap '' (euc2ProdToEuc4 ''
        (Metric.closedBall x₀ (δ_x h) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b a)))
    | Sum.inr _ => ∅
  have hKbaseHitShell_cl : IsClosed K_baseHitShell := isClosed_iUnion_of_finite fun h => by
    cases htag : tag h with
    | inr _ => exact isClosed_empty
    | inl ax =>
      obtain ⟨hcb_sub, _, _, _⟩ := htag ▸ hTagProps h
      exact (((isCompact_closedBall ax.2 (δ_x h)).prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_b ax.1))).image
        euc2ProdToEuc4CLM.continuous |>.image_of_continuousOn ((st ax.1).contMDiffOn_baseMap.continuousOn.mono fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, hpe⟩ =>
          hBig_dom ax.1 ⟨(u, v), ⟨Or.inl (hAbase_sub_full ax.1 (interior_subset (hcb_sub hu))), hv⟩, hpe⟩)).isClosed
  have hTorPush_ex : ∀ k : Fin M_tor,
      let a := (eC.symm k).1
      let j₂ := (eC.symm k).2
      ∃ (η_Q r_lo_t ε_t : ℝ) (P_t : C(M, M)),
        0 < η_Q ∧ 0 < r_lo_t ∧ r_lo_t < 1 / 2 ∧ 0 < ε_t ∧ ε_t < 1 / 2 ∧
        let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
        let S_half : Set (BoundaryS1 × BoundaryS1) :=
          {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
        let B_tor : Set Euc4 := mkT '' (S_half ×ˢ {v : Euc 2 | r_lo_t / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_t})
        let N_trim : Set Euc4 := mkT '' (S_half ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t))
        (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)) ⊆ (st a).torusOpenDom j₂) ∧
        Set.InjOn ((st a).torusMap j₂) (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t))) ∧
        ((st a).torusMap j₂ '' N_trim ⊆ U_sh) ∧
        ((st a).torusMap j₂ '' N_trim ⊆ Metric.thickening d_tor (T_set k)) ∧
        Disjoint ((st a).torusMap j₂ '' N_trim)
          (K_keep ∪ K_bB ∪ K_MB_near ∪ f₁ '' parabLensBdry2D ∪ K_base_all ∪ K_baseHitShell) ∧
        (∀ h : Fin M_hits, ∀ a' j₂' θ₀ φ₀, tag h = Sum.inr ⟨a', j₂', θ₀, φ₀⟩ →
          (⟨a', j₂'⟩ : TorIdx) = ⟨a, j₂⟩ →
            ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x h),
              1 / 16 + η_Q ≤ ‖(s32cRotS1 (u 0) θ₀).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ₀).1 - torusBaseE0‖ ^ 2) ∧
        (∀ h : Fin M_hits, ∀ a' j₂' θ₀ φ₀, tag h = Sum.inr ⟨a', j₂', θ₀, φ₀⟩ →
          (⟨a', j₂'⟩ : TorIdx) ≠ ⟨a, j₂⟩ →
            Disjoint ((st a).torusMap j₂ '' N_trim) (f₁ '' r2bClosedSq (q_h h) (r_sq h))) ∧
        (∀ y ∈ f₂ '' K_rem, ∀ (θ φ : BoundaryS1) (v : ClosedD2),
          (‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q ∨ ‖v.1‖ < r_lo_t) →
          (θ, φ) ∈ torusPunctured2D → y ≠ (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1)) ∧
        (∀ x ∉ (st a).torusMap j₂ '' B_tor, P_t x = x) ∧
        (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
          ∀ v : Euc 2, r_lo_t ≤ ‖v‖ → ‖v‖ ≤ 1 + ε_t →
            P_t ((st a).torusMap j₂ (torusThickMap θ.1 φ.1 v)) =
              (st a).torusMap j₂ (torusThickMap θ.1 φ.1 (((1 + ε_t) / ‖v‖) • v))) ∧
        (∀ z ∈ B_tor, z ∈ r2bTorusUnpackDom ∧ ∃ t : ℝ, 1 ≤ t ∧
          torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (t • r2bTorusUnpackV z) ∈ B_tor ∧
          P_t ((st a).torusMap j₂ z) = (st a).torusMap j₂
            (torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (t • r2bTorusUnpackV z))) ∧
        (∀ x : M, (∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
          (‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q ∨ ‖v.1‖ < r_lo_t) →
          (θ, φ) ∈ torusPunctured2D → x ≠ (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1)) →
          P_t x ∉ T_set k) := by
    intro k
    let a := (eC.symm k).1
    let j₂ := (eC.symm k).2
    let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
    -- 1. Choose `η_Q > 0` below BOTH `f₂ '' K_rem` on `T_set k` AND every `torus`-hit `η_h` of `(a, j₂)`!
    have hη_Krem : ∃ η₁ > 0, ∀ y ∈ f₂ '' K_rem, ∀ (θ φ : BoundaryS1) (v : ClosedD2),
        (θ, φ) ∈ torusPunctured2D → ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η₁ →
        y ≠ (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1) := by
      let Q_fn : (BoundaryS1 × BoundaryS1) × ClosedD2 → ℝ := fun p =>
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2
      have hQ_c : Continuous Q_fn :=
        ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))
      let hm : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
      have hm_c : Continuous hm := s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      let S_h : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
        {p | p.1 ∈ torusPunctured2D ∧ (st a).torusMap j₂ (hm p) ∈ f₂ '' K_rem}
      have hSh_cpt : IsCompact S_h := by
        have hP_cpt : IsCompact (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) := v0_isCompact_torusPunctured2D.prod isCompact_univ
        have hSeq : S_h = (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) ∩ (fun p => (st a).torusMap j₂ (hm p)) ⁻¹' (f₂ '' K_rem) := by
          ext p; simp [S_h]
        rw [hSeq]
        exact hP_cpt.of_isClosed_subset
          ((((st a).contMDiffOn_torusMap j₂).continuousOn.comp hm_c.continuousOn (by
          exact fun p hp =>
            (st a).torus_subset_dom j₂ ⟨p, ⟨hp.1, trivial⟩, rfl⟩)).preimage_isClosed_of_isClosed hP_cpt.isClosed hf2Krem_cpt.isClosed)
          (fun _ h => h.1)
      by_cases hne : S_h.Nonempty
      · obtain ⟨pm, hpm, hmin⟩ := hSh_cpt.exists_isMinOn hne hQ_c.continuousOn
        have hgt : 1 / 16 < Q_fn pm := lt_of_le_of_ne hpm.1 fun heq =>
          Set.disjoint_left.mp (hf₂_Krem_disj_base a) hpm.2 (bdyV2_torus_seam_in_base (st a) j₂ pm.1 pm.2 heq.symm)
        refine ⟨(Q_fn pm - 1 / 16) / 2, by linarith, fun y hy θ φ v hQ hlt hEq => ?_⟩
        have hmem : ((θ, φ), v) ∈ S_h := ⟨hQ, hEq ▸ hy⟩
        linarith [show Q_fn pm ≤ Q_fn ((θ, φ), v) from hmin hmem]
      · exact ⟨1 / 16, by norm_num, fun y hy θ φ v hQ _ hEq => hne ⟨((θ, φ), v), hQ, hEq ▸ hy⟩⟩
    obtain ⟨η₁, hη₁0, hη₁⟩ := hη_Krem
    have hη_hit_ex : ∀ h : Fin M_hits, ∃ η_h > 0, ∀ a' j₂' θ₀ φ₀, tag h = Sum.inr ⟨a', j₂', θ₀, φ₀⟩ →
        (⟨a', j₂'⟩ : TorIdx) = ⟨a, j₂⟩ →
        ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x h),
          1 / 16 + η_h ≤ ‖(s32cRotS1 (u 0) θ₀).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ₀).1 - torusBaseE0‖ ^ 2 := fun h => by
      cases htag : tag h with
      | inl _ => exact ⟨1, zero_lt_one, fun _ _ _ _ he => by cases he⟩
      | inr ajt =>
        obtain ⟨⟨η_h, hηh0, hQ_cb⟩, _, _, _⟩ := htag ▸ hTagProps h
        refine ⟨η_h, hηh0, fun a' j₂' θ₀ φ₀ he _ u hu => ?_⟩
        injection he with h1; rcases ajt with ⟨a₁, j₁, θ₁, φ₁⟩
        injection h1 with ha1 hrest; subst ha1; have hrest' := eq_of_heq hrest
        injection hrest' with hj1 htp; subst hj1
        injection htp with hθ1 hφ1; subst hθ1; subst hφ1
        exact hQ_cb u hu
    choose η_hit hηhit0 hηhit using hη_hit_ex
    let S_η : Finset ℝ := insert η₁ (Finset.univ.image η_hit)
    let η_Q : ℝ := S_η.min' (Finset.insert_nonempty _ _)
    have hηQ0 : 0 < η_Q := by
      dsimp only [η_Q]; rw [Finset.lt_min'_iff]; rintro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hη₁0
      · rcases Finset.mem_image.mp hv' with ⟨h, _, rfl⟩; exact hηhit0 h
    have hηQ_le1 : η_Q ≤ η₁ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hηQ_leh : ∀ h, η_Q ≤ η_hit h := fun h =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem η_hit (Finset.mem_univ h)))
    -- 2. Choose `r_lo_t ∈ (0, 1/2)` below `f₂ '' K_rem` over `torusPunctured2D`!
    have hT0_cpt : IsCompact ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D) :=
      v0_isCompact_torusPunctured2D.image (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))
    obtain ⟨r_tl, hrtl0, hrtl_sub⟩ := hT0_cpt.exists_thickening_subset_open
      (((st a).contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage ((st a).isOpen_torusOpenDom j₂)
        hf2Krem_cpt.isClosed.isOpen_compl)
      (by rintro _ ⟨q, hq, rfl⟩
          exact ⟨(st a).torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩,
            fun hm => Set.disjoint_left.mp (hf₂_Krem_disj_torCore a j₂) hm ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩)
    let r_lo_t : ℝ := min (1 / 4 : ℝ) (r_tl / 2)
    have hrlot0 : 0 < r_lo_t := lt_min (by norm_num) (half_pos hrtl0)
    have hrlot_half : r_lo_t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hno_lo_t : ∀ y ∈ f₂ '' K_rem, ∀ (θ φ : BoundaryS1) (v : ClosedD2),
        (θ, φ) ∈ torusPunctured2D → ‖v.1‖ < r_lo_t → y ≠ (st a).torusMap j₂ (torusThickMap θ.1 φ.1 v.1) := by
      intro y hy θ φ v hQ hvlt hEq
      have hdist : dist (torusThickMap θ.1 φ.1 v.1) (torusThickMap θ.1 φ.1 0) < r_tl := by
        refine (s24c_euc2Prod_dist_le _ _ _ _).trans_lt ?_
        have h0 : dist ((1 + (1 / 4 : ℝ) * v.1 0) • θ.1) ((1 + (1 / 4 : ℝ) * (0 : Euc 2) 0) • θ.1) ≤ (1 / 4 : ℝ) * ‖v.1‖ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs]
          simp only [PiLp.zero_apply, mul_zero, add_zero, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0; nlinarith
        have h1 : dist ((1 + (1 / 4 : ℝ) * v.1 1) • φ.1) ((1 + (1 / 4 : ℝ) * (0 : Euc 2) 1) • φ.1) ≤ (1 / 4 : ℝ) * ‖v.1‖ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs]
          simp only [PiLp.zero_apply, mul_zero, add_zero, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1; nlinarith
        linarith [min_le_right (1 / 4 : ℝ) (r_tl / 2)]
      exact (hrtl_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(θ, φ), hQ, rfl⟩, hdist⟩)).2 (hEq ▸ hy)
    -- 3. Choose `ε_t ∈ (0, 1/2)` small enough for injectivity, `U_sh`, `d_tor`, and all avoidance!
    obtain ⟨r_G, hrG0, hrG_dom, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
      ((st a).isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D ((st a).torus_subset_dom j₂)
      ((st a).contMDiffOn_torusMap j₂) ((st a).bij_fderiv_torusMap j₂) ((st a).injOn_torus j₂)
    let K_otherT : Set M := ⋃ h : Fin M_hits, match tag h with
      | Sum.inl _ => ∅
      | Sum.inr ⟨a', j₂', _, _⟩ => if (⟨a', j₂'⟩ : TorIdx) = ⟨a, j₂⟩ then ∅ else f₁ '' r2bClosedSq (q_h h) (r_sq h)
    have hKotherT_cl : IsClosed K_otherT := isClosed_iUnion_of_finite fun h => by
      cases htag : tag h with
      | inl _ => exact isClosed_empty
      | inr ajt =>
        rcases ajt with ⟨a', j₂', θ₁, φ₁⟩; dsimp only; split_ifs
        · exact isClosed_empty
        · exact ((hClosedSq_cpt h).image_of_continuousOn
            (hf₁_cont.mono fun _ hq => parabLensInt2D_subset_parabLens2D (hSq_int h hq))).isClosed
    let K_av_tor : Set M := K_keep ∪ K_bB ∪ K_MB_near ∪ f₁ '' parabLensBdry2D ∪ K_base_all ∪ K_baseHitShell ∪ K_otherT
    have hKavT_cl : IsClosed K_av_tor :=
      (((((hKkeep_cl.union hKbB_cl).union hKMB_cl).union hKbdry1_cpt.isClosed).union hKbaseAll_cl).union hKbaseHitShell_cl).union hKotherT_cl
    let U_tc : Set Euc4 := (st a).torusOpenDom j₂ ∩ (st a).torusMap j₂ ⁻¹'
      (U_sh ∩ Metric.thickening d_tor (T_set k) ∩ K_av_torᶜ)
    have hUtc_open : IsOpen U_tc := ((st a).contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage
      ((st a).isOpen_torusOpenDom j₂) ((hUsh_open.inter Metric.isOpen_thickening).inter hKavT_cl.isOpen_compl)
    let S_half : Set (BoundaryS1 × BoundaryS1) :=
      {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
    have hShalf_cpt : IsCompact S_half := v0_isCompact_torusPunctured2D.of_isClosed_subset
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
      fun q h => show (1 / 16 : ℝ) ≤ _ by linarith [show 1 / 16 + η_Q / 2 ≤ _ from h]
    have hShalfD_cpt : IsCompact (mkT '' (S_half ×ˢ ClosedD2)) :=
      (hShalf_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image
        (s32c_torusThickMap_continuous.comp
          ((((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd))
    obtain ⟨r_tc, hrtc0, hrtc_sub⟩ := hShalfD_cpt.exists_thickening_subset_open hUtc_open (by
      rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      have hQgt : (1 / 16 : ℝ) < ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := by
        linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq]
      have hmod : torusThickMap q.1.1 q.2.1 v ∈ modelPuncturedTorus4D := ⟨(q, ⟨v, hv⟩), ⟨hQgt.le, trivial⟩, rfl⟩
      have hmT : (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 v) ∈ T_set k := ⟨_, hmod, rfl⟩
      have hth : (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 v) ∈ (st a).toThickened.thickening := by
        rw [(st a).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hmT⟩)
      have hnb : (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 v) ∉ Set.range (b a).map :=
        bdyV2_stage_torusPt_not_bdry' (st a) j₂ hmod
      refine ⟨(st a).torus_subset_dom j₂ hmod, ⟨⟨hSt_shell a _ hth, Metric.self_subset_thickening hdtor0 _ hmT⟩, ?_⟩⟩
      rintro ((((((hk | hkb) | hmb) | hbd) | hba) | hbh) | hot)
      · exact Set.disjoint_left.mp (hOpen_disj_keep a) ⟨hth, hnb⟩ hk
      · exact Set.disjoint_left.mp (hOpen_disj_bB a) ⟨hth, hnb⟩ hkb
      · exact Set.disjoint_left.mp (hSt_disj_MB a) hth hmb
      · rcases hbd with ⟨p, hp, hpe⟩; rw [hf₁_bdry p hp] at hpe
        exact Set.disjoint_left.mp (hΦ_disj_st a)
          ⟨_, Metric.self_subset_thickening hρc0 _ ⟨by simp, by simp, hp.1, hp.2⟩, rfl⟩ (hpe ▸ hth)
      · rcases Set.mem_iUnion.mp hba with ⟨a', ha'⟩
        by_cases haa : a' = a
        · subst haa; exact bdyV2_stage_torusPt_not_base (st a) j₂ hQgt ⟨v, hv⟩ ha'
        · exact Set.disjoint_left.mp (hSt_pw haa) (hKbase_sub_st a' ha') hth
      · rcases Set.mem_iUnion.mp hbh with ⟨h, hh⟩
        cases htag : tag h with
        | inr _ => rw [htag] at hh; exact hh.elim
        | inl ax =>
          rcases ax with ⟨a', x₀⟩
          rw [htag] at hh
          by_cases haa : a' = a
          · subst haa; exact Set.disjoint_left.mp (hHb_disj_tor a h x₀ htag) hh (Set.mem_iUnion.mpr ⟨j₂, hmT⟩)
          · obtain ⟨hcb_sub, _, _, _⟩ := htag ▸ hTagProps h
            rcases hh with ⟨_, ⟨⟨u, v'⟩, ⟨hu, hv'⟩, rfl⟩, hpe⟩
            have hmem_Nf : (st a').baseMap (euc2ProdToEuc4 (u, v')) ∈ (st a').baseMap '' (euc2ProdToEuc4 ''
                (Metric.cthickening (δ_u a') (A_base a') ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b a'))) :=
              ⟨_, ⟨(u, v'), ⟨Metric.self_subset_cthickening _ (interior_subset (hcb_sub hu)), hv'⟩, rfl⟩, rfl⟩
            exact Set.disjoint_left.mp (hdst_pw haa) (hNf_dst a' hmem_Nf)
              (Metric.self_subset_thickening hdst0 _ (hpe ▸ hth))
      · rcases Set.mem_iUnion.mp hot with ⟨h, hh⟩
        cases htag : tag h with
        | inl _ => rw [htag] at hh; exact hh.elim
        | inr ajt =>
          rcases ajt with ⟨a', j₂', θ₁, φ₁⟩
          rw [htag] at hh; dsimp only at hh; split_ifs at hh with hne_t
          · exact hh.elim
          · rcases hh with ⟨p, hp, hpe⟩
            obtain ⟨⟨η_h, hηh0, hQ_cb⟩, hPull_t, _, _⟩ := htag ▸ hTagProps h
            let up : Euc 2 := (r_sq h)⁻¹ • (p - q_h h)
            have hup : up ∈ r2bUnitSq := ⟨by
              change |(r_sq h)⁻¹ * (p 0 - (q_h h) 0)| ≤ 1
              rw [abs_mul, abs_of_pos (inv_pos.mpr (hrsq0 h)), inv_mul_le_iff₀ (hrsq0 h), mul_one]; exact hp.1, by
              change |(r_sq h)⁻¹ * (p 1 - (q_h h) 1)| ≤ 1
              rw [abs_mul, abs_of_pos (inv_pos.mpr (hrsq0 h)), inv_mul_le_iff₀ (hrsq0 h), mul_one]; exact hp.2⟩
            have hpeq : q_h h + r_sq h • up = p := by
              dsimp only [up]; rw [smul_smul, mul_inv_cancel₀ (hrsq0 h).ne', one_smul, add_sub_cancel]
            obtain ⟨hfa_b, hfeq⟩ := hPull_t up hup; rw [hpeq] at hfeq
            have hQ1 : (1 / 16 : ℝ) ≤ ‖(s32cRotS1 ((fa h (r_sq h • up)) 0) θ₁).1 - torusBaseE0‖ ^ 2 +
                ‖(s32cRotS1 ((fa h (r_sq h • up)) 1) φ₁).1 - torusBaseE0‖ ^ 2 := by
              linarith [hQ_cb _ (Metric.ball_subset_closedBall hfa_b)]
            have hmt' : f₁ p ∈ T_set (eC ⟨a', j₂'⟩) := by
              dsimp only [T_set]; rw [Equiv.symm_apply_apply, hfeq]
              exact ⟨_, ⟨((s32cRotS1 _ θ₁, s32cRotS1 _ φ₁),
                ⟨fb h (r_sq h • up), mem_closedBall_zero_iff.mpr ((hfb_le h up hup).trans (by norm_num))⟩), ⟨hQ1, trivial⟩, rfl⟩, rfl⟩
            have hkne : eC ⟨a', j₂'⟩ ≠ k := fun he => hne_t (by
              have := congrArg eC.symm he; rw [Equiv.symm_apply_apply] at this; exact this)
            exact Set.disjoint_left.mp (hTset_pw hkne) hmt' (hpe ▸ hmT))
    let ε_t : ℝ := min (1 / 4 : ℝ) (min (r_G / 4) (r_tc / 4))
    have hεt0 : 0 < ε_t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hεt1 : ε_t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hFull_in_rG : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)) ⊆
        Metric.thickening r_G modelPuncturedTorus4D := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      obtain ⟨v₀, hdv⟩ := bdyV2_torus_v_dist q v hεt0 (mem_closedBall_zero_iff.mp hv)
      exact Metric.mem_thickening_iff.mpr ⟨_, ⟨(q, v₀), ⟨hq, trivial⟩, rfl⟩,
        hdv.trans_lt (by linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_left (r_G / 4) (r_tc / 4))])⟩
    have hNt_in_tc : ∀ z ∈ mkT '' (S_half ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)), z ∈ U_tc := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      obtain ⟨v₀, hdv⟩ := bdyV2_torus_v_dist q v hεt0 (mem_closedBall_zero_iff.mp hv)
      exact hrtc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(q, v₀.1), ⟨hq, v₀.2⟩, rfl⟩,
        hdv.trans_lt (by linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_right (r_G / 4) (r_tc / 4))])⟩)
    obtain ⟨P_t, hPt_out, hPt_push, hPt_box, hPt_clr⟩ := r2b_torus_radial_pushout_box
      ((st a).isOpen_torusOpenDom j₂) ((st a).contMDiffOn_torusMap j₂) ((st a).bij_fderiv_torusMap j₂)
      hηQ0 hrlot0 (by linarith) hεt0 hεt1 (hFull_in_rG.trans hrG_dom) (hrG_inj.mono hFull_in_rG)
    refine ⟨η_Q, r_lo_t, ε_t, P_t, hηQ0, hrlot0, hrlot_half, hεt0, hεt1, hFull_in_rG.trans hrG_dom, hrG_inj.mono hFull_in_rG,
      fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hNt_in_tc z hz).2.1.1,
      fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hNt_in_tc z hz).2.1.2,
      Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hm => (hNt_in_tc z hz).2.2 (hEq ▸ Or.inl hm),
      fun h a' j₂' θ₀ φ₀ htag heq u hu => (hηhit h a' j₂' θ₀ φ₀ htag heq u hu).trans' (by linarith [hηQ_leh h]),
      fun h a' j₂' θ₀ φ₀ htag hne => Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hm =>
        (hNt_in_tc z hz).2.2 (hEq ▸ Or.inr (Set.mem_iUnion.mpr ⟨h, by
          rw [htag]; dsimp only; split_ifs with h_eq
          · exact (hne h_eq).elim
          · exact hm⟩)),
      fun y hy θ φ v hor hQ => hor.elim (fun hlt => hη₁ y hy θ φ v hQ (by linarith)) (fun hv => hno_lo_t y hy θ φ v hQ hv),
      hPt_out, hPt_push, hPt_box, hPt_clr⟩
  choose η_Q r_lo_t ε_t P_t hηQ0 hrlot0 hrlot_half hεt0 hεt1 hTor_dom hTor_inj hNt_sh hNt_dtor hNt_av
    hTorHit_Q hNt_otherTor hKrem_noTor hPt_out hPt_push hPt_box hPt_clr using hTorPush_ex
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  let B_tor_k (k : Fin M_tor) : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q k / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | r_lo_t k / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_t k})
  have hBtor_sub_Nt : ∀ k, B_tor_k k ⊆ mkT ''
      ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q k / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t k)) := fun k => by
    rintro _ ⟨⟨q, v⟩, ⟨hq, _, hv2⟩, rfl⟩; exact ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  let S_tor (k : Fin M_tor) : Set M := (st (eC.symm k).1).torusMap (eC.symm k).2 '' B_tor_k k
  have hStor_pw : Pairwise fun k₁ k₂ : Fin M_tor => Disjoint (S_tor k₁) (S_tor k₂) := fun k₁ k₂ hne =>
    (hdtor_pw hne).mono ((Set.image_mono (hBtor_sub_Nt k₁)).trans (hNt_dtor k₁))
      ((Set.image_mono (hBtor_sub_Nt k₂)).trans (hNt_dtor k₂))
  obtain ⟨P_tor_all, hPtall_out, hPtall_in⟩ := bdyV2_compose_disj_maps P_t S_tor hPt_out
    (fun k _ ⟨z, hz, hEq⟩ => by
      obtain ⟨_, _, _, htz, hPz⟩ := hPt_box k z hz
      rw [← hEq, hPz]; exact ⟨_, htz, rfl⟩)
    hStor_pw
  let f₃ : Euc 2 → M := fun q => P_tor_all (f₂ q)
  have hf₃_cont : ContinuousOn f₃ parabLens2D := P_tor_all.continuous.comp_continuousOn hf₂_cont
  have hf₃_img_cases : ∀ q : Euc 2, f₃ q = f₂ q ∨ ∃ k : Fin M_tor, f₂ q ∈ S_tor k ∧ f₃ q ∈ S_tor k := fun q => by
    by_cases h : ∃ k : Fin M_tor, f₂ q ∈ S_tor k
    · rcases h with ⟨k, hk⟩
      refine Or.inr ⟨k, hk, ?_⟩
      dsimp only [f₃]; rw [hPtall_in k _ hk]
      rcases hk with ⟨z, hz, hEq⟩; obtain ⟨_, _, _, htz, hPz⟩ := hPt_box k z hz
      rw [← hEq, hPz]; exact ⟨_, htz, rfl⟩
    · push Not at h; exact Or.inl (hPtall_out _ h)
  have hf₃_bdry : ∀ q ∈ parabLensBdry2D, f₃ q = Φ_col (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) := fun q hq => by
    rw [← hf₂_bdry q hq]; exact hPtall_out (f₂ q) fun k hm => by
      have h1 : f₂ q = f₁ q := (hf₂_bdry q hq).trans (hf₁_bdry q hq).symm
      rw [h1] at hm
      exact Set.disjoint_left.mp (hNt_av k) (Set.image_mono (hBtor_sub_Nt k) hm) (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩)))
  have hf₃_disj_keep_bB : Disjoint (f₃ '' parabLens2D) (K_keep ∪ K_bB) :=
    Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hk => by
      rw [← hEq] at hk; rcases hf₃_img_cases q with hsame | ⟨k, _, hk'⟩
      · rw [hsame] at hk; exact Set.disjoint_left.mp hf₂_disj_keep_bB ⟨q, hq, rfl⟩ hk
      · exact Set.disjoint_left.mp (hNt_av k) (Set.image_mono (hBtor_sub_Nt k) hk') (Or.inl (Or.inl (Or.inl (Or.inl hk))))
  have hf₃_shell : ∀ q ∈ parabLens2D, f₃ q ∈ U_sh := fun q hq => by
    rcases hf₃_img_cases q with hsame | ⟨k, _, hk'⟩
    · rw [hsame]; exact hf₂_shell q hq
    · exact hNt_sh k (Set.image_mono (hBtor_sub_Nt k) hk')
  have hf₃_MB_iff : ∀ q ∈ parabLens2D, f₃ q ∈ K_MB_near ↔ f₁ q ∈ K_MB_near := fun q hq => by
    rw [← hf₂_MB_iff q hq]
    rcases hf₃_img_cases q with hsame | ⟨k, hk1, hk2⟩
    · rw [hsame]
    · constructor
      · intro hm; exact (Set.disjoint_left.mp (hNt_av k) (Set.image_mono (hBtor_sub_Nt k) hk2) (Or.inl (Or.inl (Or.inl (Or.inr hm))))).elim
      · intro hm; exact (Set.disjoint_left.mp (hNt_av k) (Set.image_mono (hBtor_sub_Nt k) hk1) (Or.inl (Or.inl (Or.inl (Or.inr hm))))).elim
  have hf₃_Krem_disj_st : Disjoint (f₃ '' K_rem) (K_keep ∪ K_st_all) :=
    Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hbad => by
      rw [← hEq] at hbad; rcases hbad with hk | hst
      · exact Set.disjoint_left.mp hf₃_disj_keep_bB ⟨q, hq.1, rfl⟩ (Or.inl hk)
      · rcases Set.mem_iUnion.mp hst with ⟨a, ha⟩
        rw [(st a).thickening_eq] at ha
        rcases ha with hkb | htu
        · rcases hf₃_img_cases q with hsame | ⟨k, _, hk'⟩
          · rw [hsame] at hkb; exact Set.disjoint_left.mp (hf₂_Krem_disj_base a) ⟨q, hq, rfl⟩ hkb
          · exact Set.disjoint_left.mp (hNt_av k) (Set.image_mono (hBtor_sub_Nt k) hk') (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, hkb⟩)))
        · rcases Set.mem_iUnion.mp htu with ⟨j₂, hmt⟩
          let k : Fin M_tor := eC ⟨a, j₂⟩
          have hmt' : f₃ q ∈ T_set k := by dsimp only [T_set, k]; rwa [Equiv.symm_apply_apply]
          by_cases hS : ∃ k' : Fin M_tor, f₂ q ∈ S_tor k'
          · rcases hS with ⟨k', hk'⟩
            by_cases hkk : k' = k
            · subst hkk
              have hfeq : f₃ q = P_t k (f₂ q) := hPtall_in k _ hk'
              rw [hfeq] at hmt'
              exact hPt_clr k (f₂ q) (hKrem_noTor k _ ⟨q, hq, rfl⟩) hmt'
            · have hf3_in : f₃ q ∈ S_tor k' := by
                dsimp only [f₃]; rw [hPtall_in k' _ hk']
                rcases hk' with ⟨z, hz, hfz⟩; obtain ⟨_, _, _, htz, hPz⟩ := hPt_box k' z hz
                rw [← hfz, hPz]; exact ⟨_, htz, rfl⟩
              exact Set.disjoint_left.mp (hdtor_pw hkk) (hNt_dtor k' (Set.image_mono (hBtor_sub_Nt k') hf3_in))
                (Metric.self_subset_thickening hdtor0 _ hmt')
          · push Not at hS
            have hfeq : f₃ q = P_t k (f₂ q) := (hPtall_out _ hS).trans (hPt_out k _ (hS k)).symm
            rw [hfeq] at hmt'
            exact hPt_clr k (f₂ q) (hKrem_noTor k _ ⟨q, hq, rfl⟩) hmt'
  -- Step 7: Build corridor square caps `G h` for every hit `h : Fin M_hits` and run `v0_parabLens_sq_cut_and_cap_vert_corridor`!
  have hCap_each : ∀ h : Fin M_hits, ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = f₃ (q_h h + r_sq h • u)) ∧
      Disjoint (G '' r2bUnitSq) (K_keep ∪ K_st_all) ∧
      G '' r2bUnitSq ⊆ U_sh ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB_near →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
    intro h
    cases htag : tag h with
    | inl ax =>
      rcases ax with ⟨a, x₀⟩
      obtain ⟨hcb_sub, hPull_b, hPH1, hPH_in⟩ := htag ▸ hTagProps h
      have hx₀_int : x₀ ∈ interior (A_base a) := hcb_sub (Metric.mem_closedBall_self (hδx0 h).le)
      have hInt_props : ∀ u ∈ Metric.closedBall x₀ (δ_x h), u ∈ A_base a ∧ ‖u‖ < 1 - η_rim a / 2 ∧
          ∀ j₂ : Fin (st a).toThickened.genus,
            punctureRadius (st a).toThickened.genus < ‖u - punctureCenter (st a).toThickened.genus j₂‖ := fun u hu => by
        have hui := hcb_sub hu; have huA := interior_subset hui
        obtain ⟨δ_o, hδo0, hδo⟩ := Metric.isOpen_iff.mp isOpen_interior u hui
        refine ⟨huA, ?_, fun j₂ => ?_⟩
        · by_cases hu0 : u = 0
          · subst hu0; simp; linarith [hηr_le a]
          · have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            let u' := (1 + (δ_o / 2) / ‖u‖) • u
            have hu'A : u' ∈ A_base a := interior_subset (hδo (by
              rw [Metric.mem_ball, dist_eq_norm, show u' - u = ((δ_o / 2) / ‖u‖) • u by dsimp only [u']; module,
                norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hup.ne']; linarith))
            have hnu' : ‖u'‖ = ‖u‖ + δ_o / 2 := by
              dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hup.ne']
            linarith [hu'A.1]
        · have hne : u - punctureCenter (st a).toThickened.genus j₂ ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le (punctureRadius_pos (st a).genus_pos) (huA.2 j₂))
          have hdp : 0 < ‖u - punctureCenter (st a).toThickened.genus j₂‖ := norm_pos_iff.mpr hne
          let t := min (δ_o / 2) (‖u - punctureCenter (st a).toThickened.genus j₂‖ / 2)
          have ht0 : 0 < t := lt_min (half_pos hδo0) (half_pos hdp)
          let u' := u - (t / ‖u - punctureCenter (st a).toThickened.genus j₂‖) • (u - punctureCenter (st a).toThickened.genus j₂)
          have hu'A : u' ∈ A_base a := interior_subset (hδo (by
            rw [Metric.mem_ball, dist_eq_norm, show u' - u = -((t / ‖u - punctureCenter (st a).toThickened.genus j₂‖) •
                (u - punctureCenter (st a).toThickened.genus j₂)) by dsimp only [u']; abel,
              norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdp.ne']
            linarith [min_le_left (δ_o / 2) (‖u - punctureCenter (st a).toThickened.genus j₂‖ / 2)]))
          have hd' : ‖u' - punctureCenter (st a).toThickened.genus j₂‖ = ‖u - punctureCenter (st a).toThickened.genus j₂‖ - t := by
            have : u' - punctureCenter (st a).toThickened.genus j₂ =
                (1 - t / ‖u - punctureCenter (st a).toThickened.genus j₂‖) • (u - punctureCenter (st a).toThickened.genus j₂) := by
              dsimp only [u']; module
            have hnn : 0 ≤ 1 - t / ‖u - punctureCenter (st a).toThickened.genus j₂‖ := by
              rw [sub_nonneg, div_le_one hdp]; linarith [min_le_right (δ_o / 2) (‖u - punctureCenter (st a).toThickened.genus j₂‖ / 2)]
            rw [this, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, div_mul_cancel₀ _ hdp.ne']
          linarith [hu'A.2 j₂]
      have hCol_ok : ∀ u ∈ Metric.closedBall x₀ (δ_x h), ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b a → ∀ w : BoundaryS1,
          euc2ProdToEuc4 (u, s • w.1) ∈ (st a).baseOpenDom ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ (K_keep ∪ K_st_all) ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_bB ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_MB_near ∧
          (st a).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_sh := by
        intro u hu s hs1 hs2 w
        have hsn : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        have hmem_Nf : euc2ProdToEuc4 (u, s • w.1) ∈ euc2ProdToEuc4 ''
            (Metric.cthickening (δ_u a) (A_base a) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b a)) :=
          ⟨(u, s • w.1), ⟨Metric.self_subset_cthickening _ (hInt_props u hu).1, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        have hmem_big : euc2ProdToEuc4 (u, s • w.1) ∈ euc2ProdToEuc4 ''
            ((A_full a ∪ Metric.cthickening (δ_u a) (A_base a)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b a)) := by
          rcases hmem_Nf with ⟨p, ⟨hp1, hp2⟩, hpe⟩; exact ⟨p, ⟨Or.inr hp1, hp2⟩, hpe⟩
        refine ⟨hBig_dom a hmem_big, ?_,
          fun hb => Set.disjoint_left.mp (hNf_av a) ⟨_, hmem_Nf, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hb)))),
          fun hm => Set.disjoint_left.mp (hNf_av a) ⟨_, hmem_Nf, rfl⟩ (Or.inl (Or.inl (Or.inr hm))),
          hNf_sh a ⟨_, hmem_Nf, rfl⟩⟩
        rintro (hk | hst)
        · exact Set.disjoint_left.mp (hNf_av a) ⟨_, hmem_Nf, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl hk))))
        · rcases Set.mem_iUnion.mp hst with ⟨a', ha'⟩
          by_cases haa : a' = a
          · subst haa; rw [(st a').thickening_eq] at ha'
            rcases ha' with hkb | htu
            · change (st a').baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈
                (st a').baseMap '' (handleToEuc4 '' puncturedDiscBase (st a').toThickened.genus (st a').genus_pos) at hkb
              rw [← hAfull_eq a'] at hkb; rcases hkb with ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hpe⟩
              have hze := hBig_inj a' hmem_big
                ⟨(u', v'), ⟨Or.inl hu', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv', hεb0 a'])⟩, rfl⟩ hpe.symm
              have hve := congrArg (fun q => ‖(euc4ToEuc2Prod q).2‖) hze
              simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hsn] at hve; linarith [mem_closedBall_zero_iff.mp hv']
            · exact Set.disjoint_left.mp (hHb_disj_tor a' h x₀ htag)
                ⟨_, ⟨(u, s • w.1), ⟨hu, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩ htu
          · exact Set.disjoint_left.mp (hdst_pw haa) (Metric.self_subset_thickening hdst0 _ ha')
              (hNf_dst a ⟨_, hmem_Nf, rfl⟩)
      obtain ⟨H_all, D_out, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
        bdyV2_lift_stage_base_corridor_radius (st a) (hεb0 a)
          (K_bad := K_keep ∪ K_st_all) (K_bB := K_bB) (K_MB := K_MB_near) (U_shell := U_sh)
          (fun s hs1 hs2 w => (hCol_ok x₀ (Metric.mem_closedBall_self (hδx0 h).le) s hs1 hs2 w).1)
          (fun s hs1 hs2 w => (hCol_ok x₀ (Metric.mem_closedBall_self (hδx0 h).le) s hs1 hs2 w).2)
          (by
            have hx0_p := hInt_props x₀ (Metric.mem_closedBall_self (hδx0 h).le)
            obtain ⟨rm, hrm0, hC⟩ := hBaseCor a x₀ (by linarith [hx0_p.2.1, hηr0 a]) hx0_p.2.2
            exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
              obtain ⟨H, D, θ₀, δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hC r₀ hr0 hrle
              exact ⟨H, D, θ₀, δ, h1, h2, h3, h4, fun _ hy => h5 _ hy, h6, h7, h8⟩⟩)
      let Ψ_n : Euc 2 → BoundaryS1 → M := fun u z => (st a).baseMap (euc2ProdToEuc4 (u, (1 + ε_b a) • z.1))
      have hΨn_c : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_n p.1 p.2) (Metric.ball x₀ (δ_x h) ×ˢ Set.univ) :=
        (st a).contMDiffOn_baseMap.continuousOn.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_b a)))).continuousOn
          fun p hp => (hCol_ok p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_b a) (by linarith [hεb0 a]) le_rfl p.2).1
      obtain ⟨G, hG_c, hG_b, hG_av, hG_sh, hG_v⟩ := bdyV2_model_homotopy_to_corridor_cap_sq Ψ_n (hδx0 h) hΨn_c
        (fun u hu z => (hCol_ok u (Metric.ball_subset_closedBall hu) (1 + ε_b a) (by linarith [hεb0 a]) le_rfl z).2)
        (PH_mod h) (hPH0 h) hPH1 hPH_in H_all D_out hδa0 hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
      refine ⟨G, hG_c, fun u hu => ?_, hG_av, hG_sh, hG_v⟩
      rw [hG_b u hu]
      have hf2_eq := hf₂_baseHit_bdry h a x₀ htag u hu
      have hmem_shell : f₂ (q_h h + r_sq h • u) ∈ K_baseHitShell := by
        rw [hf2_eq]; refine Set.mem_iUnion.mpr ⟨h, ?_⟩; rw [htag]
        exact ⟨_, ⟨(fa h (r_sq h • u), (1 + ε_b a) • (r2bProjS1 (fb h (r_sq h • u))).1),
          ⟨Metric.ball_subset_closedBall (hPull_b u (r2bUnitSqBdry_subset hu)).1,
           mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by linarith [hεb0 a]),
             norm_eq_one_of_boundaryS1, mul_one]; linarith [hεb0 a])⟩, rfl⟩, rfl⟩
      have hf3_eq : f₃ (q_h h + r_sq h • u) = f₂ (q_h h + r_sq h • u) :=
        hPtall_out _ fun k hm => Set.disjoint_left.mp (hNt_av k) (Set.image_mono (hBtor_sub_Nt k) hm) (Or.inr hmem_shell)
      rw [hf3_eq, hf2_eq]
    | inr ajt =>
      rcases ajt with ⟨a, j₂, θ₀, φ₀⟩
      let k : Fin M_tor := eC ⟨a, j₂⟩
      have hek : eC.symm k = ⟨a, j₂⟩ := Equiv.symm_apply_apply eC ⟨a, j₂⟩
      have hTorMap_eq : (st (eC.symm k).1).torusMap (eC.symm k).2 = (st a).torusMap j₂ :=
        congrArg (fun p : TorIdx => (st p.1).torusMap p.2) hek
      have hTorDom_eq : (st (eC.symm k).1).torusOpenDom (eC.symm k).2 = (st a).torusOpenDom j₂ :=
        congrArg (fun p : TorIdx => (st p.1).torusOpenDom p.2) hek
      obtain ⟨_, hPull_t, hPH1, hPH_in⟩ := htag ▸ hTagProps h
      have hQ_u : ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x h),
          1 / 16 + η_Q k ≤ ‖(s32cRotS1 (u 0) θ₀).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ₀).1 - torusBaseE0‖ ^ 2 :=
        fun u hu => hTorHit_Q k h a j₂ θ₀ φ₀ htag (by rw [hek]) u hu
      have hCol_ok : ∀ u ∈ Metric.closedBall (0 : Euc 2) (δ_x h), ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t k → ∀ w : BoundaryS1,
          torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 (s • w.1) ∈ (st a).torusOpenDom j₂ ∧
          (st a).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 (s • w.1)) ∉ (K_keep ∪ K_st_all) ∧
          (st a).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 (s • w.1)) ∉ K_bB ∧
          (st a).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 (s • w.1)) ∉ K_MB_near ∧
          (st a).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 (s • w.1)) ∈ U_sh := by
        intro u hu s hs1 hs2 w
        have hsn : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        have hQu := hQ_u u hu
        let θu := s32cRotS1 (u 0) θ₀; let φu := s32cRotS1 (u 1) φ₀
        have hmem_Nt : torusThickMap θu.1 φu.1 (s • w.1) ∈ mkT ''
            ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q k / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
              Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t k)) :=
          ⟨((θu, φu), s • w.1), ⟨show 1 / 16 + η_Q k / 2 ≤ _ by linarith [hηQ0 k],
            mem_closedBall_zero_iff.mpr (by linarith [hεt0 k])⟩, rfl⟩
        have hmem_full : torusThickMap θu.1 φu.1 (s • w.1) ∈ mkT ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t k)) :=
          ⟨((θu, φu), s • w.1), ⟨show (1 / 16 : ℝ) ≤ _ by linarith [hηQ0 k],
            mem_closedBall_zero_iff.mpr (by linarith [hεt0 k])⟩, rfl⟩
        have hNt_sh' := hNt_sh k; have hNt_av' := hNt_av k; have hNt_dt' := hNt_dtor k
        have hTor_dom' := hTor_dom k; have hTor_inj' := hTor_inj k
        rw [hTorMap_eq] at hNt_sh' hNt_av' hNt_dt' hTor_inj'
        rw [hTorDom_eq] at hTor_dom'
        refine ⟨hTor_dom' hmem_full, ?_,
          fun hb => Set.disjoint_left.mp hNt_av' ⟨_, hmem_Nt, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))),
          fun hm => Set.disjoint_left.mp hNt_av' ⟨_, hmem_Nt, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hm)))),
          hNt_sh' ⟨_, hmem_Nt, rfl⟩⟩
        rintro (hk | hst)
        · exact Set.disjoint_left.mp hNt_av' ⟨_, hmem_Nt, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hk)))))
        · rcases Set.mem_iUnion.mp hst with ⟨a', ha'⟩; rw [(st a').thickening_eq] at ha'
          rcases ha' with hkb | htu
          · exact Set.disjoint_left.mp hNt_av' ⟨_, hmem_Nt, rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a', hkb⟩)))
          · rcases Set.mem_iUnion.mp htu with ⟨j₃, hmt⟩
            let k' : Fin M_tor := eC ⟨a', j₃⟩
            by_cases hkk : k' = k
            · have hae : (⟨a', j₃⟩ : TorIdx) = ⟨a, j₂⟩ := eC.injective hkk
              injection hae with ha_eq hj_eq; subst ha_eq; have hj_eq' := eq_of_heq hj_eq; subst hj_eq'
              rcases hmt with ⟨_, ⟨⟨q', v'⟩, ⟨hq', _⟩, rfl⟩, hpe⟩
              have hze := hTor_inj' hmem_full
                ⟨(q', v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v'.2, hεt0 k])⟩, rfl⟩ hpe.symm
              have hsw_gt : ∀ i : Fin 2, -4 < (s • w.1) i := fun i => by
                have h1 : |(s • w.1) i| ≤ s := by
                  have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) i; rwa [hsn] at this
                linarith [(abs_le.mp h1).1, hεt1 k]
              have hv'_gt : ∀ i : Fin 2, -4 < v'.1 i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans (mem_closedBall_zero_iff.mp v'.2)
                linarith [(abs_le.mp h1).1]
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θu) (φ := φu) (v := s • w.1) (hsw_gt 0) (hsw_gt 1)
              have hu2 := r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (v := v'.1) (hv'_gt 0) (hv'_gt 1)
              have hns := congrArg norm (hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hze).trans hu2.2.1))
              rw [hsn] at hns; linarith [mem_closedBall_zero_iff.mp v'.2]
            · have hmt' : (st a).torusMap j₂ (torusThickMap θu.1 φu.1 (s • w.1)) ∈ T_set k' := by
                dsimp only [T_set, k']; rwa [Equiv.symm_apply_apply]
              exact Set.disjoint_left.mp (hdtor_pw hkk) (Metric.self_subset_thickening hdtor0 _ hmt')
                (hNt_dt' ⟨_, hmem_Nt, rfl⟩)
      have h0_rot : s32cRotS1 ((0 : Euc 2) 0) θ₀ = θ₀ ∧ s32cRotS1 ((0 : Euc 2) 1) φ₀ = φ₀ :=
        ⟨Subtype.ext (by simp [s32cRotS1, rotAngle2D_zero]), Subtype.ext (by simp [s32cRotS1, rotAngle2D_zero])⟩
      obtain ⟨H_all, D_out, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
        bdyV2_lift_stage_torus_corridor_radius (st a) j₂ (hεt0 k)
          (K_bad := K_keep ∪ K_st_all) (K_bB := K_bB) (K_MB := K_MB_near) (U_shell := U_sh)
          (fun s hs1 hs2 w => by
            have hc := (hCol_ok 0 (Metric.mem_closedBall_self (hδx0 h).le) s hs1 hs2 w).1
            rwa [h0_rot.1, h0_rot.2] at hc)
          (fun s hs1 hs2 w => by
            have hc := (hCol_ok 0 (Metric.mem_closedBall_self (hδx0 h).le) s hs1 hs2 w).2
            rwa [h0_rot.1, h0_rot.2] at hc)
          (by
            have hQ0 : (θ₀, φ₀) ∈ torusPunctured2D := by
              have := hQ_u 0 (Metric.mem_closedBall_self (hδx0 h).le)
              rw [h0_rot.1, h0_rot.2] at this; show (1 / 16 : ℝ) ≤ _; linarith [hηQ0 k]
            obtain ⟨rm, hrm0, hC⟩ := hTorCor a j₂ θ₀ φ₀ hQ0
            exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
              obtain ⟨H, D, θ₁, δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hC r₀ hr0 hrle
              exact ⟨H, D, θ₁, δ, h1, h2, h3, h4, fun _ hy => h5 _ hy, h6, h7, h8⟩⟩)
      let Ψ_n : Euc 2 → BoundaryS1 → M := fun u z =>
        (st a).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 ((1 + ε_t k) • z.1))
      have hΨn_c : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_n p.1 p.2) (Metric.ball (0 : Euc 2) (δ_x h) ×ˢ Set.univ) :=
        ((st a).contMDiffOn_torusMap j₂).continuousOn.comp
          (s32c_torusThickMap_continuous.comp
            (((bdyV2_rotAngle2D_cont.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst).prodMk continuous_const)).prodMk
              (bdyV2_rotAngle2D_cont.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).prodMk continuous_const))).prodMk
              ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_t k)))).continuousOn
          fun p hp => (hCol_ok p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_t k) (by linarith [hεt0 k]) le_rfl p.2).1
      obtain ⟨G, hG_c, hG_b, hG_av, hG_sh, hG_v⟩ := bdyV2_model_homotopy_to_corridor_cap_sq Ψ_n (hδx0 h) hΨn_c
        (fun u hu z => (hCol_ok u (Metric.ball_subset_closedBall hu) (1 + ε_t k) (by linarith [hεt0 k]) le_rfl z).2)
        (PH_mod h) (hPH0 h) hPH1 hPH_in H_all D_out hδa0
        (fun z => (hH0 z).trans (by dsimp only [Ψ_n]; rw [h0_rot.1, h0_rot.2]))
        hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
      refine ⟨G, hG_c, fun u hu => ?_, hG_av, hG_sh, hG_v⟩
      rw [hG_b u hu]
      have hu_sq := r2bUnitSqBdry_subset hu
      have hu_ne : u ≠ 0 := by intro h0; subst h0; simp [r2bUnitSqBdry] at hu
      have hcl : q_h h + r_sq h • u ∈ r2bClosedSq (q_h h) (r_sq h) := ⟨by
        change |(q_h h 0 + r_sq h * u 0) - q_h h 0| ≤ r_sq h
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 h)]; nlinarith [hu_sq.1, hrsq0 h], by
        change |(q_h h 1 + r_sq h * u 1) - q_h h 1| ≤ r_sq h
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 h)]; nlinarith [hu_sq.2, hrsq0 h]⟩
      have hf2_eq : f₂ (q_h h + r_sq h • u) = f₁ (q_h h + r_sq h • u) := hf₂_torHit_eq h a j₂ θ₀ φ₀ htag _ hcl
      obtain ⟨hfa_b, hfeq⟩ := hPull_t u hu_sq
      have hQfa := hQ_u _ (Metric.ball_subset_closedBall hfa_b)
      have hfb_ne0 : fb h (r_sq h • u) ≠ 0 := hfb_ne h u hu_sq hu_ne
      have hfb_ge : r_lo_t k ≤ ‖fb h (r_sq h • u)‖ := by
        by_contra hlt; push Not at hlt
        have hKrem_no := hKrem_noTor k _ ⟨q_h h + r_sq h • u, hBdrySq_sub_Krem h u hu, rfl⟩
        rw [hTorMap_eq] at hKrem_no
        exact hKrem_no (s32cRotS1 ((fa h (r_sq h • u)) 0) θ₀) (s32cRotS1 ((fa h (r_sq h • u)) 1) φ₀)
          ⟨fb h (r_sq h • u), mem_closedBall_zero_iff.mpr ((hfb_le h u hu_sq).trans (by norm_num))⟩
          (Or.inr hlt) (show (1 / 16 : ℝ) ≤ _ by linarith [hηQ0 k]) (hf2_eq.trans hfeq)
      have hfb_le1 : ‖fb h (r_sq h • u)‖ ≤ 1 + ε_t k := by linarith [hfb_le h u hu_sq, hεt0 k]
      have hmem_St : f₂ (q_h h + r_sq h • u) ∈ S_tor k := by
        dsimp only [S_tor]; rw [hTorMap_eq, hf2_eq, hfeq]
        exact ⟨_, ⟨((s32cRotS1 _ θ₀, s32cRotS1 _ φ₀), fb h (r_sq h • u)),
          ⟨show 1 / 16 + η_Q k / 2 ≤ _ by linarith [hηQ0 k], by linarith [hrlot0 k], by linarith [hεt0 k]⟩, rfl⟩, rfl⟩
      dsimp only [f₃]; rw [hPtall_in k _ hmem_St, hf2_eq, hfeq]
      have hpush := hPt_push k; rw [hTorMap_eq] at hpush
      rw [hpush _ _ hQfa _ hfb_ge hfb_le1]
      dsimp only [Ψ_n]; congr 1; apply congrArg (torusThickMap _ _)
      have hproj : (r2bProjS1 (fb h (r_sq h • u)) : Euc 2) = ‖fb h (r_sq h • u)‖⁻¹ • fb h (r_sq h • u) := by
        unfold r2bProjS1; split_ifs with h0; exact (hfb_ne0 h0).elim; rfl
      rw [hproj, smul_smul, div_eq_mul_inv]
  choose G hG_c hG_b hG_av hG_sh hG_v using hCap_each
  have hf₃_nobB_out : ∀ q ∈ parabLens2D, (∀ h, q ∉ r2bOpenSq (q_h h) (r_sq h)) → f₃ q ∉ K_bB :=
    fun q hq _ => Set.disjoint_left.mp hf₃_disj_keep_bB ⟨q, hq, rfl⟩ ∘ Or.inr
  have hf₃_noMB_above : ∀ h : Fin M_hits, ∀ q ∈ parabLens2D,
      |q 0 - (q_h h) 0| ≤ r_sq h → (q_h h) 1 + r_sq h ≤ q 1 → f₃ q ∉ K_MB_near := by
    intro h q hq hqx hqy hqMB
    rw [hf₃_MB_iff q hq] at hqMB
    have hq0_lt : |q 0| < 1 := (hSq_int h ⟨by simpa using hqx, by simp [(hrsq0 h).le]⟩ :
      WithLp.toLp 2 ![q 0, (q_h h) 1] ∈ parabLensInt2D).1
    have hq_lo : q 0 ^ 2 - 1 < q 1 := by
      have hlt := (hSq_int h ⟨by simpa using hqx, by simp [abs_of_pos (hrsq0 h)]⟩ :
        WithLp.toLp 2 ![q 0, (q_h h) 1 + r_sq h] ∈ parabLensInt2D).2.1
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt; linarith
    by_cases hq_top : q 1 = 1 - q 0 ^ 2
    · rw [hf₁_bdry q ⟨hq0_lt.le, Or.inr hq_top⟩] at hqMB
      rcases Set.mem_iUnion.mp hqMB with ⟨k, v, hv, hEq⟩
      have hGeq : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) = parabSheetG (WithLp.toLp 2 ![0, q 0]) := by
        ext i; fin_cases i <;> simp [parabSheetG, hq_top]
      rw [hGeq] at hEq
      exact hG_arc_off_B k v hv (q 0) hq0_lt hEq
    · have hq_int : q ∈ parabLensInt2D := ⟨hq0_lt, hq_lo, lt_of_le_of_ne hq.2.2 hq_top⟩
      have hq_orig_MB : ψ.toEquiv.symm q ∈ P_MB_int := ⟨hψsymm_int q hq_int, hqMB⟩
      have hne : ψ.toEquiv.symm q ≠ p_orig h := fun he =>
        Set.disjoint_left.mp hDisj_hit_MB (hp_orig_mem h) (he ▸ hq_orig_MB)
      have hgap := hrmax_gap h (ψ.toEquiv.symm q) (Or.inr hq_orig_MB) hne
      simp only [Equiv.apply_symm_apply] at hgap
      linarith [hrsq_le h, hrmax0 h]
  obtain ⟨f_core, hfc_c, _, hfc_b, hfc_img, hfc_v⟩ := v0_parabLens_sq_cut_and_cap_vert_corridor
    hf₃_cont hrsq0 hSq_int hStrip_pw hf₃_nobB_out hf₃_noMB_above G hG_c hG_b hG_v
  refine ⟨f_core, hfc_c, fun q hq => (hfc_b q hq).trans (hf₃_bdry q hq), ?_, ?_, hfc_v⟩
  · refine (hf₃_Krem_disj_st.union_left (Set.disjoint_iUnion_left.mpr hG_av)).mono_left hfc_img
  · intro q hq
    rcases hfc_img ⟨q, hq, rfl⟩ with ⟨q', hq', hEq⟩ | hU
    · rw [← hEq]; exact hf₃_shell q' hq'.1
    · rcases Set.mem_iUnion.mp hU with ⟨h, hh⟩; exact hG_sh h hh

end GenericOnePassCorridorPushDown

#print axioms bdyV2_compose_disj_maps
#print axioms bdyV2_finite_compact_pairwise_sep
#print axioms bdyV2_collar_isolate_B_only
#print axioms bdyV2_local_transverse_pullback
#print axioms bdyV2_torus_local_transverse_pullback
#print axioms bdyV2_transverse_pullback_model_homotopy
#print axioms bdyV2_model_homotopy_to_corridor_cap_sq
#print axioms bdyV2_stage_family_onePass_corridor_pushdown

end Poincare4DModern.Core
