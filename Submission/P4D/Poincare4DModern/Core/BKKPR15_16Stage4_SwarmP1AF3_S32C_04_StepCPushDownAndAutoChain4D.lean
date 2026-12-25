import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_03_Stage1AndStage2MeridianCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03B_LensSurgeryAndStagePushOut4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D1B_C0CloseShellResmooth4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01C_Sub31V2Close4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C4_Sub33SimultaneousClose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 04: Push-Down Engines, `(9/20)`-Shell `03D1B`/`03D2B1` Plug-In & Auto-Chain
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_04_StepCPushDownAndAutoChain4D`)

Completes the Step C push-down & tubing engines and plugs them directly into Step D (`03D1B` /
`03D2A` / `03D2B1`) plus the closed `Sub3` siblings (`V0_01C`, `03C4`, `V0_01B`):

1. **`s32c_single_chart_transverse_pushdown_cap`**:
   Full single-chart transverse push-down + meridian-cap cut-and-cap surgery on `parabLens2D`
   (combining `R2B_03B.r2b_transverse_hit_to_meridian_circle`, `R2B_03B.r2b_chart_radial_pushout_box`,
   `R2B_03B.r2b_transverse_hit_meridian_cap_glue`, and `S32C_02.s32c_parabLens_cut_and_cap_many`),
   completely clearing `Ψ '' (A ×ˢ ClosedD2)` while fixing `parabLensBdry2D`, staying inside
   `U_shell \ K_avoid`, and tracking the exact pushed image.
2. **`s32c_single_torus_transverse_pushdown_cap`**:
   Exact punctured-torus twin using `R2B_03B.r2bTorusLocalMap`, `r2b_torus_radial_pushout_box`,
   `r2b_transverse_hit_to_meridian_circle`, `r2b_transverse_hit_meridian_cap_glue`, and
   `S32C_02.s32c_parabLens_cut_and_cap_many`, completely clearing `G '' modelPuncturedTorus4D`.
3. **`s32c_finite_stage1_stage2_in_shell`**:
   Only finitely many Stage-1 + Stage-2 labels `l : Qv.Q.S.κ` intersect the closed `(9/20)`-shell
   around any anchor `p₀ : M` (via `S32C_01.s32c_stage1_and_s2_body_lf` + `03D2A.v6attack_isCompact_closedShell`).
4. **`s32c_stepC_shell_resmooth_and_height_cut`**:
   Direct Step C → Step D (`03D1B` + `03D2B1`) plug-in: feeds any continuous Step C disc `f_core`
   avoiding `s32cStage1Obstacle` inside the `(9/20)`-shell (with `03D2B1` height-cut clearance
   against closed `K_bB, K_MB`) into `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0`
   (`c = 9/20`, `L = 1/12`), producing a literal `FramedWhitneyDiscOnCollar4D r (extra05_r2WhitRadius η_fill)
   (v0Stage4Obs_noCapBdy Qv) ρ_c Φ_col` avoiding all `S1.T l`, all `S2_r1.GA/GB l j .bodyCarrier`,
   all `outerCollar l`, and all retained Whitney cores `retainedCore l`, with full band-margin
   transversality, BOTH height-cut clearances preserved verbatim, and literal `hDisc_open_slope_off_capBdy`
   via `03D2B1.v6attack_slope_zero_of_height_cut`!
5. **`s32c_finite_pushdown_resmooth_induction`**:
   Finite-step sequential push-down + `03D1B` `C⁰`-close re-smoothing driver inside the `(c, L)`-shell
   preserving all previously cleared closed obstacles and height-cut clearances across `Fin K`.
6. **Auto-Chain Reductions** (`s32c_sub3_v2_of_sub32_extraCore`, `s32c_sub3_v2_of_sub32_extraFull`,
   `s32c_hP1A_v3_of_sub2_and_sub32_extraCore`, `s32c_hP1A_v3_of_sub2_and_sub32_extraFull`):
   Plugs unconditionally closed `Sub3.1_V2` (`V0_01C`), `Sub3.3` (`03C4`), and `Sub3.4_v2` (`V0_01B`)
   into `V0_01B`, collapsing all of Frontier #3 `Sub3` down to the single `Sub3.2_V2` leaf (and
   all of untouched frozen `Poincare4DModern.Core.hP1A_v3` down to `(Sub2, Sub3.2_V2)`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Single-Chart Transverse Push-Down & Meridian Cap Surgery -/

section SingleChartPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compactness helper: if compact `S` avoids closed `L`, there is `δ > 0` keeping every point of
`S` at distance `> δ` from `L`. -/
lemma s32c_compact_closed_pos_dist {S L : Set M}
    (hS : IsCompact S) (hL : IsClosed L) (hdisj : Disjoint S L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ L, δ < dist x y := by
  classical
  by_cases hSne : S.Nonempty
  · have hpt : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ Lᶜ := fun x hx => by
      have hxL : x ∉ L := Set.disjoint_left.mp hdisj hx
      obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hL.isOpen_compl x hxL
      exact ⟨r / 2, half_pos hr0, by simpa [mul_div_cancel₀] using hrsub⟩
    choose r hr0 hrsub using fun x : S => hpt x.1 x.2
    have hcov : S ⊆ ⋃ x : S, Metric.ball x.1 (r x) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 ⟨x, hx⟩)⟩
    obtain ⟨t, ht_cov⟩ := hS.elim_finite_subcover (fun x : S => Metric.ball x.1 (r x))
      (fun _ => Metric.isOpen_ball) hcov
    have htne : t.Nonempty := by
      rcases hSne with ⟨x₀, hx₀⟩
      rcases Set.mem_iUnion₂.mp (ht_cov hx₀) with ⟨a, hat, _⟩
      exact ⟨a, hat⟩
    let δ := (t.image r).min' (htne.image r)
    have hδ0 : 0 < δ := by
      dsimp only [δ]; rw [Finset.lt_min'_iff]
      rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hr0 a
    refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨a, hat, hxa⟩
    have hδ_le : δ ≤ r a := Finset.min'_le _ _ (Finset.mem_image_of_mem r hat)
    by_contra hle; push Not at hle
    have hya : y ∈ Metric.ball a.1 (2 * r a) := by
      rw [Metric.mem_ball]
      have h1 : dist x a.1 < r a := Metric.mem_ball.mp hxa
      have h2 := dist_triangle y x a.1
      rw [dist_comm y x] at h2
      linarith
    exact hrsub a hya hy
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨1, zero_lt_one, fun x hx => (hSne ▸ hx).elim⟩

/-- Any compact subset `S` of a metric space whose points are all isolated in `S` is finite. -/
lemma s32c_finite_of_compact_isolated {X : Type*} [MetricSpace X] {S : Set X}
    (hS : IsCompact S) (hiso : ∀ p ∈ S, ∃ ρ > 0, Metric.ball p ρ ∩ S ⊆ {p}) :
    S.Finite := by
  classical
  choose ρ hρ0 hρsub using fun p : S => hiso p.1 p.2
  have hcov : S ⊆ ⋃ p : S, Metric.ball p.1 (ρ p) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ0 ⟨p, hp⟩)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun p : S => Metric.ball p.1 (ρ p))
    (fun _ => Metric.isOpen_ball) hcov
  refine (t.image Subtype.val).finite_toSet.subset fun p hp => ?_
  rcases Set.mem_iUnion₂.mp (ht hp) with ⟨q, hqt, hpq⟩
  have hEq : p = q.1 := hρsub q ⟨hpq, hp⟩
  subst hEq
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hqt)

/-- Disjoint positive radii inside an open set `U` around `N` distinct points `p : Fin N → Euc 2`. -/
lemma s32c_exists_disjoint_radii_in_open {N : ℕ} {p : Fin N → Euc 2} (hinj : Function.Injective p)
    {U : Set (Euc 2)} (hU : IsOpen U) (hpU : ∀ a, p a ∈ U) :
    ∃ r : Fin N → ℝ, (∀ a, 0 < r a) ∧
      (∀ a, Metric.closedBall (p a) (r a) ⊆ U) ∧
      Pairwise fun a b : Fin N => Disjoint (Metric.closedBall (p a) (r a)) (Metric.closedBall (p b) (r b)) := by
  classical
  have hEach : ∀ a : Fin N, ∃ ra : ℝ, 0 < ra ∧ Metric.closedBall (p a) ra ⊆ U ∧
      ∀ b : Fin N, b ≠ a → 3 * ra < dist (p a) (p b) := by
    intro a
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp hU (p a) (hpU a)
    let others : Finset (Fin N) := Finset.univ.erase a
    let dists : Finset ℝ := others.image fun b => dist (p a) (p b) / 4
    let rSep : ℝ := if h : dists.Nonempty then dists.min' h else 1
    have hrSep0 : 0 < rSep := by
      dsimp only [rSep]; split_ifs with h
      · rw [Finset.lt_min'_iff]; rintro _ hmem
        rcases Finset.mem_image.mp hmem with ⟨b, hb, rfl⟩
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        exact div_pos (dist_pos.mpr (fun heq => hba (hinj heq).symm)) (by norm_num)
      · exact zero_lt_one
    let ra : ℝ := min (rU / 2) rSep
    refine ⟨ra, lt_min (half_pos hrU0) hrSep0, ?_, fun b hba => ?_⟩
    · exact (Metric.closedBall_subset_ball (by
        have hle : ra ≤ rU / 2 := min_le_left _ _; linarith)).trans hrUsub
    · have hmem : dist (p a) (p b) / 4 ∈ dists :=
        Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩, rfl⟩
      have hne : dists.Nonempty := ⟨_, hmem⟩
      have hle1 : ra ≤ rSep := min_le_right _ _
      have hle2 : rSep ≤ dist (p a) (p b) / 4 := by
        dsimp only [rSep]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ hmem
      have hdpos : 0 < dist (p a) (p b) := dist_pos.mpr (fun heq => hba (hinj heq).symm)
      linarith
  choose r hr0 hrU hrSep using hEach
  refine ⟨r, hr0, hrU, fun a b hab => ?_⟩
  change Disjoint (Metric.closedBall (p a) (r a)) (Metric.closedBall (p b) (r b))
  rw [Set.disjoint_left]
  intro x hxa hxb
  have h1 : dist x (p a) ≤ r a := Metric.mem_closedBall.mp hxa
  have h2 : dist x (p b) ≤ r b := Metric.mem_closedBall.mp hxb
  have htri : dist (p a) (p b) ≤ r a + r b := by
    have := dist_triangle (p a) x (p b); rw [dist_comm (p a) x] at this; linarith
  have hs1 := hrSep a b hab.symm
  have hs2 := hrSep b a hab
  rw [dist_comm (p b) (p a)] at hs2
  linarith [hr0 a, hr0 b]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Uniform normal clearance radius `r_lo ∈ (0, r_cap)` keeping `Ψ '' (A × {‖v‖ < r_lo})`
disjoint from closed `K_tot` whenever `Ψ '' (A × {0})` is disjoint from `K_tot`. -/
lemma s32c_exists_normal_clearance_radius
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) (hΨ_cont : ContinuousOn Ψ U_Ψ)
    {A : Set (Euc 2)} (hA_cpt : IsCompact A)
    {r_cap : ℝ} (hrcap0 : 0 < r_cap)
    (hA0_UΨ : ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ r_cap → euc2ProdToEuc4 (u, v) ∈ U_Ψ)
    {K_tot : Set M} (hKtot_cl : IsClosed K_tot)
    (hA0_disj : ∀ u ∈ A, Ψ (euc2ProdToEuc4 (u, 0)) ∉ K_tot) :
    ∃ r_lo : ℝ, 0 < r_lo ∧ r_lo < r_cap ∧
      ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ < r_lo → Ψ (euc2ProdToEuc4 (u, v)) ∉ K_tot := by
  classical
  let g : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 q
  have hg_cont : Continuous g := euc2ProdToEuc4CLM.continuous
  let W_pre : Set (Euc 2 × Euc 2) := g ⁻¹' (U_Ψ ∩ Ψ ⁻¹' K_totᶜ)
  have hW_open : IsOpen W_pre :=
    (hΨ_cont.isOpen_inter_preimage hUΨ_open hKtot_cl.isOpen_compl).preimage hg_cont
  have hA0_W : A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ W_pre := by
    rintro ⟨u, v⟩ ⟨huA, rfl⟩
    exact ⟨hA0_UΨ u huA 0 (by simpa using hrcap0.le), hA0_disj u huA⟩
  have hA0_cpt : IsCompact (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) := hA_cpt.prod isCompact_singleton
  obtain ⟨δ, hδ0, hδsub⟩ := hA0_cpt.exists_thickening_subset_open hW_open hA0_W
  refine ⟨min (δ / 2) (r_cap / 2), lt_min (half_pos hδ0) (half_pos hrcap0),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrcap0), fun u huA v hv => ?_⟩
  have hvδ : ‖v‖ < δ := lt_of_lt_of_le hv ((min_le_left _ _).trans (half_lt_self hδ0).le)
  have hmem_th : (u, v) ∈ Metric.thickening δ (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(u, 0), ⟨huA, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
    exact hvδ
  exact (hδsub hmem_th).2

set_option maxHeartbeats 600000 in
/-- **Complete Single-Chart Transverse Push-Down & Meridian Cap Surgery (`s32c_single_chart_transverse_pushdown_cap`)**:
Given a smooth map `f` on `parabLens2D` transverse to `u ↦ Ψ (euc2ProdToEuc4 (u, 0))` on compact
`A ⊆ Euc 2` (with hits strictly inside `interior A`), and meridian caps `D_mer x` at radius `1 + ε`
for every `x ∈ interior A`, constructs a **continuous map `f' : Euc 2 → M`** on `parabLens2D`
matching `f` on `parabLensBdry2D`, **100% disjoint from `K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))`**,
lying inside `U_shell`, with exact image tracking! -/
theorem s32c_single_chart_transverse_pushdown_cap
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) (hA_ne : A.Nonempty)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_Ψ)
    (hFull_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNfull_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) → x ∈ interior A)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x p)
    (hCap : ∀ x ∈ interior A,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell) :
    let N_full : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      ∃ (N : ℕ) (D_cap : Fin N → C(ClosedD2, M)),
        (∀ a : Fin N, Disjoint (Set.range (D_cap a)) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
          Set.range (D_cap a) ⊆ U_shell) ∧
        f' '' parabLens2D ⊆ f '' parabLens2D ∪ Ψ '' N_full ∪ ⋃ a : Fin N, Set.range (D_cap a) := by
  classical
  let N_full : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hA_sub_cth : A ⊆ Metric.cthickening δ_u A := Metric.self_subset_cthickening A
  have hmem_Nfull : ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → euc2ProdToEuc4 (u, v) ∈ N_full :=
    fun u hu v hv => ⟨(u, v), ⟨hA_sub_cth hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hA0_Nfull : euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩
    exact hmem_Nfull u hu 0 (by simp; linarith)
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  -- Step 1: Collect core hit locus `S_hit ⊆ parabLensInt2D` and prove it is finite!
  let S_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0))}
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, x, hxA, hfx⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨euc2ProdToEuc4 (x, 0), hmem_Nfull x hxA 0 (by simp; linarith), hfx.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs
        have hsq : p 0 ^ 2 = 1 := by
          have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        have hlow : p 1 = p 0 ^ 2 - 1 := by linarith [hpL.2.1, hpL.2.2]
        exact hbd ⟨hpL.1, Or.inl hlow⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hShit_cl : IsClosed S_hit := by
    have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hCore_cl : IsClosed (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hA0_cpt.image_of_continuousOn (hΨ_cd.continuousOn.mono (hA0_Nfull.trans hFull_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_hit, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, x, hxA, hfx⟩
        exact ⟨hp, euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨hxA, rfl⟩, rfl⟩, hfx.symm⟩
      · rintro ⟨hp, _, ⟨⟨x, v⟩, ⟨hxA, rfl⟩, rfl⟩, hfx⟩
        exact ⟨hp, x, hxA, hfx.symm⟩
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl
  have hShit_cpt : IsCompact S_hit := isCompact_parabLens2D.of_isClosed_subset hShit_cl (fun _ h => h.1)
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p ⟨hpL, x, hxA, hfx⟩
    have hpInt : p ∈ parabLensInt2D := hShit_int ⟨hpL, x, hxA, hfx⟩
    have hxInt : x ∈ interior A := hHit_intA p hpL x hxA hfx
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hFull_sub (hmem_Nfull x hxA 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hFull_sub (hmem_Nfull x hxA 0 (by simp; linarith))))
        hUf_open (hLens_Uf hpL) hf_cd hfx (hHit_tr p hpL x hxA hfx)
        isOpen_interior hxInt (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => hFull_sub (hmem_Nfull u (interior_subset hu) v (by linarith)))
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, x', hx'A, hfqx'⟩
    obtain ⟨u, huInt, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    have hEq_z : euc2ProdToEuc4 (x', 0) = euc2ProdToEuc4 (u, v) :=
      hFull_inj (hmem_Nfull x' hx'A 0 (by simp; linarith))
        (hmem_Nfull u (interior_subset huInt) v (by linarith))
        (hfqx'.symm.trans hfquv)
    have hv_zero : (0 : Euc 2) = v := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← hv_zero, norm_zero] at hv0
    exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt hShit_iso
  -- Step 2: Enumerate hits `p_hit : Fin N → Euc 2`, extract local homotopies `H a` and caps `D_mer a`.
  let e := hShit_fin.equivFin
  let N : ℕ := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_hit_inj : Function.Injective p_hit := fun a b h => e.symm.injective (Subtype.ext h)
  have hp_hit_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => (e.symm a).2
  have hp_hit_int : ∀ a : Fin N, p_hit a ∈ parabLensInt2D := fun a => hShit_int (hp_hit_mem a)
  choose x_hit hx_hitA hx_hit_eq using fun a : Fin N => (hp_hit_mem a).2
  have hx_hit_int : ∀ a : Fin N, x_hit a ∈ interior A := fun a =>
    hHit_intA (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a)
  obtain ⟨r_max, hrmax0, hrmax_int, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_hit_inj isOpen_parabLensInt2D hp_hit_int
  have hLocal : ∀ a : Fin N,
      ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1,
          H (1, z) = Ψ (euc2ProdToEuc4 (x_hit a, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ (t : unitInterval) (z : BoundaryS1),
          ∃ u ∈ interior A, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) := fun a => by
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hFull_sub (hmem_Nfull (x_hit a) (hx_hitA a) 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hFull_sub (hmem_Nfull (x_hit a) (hx_hitA a) 0 (by simp; linarith))))
        hUf_open (hLens_Uf (hp_hit_mem a).1) hf_cd (hx_hit_eq a)
        (hHit_tr (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a))
        isOpen_interior (hx_hit_int a) (hrmax0 a) zero_lt_one
        ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => hFull_sub (hmem_Nfull u (interior_subset hu) v (by linarith)))
    exact ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg⟩
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDmer_bdry hDmer_avoid hDmer_shell using fun a : Fin N => hCap (x_hit a) (hx_hit_int a)
  -- Step 3: Uniform normal clearance radius `r_lo ∈ (0, 1)` off `f '' K_rem ∪ ⋃ a, range (H a)`.
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl)
      sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot :=
    ((hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hA0_disj_Ktot : ∀ u ∈ A, Ψ (euc2ProdToEuc4 (u, 0)) ∉ K_tot := by
    intro u huA hmem
    rcases hmem with ⟨p, hpKrem, hfp⟩ | hmemH
    · have hpS : p ∈ S_hit := ⟨hpKrem.1, u, huA, hfp⟩
      let a : Fin N := e ⟨p, hpS⟩
      have hpa : p_hit a = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hpS⟩)
      exact hpKrem.2 (Set.mem_iUnion.mpr ⟨a, hpa ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hmemH with ⟨a, ⟨⟨t, z⟩, hEq⟩⟩
      obtain ⟨u', hu'Int, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hEq_z : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (u', v) :=
        hFull_inj (hmem_Nfull u huA 0 (by simp; linarith))
          (hmem_Nfull u' (interior_subset hu'Int) v (by linarith [hr₀1 a]))
          (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [← hv_zero, norm_zero] at hv0
      exact lt_irrefl 0 hv0
  let r_cap : ℝ :=
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      min 1 ((Finset.univ.image r₀).min' (h.image r₀))
    else 1
  have hrcap0 : 0 < r_cap := by
    dsimp only [r_cap]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hr₀0 a
    · exact zero_lt_one
  have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcap_le_r0 : ∀ a : Fin N, r_cap ≤ r₀ a := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
  obtain ⟨r_lo, hrlo0, hrlo_lt_cap, hrlo_disj⟩ :=
    s32c_exists_normal_clearance_radius hUΨ_open hΨ_cd.continuousOn hA_cpt hrcap0
      (fun u hu v hv => hFull_sub (hmem_Nfull u hu v (by linarith))) hKtot_cl hA0_disj_Ktot
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_cap hrcap_le1
  -- Step 4: Global continuous radial push-out `P : C(M, M)` via `R2B_03B.r2b_chart_radial_pushout_box`!
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
    r2b_chart_radial_pushout_box hUΨ_open hΨ_cd hΨ_bij hA_cpt hA_ne hδu0 hrlo0 hrlo1 hε0 hFull_sub hFull_inj
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_N : B_box ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hP_img : ∀ x : M, P x = x ∨ P x ∈ Ψ '' N_full := fun x => by
    by_cases hx : x ∈ Ψ '' B_box
    · rcases hx with ⟨z, hzB, rfl⟩
      obtain ⟨t, _, htzB, hEq⟩ := hP_box z hzB
      exact Or.inr ⟨_, hB_sub_N htzB, hEq.symm⟩
    · exact Or.inl (hP_out x hx)
  -- Step 5: Glue `P ∘ H a` to `D_mer a` via `r2b_transverse_hit_meridian_cap_glue`!
  have hPatch_ex : ∀ a : Fin N, ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_patch) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
      Set.range D_patch ⊆ U_shell ∧
      Set.range D_patch ⊆ Ψ '' N_full ∪ Set.range (D_mer a) := fun a => by
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH0 : ∀ z : BoundaryS1, PH (0, z) = (P ∘ f) (p_hit a + ρ a • z.1) := fun z => by
      change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]
    have hPH1 : ∀ z : BoundaryS1, PH (1, z) =
        Ψ (euc2ProdToEuc4 (x_hit a, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      change P (H a (1, z)) = _
      rw [hH1 a z]
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hnv : ‖r₀ a • w.1‖ = r₀ a := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      have hrlo_le : r_lo ≤ ‖r₀ a • w.1‖ := by
        rw [hnv]; exact (hrlo_lt_cap.le).trans (hrcap_le_r0 a)
      have hle1e : ‖r₀ a • w.1‖ ≤ 1 + ε := by rw [hnv]; linarith [hr₀1 a]
      rw [hP_push (x_hit a) (hx_hitA a) (r₀ a • w.1) hrlo_le hle1e, hnv, smul_smul,
        div_mul_cancel₀ _ (hr₀0 a).ne']
    obtain ⟨D_patch, hDp_bdry, hDp_sub⟩ :=
      r2b_transverse_hit_meridian_cap_glue (f := P ∘ f) PH hPH0 hPH1 (D_mer a) (hDmer_bdry a)
    have hPH_range : ∀ (t : unitInterval) (z : BoundaryS1),
        ∃ u ∈ A, ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = Ψ (euc2ProdToEuc4 (u, v')) := fun t z => by
      obtain ⟨u, huInt, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have huA : u ∈ A := interior_subset huInt
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj u huA v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hv_le : ‖v‖ ≤ 1 + ε := hv1.trans ((hr₀1 a).trans (by linarith))
      refine ⟨u, huA, ((1 + ε) / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne']
      · change P (H a (t, z)) = _; rw [hHuv, hP_push u huA v hv_ge hv_le]
    have hPH_sub_Nfull : Set.range PH ⊆ Ψ '' N_full := by
      rintro _ ⟨⟨t, z⟩, rfl⟩
      obtain ⟨u, huA, v', hv', hEq⟩ := hPH_range t z
      exact ⟨euc2ProdToEuc4 (u, v'), hmem_Nfull u huA v' (by linarith), hEq.symm⟩
    have hPH_disj_A : Disjoint (Set.range PH) (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hEq⟩
      obtain ⟨u₁, hu₁, v₁, hv₁, hPH_eq⟩ := hPH_range t z
      have hv₂_le : ‖v₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hv₂
      have hz_eq : euc2ProdToEuc4 (u₁, v₁) = euc2ProdToEuc4 (u₂, v₂) :=
        hFull_inj (hmem_Nfull u₁ hu₁ v₁ (by linarith)) (hmem_Nfull u₂ hu₂ v₂ (by linarith))
          (hPH_eq.symm.trans hEq.symm)
      have hv_eq : v₁ = v₂ := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hv_eq] at hv₁; linarith
    refine ⟨D_patch, hDp_bdry, ?_, ?_, ?_⟩
    · exact (Disjoint.union_left (hDmer_avoid a)
        (Disjoint.union_right (hNfull_avoid.mono_left hPH_sub_Nfull) hPH_disj_A)).mono_left hDp_sub
    · exact hDp_sub.trans (Set.union_subset (hDmer_shell a) (hPH_sub_Nfull.trans hNfull_shell))
    · exact hDp_sub.trans (Set.union_subset Set.subset_union_right (hPH_sub_Nfull.trans Set.subset_union_left))
  choose D_patch hDp_bdry hDp_avoid hDp_shell hDp_img using hPatch_ex
  -- Step 6: Simultaneous cut-and-cap surgery on `P ∘ f` via `S32C_02.s32c_parabLens_cut_and_cap_many`!
  obtain ⟨f', hf'_cont, hf'_out, hf'_bdry, hf'_sub⟩ :=
    s32c_parabLens_cut_and_cap_many (P.continuous.comp_continuousOn hf_cont)
      hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono
        (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_patch hDp_bdry
  refine ⟨f', hf'_cont, ?_, ?_, ?_, N, D_mer, fun a => ⟨hDmer_avoid a, hDmer_shell a⟩, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hmem =>
      Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_N hmem)
  · rw [Set.disjoint_left]
    rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hK with hKa | hKA
      · rcases hP_img (f p) with hsame | hNf
        · dsimp only [Function.comp_apply] at hKa; rw [hsame] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpKrem.1, rfl⟩ hKa
        · exact Set.disjoint_left.mp hNfull_avoid hNf hKa
      · have hmiss : f p ∉ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) := by
          rintro ⟨_, ⟨⟨u, v⟩, ⟨huA, hvlt⟩, rfl⟩, hEq⟩
          exact hrlo_disj u huA v hvlt (Or.inl ⟨p, hpKrem, hEq.symm⟩)
        exact hP_clear (f p) hmiss hKA
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_avoid a) ha hK
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · dsimp only [Function.comp_apply]; rw [hsame]; exact hf_shell ⟨p, hpKrem.1, rfl⟩
      · exact hNfull_shell hNf
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact hDp_shell a ha
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · exact Or.inl (Or.inl ⟨p, hpKrem.1, hsame.symm⟩)
      · exact Or.inl (Or.inr hNf)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      rcases hDp_img a ha with hNf | hDm
      · exact Or.inl (Or.inr hNf)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, hDm⟩)

end SingleChartPushDown

/-! ## Section 2: Single-Torus Transverse Push-Down & Meridian Cap Surgery -/

section SingleTorusPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Rotated unit circle element `rotAngle2D t θ ∈ BoundaryS1`. -/
def s32cRotS1 (t : ℝ) (θ : BoundaryS1) : BoundaryS1 :=
  ⟨rotAngle2D t θ.1, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D]
    exact mem_sphere_zero_iff_norm.mp θ.2⟩

lemma s32cRotS1_continuous (θ : BoundaryS1) : Continuous (fun t : ℝ => s32cRotS1 t θ) := by
  refine Continuous.subtype_mk ?_ _
  have hEq : (fun t : ℝ => rotAngle2D t θ.1) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with
        | ⟨0, _⟩ => Real.cos t * θ.1 0 - Real.sin t * θ.1 1
        | ⟨1, _⟩ => Real.sin t * θ.1 0 + Real.cos t * θ.1 1) := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Uniform normal clearance radius `r_lo ∈ (0, r_cap)` keeping
`G '' (torusThickMap '' (torusPunctured2D × {‖v‖ < r_lo}))` disjoint from closed `K_tot`. -/
lemma s32c_exists_torus_normal_clearance_radius
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG) (hG_cont : ContinuousOn G UG)
    {r_cap : ℝ} (hrcap0 : 0 < r_cap)
    (hT_UG : ∀ q ∈ torusPunctured2D, ∀ v : Euc 2, ‖v‖ ≤ r_cap →
      torusThickMap q.1.1 q.2.1 v ∈ UG)
    {K_tot : Set M} (hKtot_cl : IsClosed K_tot)
    (hT0_disj : ∀ q ∈ torusPunctured2D, G (torusThickMap q.1.1 q.2.1 0) ∉ K_tot) :
    ∃ r_lo : ℝ, 0 < r_lo ∧ r_lo < r_cap ∧
      ∀ q ∈ torusPunctured2D, ∀ v : Euc 2, ‖v‖ < r_lo → G (torusThickMap q.1.1 q.2.1 v) ∉ K_tot := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hQ_cpt : IsCompact torusPunctured2D := by
    have hcl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact hcl.isCompact
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_cont : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let W_pre : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := mkT ⁻¹' (UG ∩ G ⁻¹' K_totᶜ)
  have hW_open : IsOpen W_pre :=
    (hG_cont.isOpen_inter_preimage hUG_open hKtot_cl.isOpen_compl).preimage hmkT_cont
  have hQ0_W : torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ W_pre := by
    rintro ⟨q, v⟩ ⟨hq, rfl⟩
    exact ⟨hT_UG q hq 0 (by simpa using hrcap0.le), hT0_disj q hq⟩
  obtain ⟨δ, hδ0, hδsub⟩ := (hQ_cpt.prod isCompact_singleton).exists_thickening_subset_open hW_open hQ0_W
  refine ⟨min (δ / 2) (r_cap / 2), lt_min (half_pos hδ0) (half_pos hrcap0),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrcap0), fun q hq v hv => ?_⟩
  have hvδ : ‖v‖ < δ := lt_of_lt_of_le hv ((min_le_left _ _).trans (half_lt_self hδ0).le)
  have hmem_th : (q, v) ∈ Metric.thickening δ (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(q, 0), ⟨hq, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
    exact hvδ
  exact (hδsub hmem_th).2

set_option maxHeartbeats 800000 in
/-- **Complete Single-Torus Transverse Push-Down & Meridian Cap Surgery (`s32c_single_torus_transverse_pushdown_cap`)**:
Exact punctured-torus twin of `s32c_single_chart_transverse_pushdown_cap`, combining
`R2B_03B.r2bTorusLocalMap`, `R2B_03B.r2b_transverse_hit_to_meridian_circle`,
`R2B_03B.r2b_torus_radial_pushout_box`, `R2B_03B.r2b_transverse_hit_meridian_cap_glue`, and
`S32C_02.s32c_parabLens_cut_and_cap_many` to clear `G '' modelPuncturedTorus4D` completely off
`parabLens2D` while fixing `parabLensBdry2D` and staying inside `U_shell \ K_avoid`! -/
theorem s32c_single_torus_transverse_pushdown_cap
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {η_Q ε : ℝ} (hηQ0 : 0 < η_Q) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hFull_sub : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG)
    (hFull_inj : Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNfull_avoid : Disjoint (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNoSeam : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      f p ≠ G (torusThickMap θ.1 φ.1 v.1))
    (hHit_strictQ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p)
    (hCap : ∀ θ φ : BoundaryS1,
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = G (torusThickMap θ.1 φ.1 ((1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D_mer ⊆ U_shell) :
    let N_full : Set Euc4 :=
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      ∃ (N : ℕ) (D_cap : Fin N → C(ClosedD2, M)),
        (∀ a : Fin N, Disjoint (Set.range (D_cap a)) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
          Set.range (D_cap a) ⊆ U_shell) ∧
        f' '' parabLens2D ⊆ f '' parabLens2D ∪ G '' N_full ∪ ⋃ a : Fin N, Set.range (D_cap a) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_cont : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let N_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hmem_Nfull : ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ N_full := fun θ φ hq v hv =>
    ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hmod_sub_Nfull : modelPuncturedTorus4D ⊆ N_full := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
    exact hmem_Nfull q.1 q.2 hq v.1 (by linarith [mem_closedBall_zero_iff.mp v.2])
  have hT_unpack_norm : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v := fun θ φ v hv => by
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])).2.1
  -- Local 4D chart helper around `(θ, φ)` with `Q(θ, φ) > 1/16 + η_Q`:
  have hLocChart : ∀ (θ φ : BoundaryS1),
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      let V_ang : Set (Euc 2) := {u : Euc 2 | 1 / 16 + η_Q <
        ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2}
      let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
      IsOpen V_ang ∧ (0 : Euc 2) ∈ V_ang ∧ IsOpen U_loc ∧ euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) ∧
      (∀ u ∈ V_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D ∧
        r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v ∧
        euc2ProdToEuc4 (u, v) ∈ U_loc) := by
    intro θ φ hQ
    let V_ang : Set (Euc 2) := {u : Euc 2 | 1 / 16 + η_Q <
      ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2}
    let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
    have hV_open : IsOpen V_ang :=
      isOpen_lt continuous_const
        (((((continuous_subtype_val.comp ((s32cRotS1_continuous θ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).sub continuous_const).norm).pow 2).add
          ((((continuous_subtype_val.comp ((s32cRotS1_continuous φ).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).sub continuous_const).norm).pow 2))
    have h0_V : (0 : Euc 2) ∈ V_ang := by
      simpa [V_ang, s32cRotS1, rotAngle2D_zero] using hQ
    have hUloc_open : IsOpen U_loc := hUG_open.preimage (contDiff_r2bTorusLocalMap θ φ).continuous
    have h0_UG : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) ∈ UG := by
      rw [r2bTorusLocalMap_zero_left]
      exact hFull_sub (hmem_Nfull θ φ (by show (1 / 16 : ℝ) ≤ _; linarith) 0 (by simp; linarith))
    have hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc :=
      hG_cd.comp (contDiff_r2bTorusLocalMap θ φ).contMDiff.contMDiffOn (fun _ hz => hz)
    have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) := by
      have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by
        ext i; fin_cases i <;> rfl
      rw [hz0_eq]
      set e := chartAt Euc4 (G (r2bTorusLocalMap θ φ 0))
      have heG_diff : DifferentiableAt ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0) := by
        have h0' : r2bTorusLocalMap θ φ 0 ∈ UG := by rwa [← hz0_eq]
        have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
          contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        exact (contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (hG_cd.contMDiffAt (hUG_open.mem_nhds h0')))).differentiableAt (by simp)
      have hloc_diff : DifferentiableAt ℝ (r2bTorusLocalMap θ φ) 0 :=
        (contDiff_r2bTorusLocalMap θ φ).differentiable (by simp) 0
      have hcomp_eq : fderiv ℝ (e ∘ (G ∘ r2bTorusLocalMap θ φ)) 0 =
          (fderiv ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ φ) 0) :=
        fderiv_comp (0 : Euc4) heG_diff hloc_diff
      rw [hcomp_eq]
      exact (hG_bij _ (by rwa [← hz0_eq])).comp (r2bTorusLocalMap_bij_fderiv_zero θ φ)
    refine ⟨hV_open, h0_V, hUloc_open, h0_UG, hcd, hbij, fun u hu v hv => ?_⟩
    have hq_mem : (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D := by
      show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q < _ from hu]
    have hEq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) =
        torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v := by
      unfold r2bTorusLocalMap s32cRotS1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hq_mem, hEq, ?_⟩
    change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) ∈ UG
    rw [hEq]
    exact hFull_sub (hmem_Nfull _ _ hq_mem v (by linarith))
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  -- Step 1: Collect core hit locus `S_hit ⊆ parabLensInt2D` and prove it is finite!
  let S_hit : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧ f p = G (torusThickMap θ.1 φ.1 0)}
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨torusThickMap θ.1 φ.1 0, hmem_Nfull θ φ hq 0 (by simp; linarith), hfp.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs
        have hsq : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hShit_cl : IsClosed S_hit := by
    have hQ_cpt : IsCompact torusPunctured2D :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    have hT0_cpt : IsCompact (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hQ_cpt.prod isCompact_singleton).image hmkT_cont
    have hT0_sub : mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, rfl⟩, rfl⟩; exact hmem_Nfull q.1 q.2 hq 0 (by simp; linarith)
    have hCore_cl : IsClosed (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hT0_cpt.image_of_continuousOn (hG_cd.continuousOn.mono (hT0_sub.trans hFull_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_hit, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, θ, φ, hq, hfp⟩
        exact ⟨hp, torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hfp.symm⟩
      · rintro ⟨hp, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, rfl⟩, rfl⟩, hfp⟩
        exact ⟨hp, θ, φ, hq, hfp.symm⟩
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl
  have hShit_cpt : IsCompact S_hit := isCompact_parabLens2D.of_isClosed_subset hShit_cl (fun _ h => h.1)
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    have hpInt : p ∈ parabLensInt2D := hShit_int ⟨hpL, θ, φ, hq, hfp⟩
    have hQ : 1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 :=
      hHit_strictQ p hpL θ φ hq hfp
    obtain ⟨hV_open, h0_V, hUloc_open, h0_loc, hloc_cd, hloc_bij, hloc_mem⟩ := hLocChart θ φ hQ
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    have hfp_loc : f p = (G ∘ r2bTorusLocalMap θ φ) (euc2ProdToEuc4 (0, 0)) := by
      change f p = G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf hpL) hf_cd hfp_loc (hHit_tr p hpL θ φ hq hfp)
        hV_open h0_V (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hloc_mem u hu v hv).2.2)
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, θ', φ', hq', hfq⟩
    obtain ⟨u, huV, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    obtain ⟨huq, hloc_eq, _⟩ := hloc_mem u huV v (hv1.trans hr₀1)
    have hfq_t : f q = G (torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v) := by
      simpa [Function.comp_apply, hloc_eq] using hfquv
    have hz_eq : torusThickMap θ'.1 φ'.1 0 = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v :=
      hFull_inj (hmem_Nfull θ' φ' hq' 0 (by simp; linarith))
        (hmem_Nfull _ _ huq v (by linarith [hr₀1]))
        (hfq.symm.trans hfq_t)
    have hv_zero : (0 : Euc 2) = v := by
      have h1 := congrArg r2bTorusUnpackV hz_eq
      rw [hT_unpack_norm θ' φ' 0 (by simp; linarith),
        hT_unpack_norm _ _ v (by linarith [hr₀1])] at h1
      exact h1
    rw [← hv_zero, norm_zero] at hv0
    exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt hShit_iso
  -- Step 2: Enumerate hits `p_hit : Fin N → Euc 2`, extract local homotopies `H a` and caps `D_mer a`.
  let e := hShit_fin.equivFin
  let N : ℕ := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_hit_inj : Function.Injective p_hit := fun a b h => e.symm.injective (Subtype.ext h)
  have hp_hit_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => (e.symm a).2
  have hp_hit_int : ∀ a : Fin N, p_hit a ∈ parabLensInt2D := fun a => hShit_int (hp_hit_mem a)
  choose θ_hit φ_hit hq_hit hfp_hit using fun a : Fin N => (hp_hit_mem a).2
  have hQ_hit : ∀ a : Fin N,
      1 / 16 + η_Q < ‖(θ_hit a).1 - torusBaseE0‖ ^ 2 + ‖(φ_hit a).1 - torusBaseE0‖ ^ 2 := fun a =>
    hHit_strictQ (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a)
  obtain ⟨r_max, hrmax0, hrmax_int, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_hit_inj isOpen_parabLensInt2D hp_hit_int
  have hLocal : ∀ a : Fin N,
      ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1,
          H (1, z) = G (torusThickMap (θ_hit a).1 (φ_hit a).1
            (r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ (t : unitInterval) (z : BoundaryS1),
          ∃ θ φ : BoundaryS1,
            1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
            ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = G (torusThickMap θ.1 φ.1 v)) := fun a => by
    obtain ⟨hV_open, h0_V, hUloc_open, h0_loc, hloc_cd, hloc_bij, hloc_mem⟩ :=
      hLocChart (θ_hit a) (φ_hit a) (hQ_hit a)
    have hfp_loc : f (p_hit a) = (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (euc2ProdToEuc4 (0, 0)) := by
      change f (p_hit a) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp_hit a
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf (hp_hit_mem a).1) hf_cd hfp_loc
        (hHit_tr (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a))
        hV_open h0_V (hrmax0 a) zero_lt_one
        ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => (hloc_mem u hu v hv).2.2)
    refine ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, fun z => ?_, fun t z => ?_⟩
    · rw [hH1 z]; change G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _))) = _
      rw [r2bTorusLocalMap_zero_left]
    · obtain ⟨u, huV, v, hv0, hv1, hHuv⟩ := hHimg t z
      obtain ⟨_, hloc_eq, _⟩ := hloc_mem u huV v (hv1.trans hr₀1)
      refine ⟨s32cRotS1 (u 0) (θ_hit a), s32cRotS1 (u 1) (φ_hit a), (show 1 / 16 + η_Q < _ from huV).le,
        v, hv0, hv1, ?_⟩
      simpa [Function.comp_apply, hloc_eq] using hHuv
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDmer_bdry hDmer_avoid hDmer_shell using fun a : Fin N => hCap (θ_hit a) (φ_hit a) (hQ_hit a)
  -- Step 3: Uniform normal clearance radius `r_lo ∈ (0, 1)` off `f '' K_rem ∪ ⋃ a, range (H a)`.
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl)
      sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot :=
    ((hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hT0_disj_Ktot : ∀ q ∈ torusPunctured2D, G (torusThickMap q.1.1 q.2.1 0) ∉ K_tot := by
    intro q hq hmem
    rcases hmem with ⟨p, hpKrem, hfp⟩ | hmemH
    · have hpS : p ∈ S_hit := ⟨hpKrem.1, q.1, q.2, hq, hfp⟩
      let a : Fin N := e ⟨p, hpS⟩
      have hpa : p_hit a = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hpS⟩)
      exact hpKrem.2 (Set.mem_iUnion.mpr ⟨a, hpa ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hmemH with ⟨a, ⟨⟨t, z⟩, hEq⟩⟩
      obtain ⟨θ', φ', hQ', v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hq' : (θ', φ') ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hz_eq : torusThickMap q.1.1 q.2.1 0 = torusThickMap θ'.1 φ'.1 v :=
        hFull_inj (hmem_Nfull q.1 q.2 hq 0 (by simp; linarith))
          (hmem_Nfull θ' φ' hq' v (by linarith [hr₀1 a]))
          (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v := by
        have h1 := congrArg r2bTorusUnpackV hz_eq
        rw [hT_unpack_norm q.1 q.2 0 (by simp; linarith),
          hT_unpack_norm θ' φ' v (by linarith [hr₀1 a])] at h1
        exact h1
      rw [← hv_zero, norm_zero] at hv0
      exact lt_irrefl 0 hv0
  let r_cap : ℝ :=
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      min 1 ((Finset.univ.image r₀).min' (h.image r₀))
    else 1
  have hrcap0 : 0 < r_cap := by
    dsimp only [r_cap]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hr₀0 a
    · exact zero_lt_one
  have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcap_le_r0 : ∀ a : Fin N, r_cap ≤ r₀ a := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
  obtain ⟨r_lo, hrlo0, hrlo_lt_cap, hrlo_disj⟩ :=
    s32c_exists_torus_normal_clearance_radius hUG_open hG_cd.continuousOn hrcap0
      (fun q hq v hv => hFull_sub (hmem_Nfull q.1 q.2 hq v (by linarith))) hKtot_cl hT0_disj_Ktot
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_cap hrcap_le1
  -- Step 4: Global continuous torus radial push-out `P : C(M, M)` via `R2B_03B.r2b_torus_radial_pushout_box`!
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
    r2b_torus_radial_pushout_box hUG_open hG_cd hG_bij hηQ0 hrlo0 hrlo1 hε0 hε1 hFull_sub hFull_inj
  let B_tor : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_N : B_tor ⊆ N_full := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, _, hv2⟩, rfl⟩
    exact hmem_Nfull q.1 q.2 (by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq]) v hv2
  have hP_img : ∀ x : M, P x = x ∨ P x ∈ G '' N_full := fun x => by
    by_cases hx : x ∈ G '' B_tor
    · rcases hx with ⟨z, hzB, rfl⟩
      obtain ⟨_, t, _, htzB, hEq⟩ := hP_box z hzB
      exact Or.inr ⟨_, hB_sub_N htzB, hEq.symm⟩
    · exact Or.inl (hP_out x hx)
  -- Step 5: Glue `P ∘ H a` to `D_mer a`!
  have hPatch_ex : ∀ a : Fin N, ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_patch) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
      Set.range D_patch ⊆ U_shell ∧
      Set.range D_patch ⊆ G '' N_full ∪ Set.range (D_mer a) := fun a => by
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH0 : ∀ z : BoundaryS1, PH (0, z) = (P ∘ f) (p_hit a + ρ a • z.1) := fun z => by
      change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]
    have hPH1 : ∀ z : BoundaryS1, PH (1, z) =
        (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a))
          (euc2ProdToEuc4 (0, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      change P (H a (1, z)) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _)))
      rw [hH1 a z, r2bTorusLocalMap_zero_left]
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hnv : ‖r₀ a • w.1‖ = r₀ a := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      have hrlo_le : r_lo ≤ ‖r₀ a • w.1‖ := by
        rw [hnv]; exact hrlo_lt_cap.le.trans (hrcap_le_r0 a)
      have hle1e : ‖r₀ a • w.1‖ ≤ 1 + ε := by rw [hnv]; linarith [hr₀1 a]
      rw [hP_push (θ_hit a) (φ_hit a) (hQ_hit a).le (r₀ a • w.1) hrlo_le hle1e, hnv, smul_smul,
        div_mul_cancel₀ _ (hr₀0 a).ne']
    have hDmer_loc : ∀ z : BoundaryS1, D_mer a (boundaryS1ToD2 z) =
        (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (euc2ProdToEuc4 (0, (1 + ε) • z.1)) := fun z => by
      change D_mer a (boundaryS1ToD2 z) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _)))
      rw [r2bTorusLocalMap_zero_left]; exact hDmer_bdry a z
    obtain ⟨D_patch, hDp_bdry, hDp_sub⟩ :=
      r2b_transverse_hit_meridian_cap_glue (f := P ∘ f) PH hPH0 hPH1 (D_mer a) hDmer_loc
    have hPH_range : ∀ (t : unitInterval) (z : BoundaryS1),
        ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
          ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = G (torusThickMap θ.1 φ.1 v') := fun t z => by
      obtain ⟨θ, φ, hQ, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hq_mem : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj (θ, φ) hq_mem v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hv_le : ‖v‖ ≤ 1 + ε := hv1.trans ((hr₀1 a).trans (by linarith))
      refine ⟨θ, φ, hq_mem, ((1 + ε) / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne']
      · change P (H a (t, z)) = _; rw [hHuv, hP_push θ φ hQ v hv_ge hv_le]
    have hPH_sub_Nfull : Set.range PH ⊆ G '' N_full := by
      rintro _ ⟨⟨t, z⟩, rfl⟩
      obtain ⟨θ, φ, hq, v', hv', hEq⟩ := hPH_range t z
      exact ⟨torusThickMap θ.1 φ.1 v', hmem_Nfull θ φ hq v' (by linarith), hEq.symm⟩
    have hPH_disj_mod : Disjoint (Set.range PH) (G '' modelPuncturedTorus4D) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
      obtain ⟨θ₁, φ₁, hq₁, v₁, hv₁, hPH_eq⟩ := hPH_range t z
      have hv₂_le : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
      have hz_eq : torusThickMap θ₁.1 φ₁.1 v₁ = torusThickMap θ₂.1 φ₂.1 v₂.1 :=
        hFull_inj (hmem_Nfull θ₁ φ₁ hq₁ v₁ (by linarith)) (hmem_Nfull θ₂ φ₂ hq₂ v₂.1 (by linarith))
          (hPH_eq.symm.trans hEq.symm)
      have hv_eq : v₁ = v₂.1 := by
        have h1 := congrArg r2bTorusUnpackV hz_eq
        rw [hT_unpack_norm θ₁ φ₁ v₁ (by linarith), hT_unpack_norm θ₂ φ₂ v₂.1 (by linarith)] at h1
        exact h1
      rw [hv_eq] at hv₁; linarith
    refine ⟨D_patch, hDp_bdry, ?_, ?_, ?_⟩
    · exact (Disjoint.union_left (hDmer_avoid a)
        (Disjoint.union_right (hNfull_avoid.mono_left hPH_sub_Nfull) hPH_disj_mod)).mono_left hDp_sub
    · exact hDp_sub.trans (Set.union_subset (hDmer_shell a) (hPH_sub_Nfull.trans hNfull_shell))
    · exact hDp_sub.trans (Set.union_subset Set.subset_union_right (hPH_sub_Nfull.trans Set.subset_union_left))
  choose D_patch hDp_bdry hDp_avoid hDp_shell hDp_img using hPatch_ex
  -- Step 6: Simultaneous cut-and-cap surgery on `P ∘ f`!
  obtain ⟨f', hf'_cont, hf'_out, hf'_bdry, hf'_sub⟩ :=
    s32c_parabLens_cut_and_cap_many (P.continuous.comp_continuousOn hf_cont)
      hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono
        (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_patch hDp_bdry
  refine ⟨f', hf'_cont, ?_, ?_, ?_, N, D_mer, fun a => ⟨hDmer_avoid a, hDmer_shell a⟩, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hmem =>
      Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_N hmem)
  · rw [Set.disjoint_left]
    rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hK with hKa | hKM
      · rcases hP_img (f p) with hsame | hNf
        · dsimp only [Function.comp_apply] at hKa; rw [hsame] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpKrem.1, rfl⟩ hKa
        · exact Set.disjoint_left.mp hNfull_avoid hNf hKa
      · refine hP_clear (f p) (fun θ φ v hcond hq hEq => ?_) hKM
        rcases hcond with hQlt | hvlt
        · exact hNoSeam p hpKrem.1 θ φ v hq hQlt hEq
        · exact hrlo_disj (θ, φ) hq v.1 hvlt (Or.inl ⟨p, hpKrem, hEq⟩)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_avoid a) ha hK
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · dsimp only [Function.comp_apply]; rw [hsame]; exact hf_shell ⟨p, hpKrem.1, rfl⟩
      · exact hNfull_shell hNf
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact hDp_shell a ha
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · exact Or.inl (Or.inl ⟨p, hpKrem.1, hsame.symm⟩)
      · exact Or.inl (Or.inr hNf)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      rcases hDp_img a ha with hNf | hDm
      · exact Or.inl (Or.inr hNf)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, hDm⟩)

end SingleTorusPushDown

/-! ## Section 3: Finite-Shell Finiteness, Step C → `03D1B`/`03D2B1` Plug-In, & Iterative Driver -/

section StepCToStepDPlugIn

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Finite Stage-1 + Stage-2 Labels Meeting the `(9/20)`-Shell (`s32c_finite_stage1_stage2_in_shell`)**:
For EVERY anchor `p₀ : M`, only finitely many labels `l : Qv.Q.S.κ` have
`(S1.T l).stage.toThickened.thickening ∪ (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier)`
meeting the closed `(9/20)`-shell `{y | dist (r p₀) (r y) ≤ (9/20) * extra05_r2WhitRadius η_fill (r p₀)}`. -/
theorem s32c_finite_stage1_stage2_in_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (p₀ : M) :
    {l : Qv.Q.S.κ |
      (((S1.T l).stage.toThickened.thickening ∪
          (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier)) ∩
        {y : M | dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty}.Finite := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  exact (s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1).finite_nonempty_inter_compact
    (v6attack_isCompact_closedShell hr_proper (extra05_r2WhitRadius η_fill) (9 / 20 : ℝ) p₀)

/-- **Direct Step C → Step D (`03D1B` + `03D2B1`) Plug-In Theorem (`s32c_stepC_shell_resmooth_and_height_cut`)**:
Takes ANY continuous Step C map `f_core` on `parabLens2D` matching `Φ_col` on `parabLensBdry2D`,
avoiding `s32cStage1Obstacle Qv hLift S1 S2_r1`, strictly inside the `(9/20)`-shell around `p₀`,
and satisfying the `03D2B1` height-cut clearances (`h ≤ 1 → ∉ K_bB`, `1 ≤ h → ∉ K_MB`), and plugs
it DIRECTLY into `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0` (`c = 9/20, L = 1/12`),
returning a smooth `FramedWhitneyDiscOnCollar4D r (extra05_r2WhitRadius η_fill) (v0Stage4Obs_noCapBdy Qv) ρ_c Φ_col`
carrying:
- exact `(9/20)`-shell control on the entire 4D thickening + `HasControlDiameter r (extra05_r2WhitRadius η_fill)`,
- disjointness from ALL `S1.T l`, ALL `S2_r1.GA/GB l j .bodyCarrier`, ALL `outerCollar l`, AND
  ALL retained Whitney cores `retainedCore l`,
- full band-margin transversality against arbitrary `surf`, `P_pts`, `curve`,
- BOTH height-cut clearances (`h ≤ 1 → W.wCore p ∉ K_bB`, `1 ≤ h → W.wCore p ∉ K_MB`), AND
- literal `hDisc_open_slope_off_capBdy` (`03D2B1.v6attack_slope_zero_of_height_cut`)! -/
theorem s32c_stepC_shell_resmooth_and_height_cut
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    {p₀ : M}
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {K_bB K_MB : Set M} (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hf_lo : ∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → f_core p ∉ K_bB)
    (hf_hi : ∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → f_core p ∉ K_MB)
    {Q : Set M} (hQ_closed : IsClosed Q)
    (hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q)
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c_idx, IsCompact (K_c c_idx))
    (hcurve_sm : ∀ c_idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c_idx)) :
    ∃ (W : FramedWhitneyDiscOnCollar4D r (extra05_r2WhitRadius η_fill)
        (v0Stage4Obs_noCapBdy Qv) ρ_c Φ_col) (τ : ℝ),
      (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
        dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
      HasControlDiameter r (extra05_r2WhitRadius η_fill) (W.wCore '' parabLens2D) ∧
      (∀ l, Disjoint (W.wCore '' parabLens2D) (S1.T l).stage.toThickened.thickening) ∧
      (∀ l j, Disjoint (W.wCore '' parabLens2D)
        ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)) ∧
      (∀ l, Disjoint (W.wCore '' parabLens2D) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ l, Disjoint (W.wCore '' parabLens2D)
        ((Qv.Q.S.whitney l).core '' {u : ClosedD2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(u : Euc 2) - (S1.C l).u j‖})) ∧
      1 - W.ε ^ 2 / 4 < τ ∧ τ < 1 - W.ε ^ 2 / 8 ∧
      34 * W.lam_box < (3 / 4 : ℝ) * W.ε ∧ 81 * W.lam_box < ρ_c / 8 ∧
      (∀ j : Fin B_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p u) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ, W.wCore p ∉ P_pts) ∧
      (∀ c_idx : Fin C_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
        ∀ s ∈ K_c c_idx, W.wCore p ≠ curve c_idx s) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        p ∉ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ → W.wCore p ∉ Q) ∧
      (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → W.wCore p ∉ K_bB) ∧
      (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → W.wCore p ∉ K_MB) ∧
      (∀ p_q ∈ parabLensInt2D, W.wCore p_q ∈ K_MB →
        ∃ c : ℝ, |p_q 0 + c| < 1 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), s])) ∉ K_bB) := by
  let P_lo : Set (Euc 2) := {p ∈ parabLens2D | p 1 - (p 0 ^ 2 - 1) ≤ 1}
  let P_hi : Set (Euc 2) := {p ∈ parabLens2D | 1 ≤ p 1 - (p 0 ^ 2 - 1)}
  have hPlo_cpt : IsCompact P_lo :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const))
          continuous_const))
      (fun _ hp => hp.1)
  have hPhi_cpt : IsCompact P_hi :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter
        (isClosed_le continuous_const
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const))))
      (fun _ hp => hp.1)
  have hfPlo_cpt : IsCompact (f_core '' P_lo) :=
    hPlo_cpt.image_of_continuousOn (hf_cont.mono (by exact fun _ hp => hp.1))
  have hfPhi_cpt : IsCompact (f_core '' P_hi) :=
    hPhi_cpt.image_of_continuousOn (hf_cont.mono (by exact fun _ hp => hp.1))
  obtain ⟨δ_lo, hδlo0, hδlo⟩ := s32c_compact_closed_pos_dist hfPlo_cpt hKbB_cl
    (Set.disjoint_left.mpr <| by rintro _ ⟨p, hp, rfl⟩ hK; exact hf_lo p hp.1 hp.2 hK)
  obtain ⟨δ_hi, hδhi0, hδhi⟩ := s32c_compact_closed_pos_dist hfPhi_cpt hKMB_cl
    (Set.disjoint_left.mpr <| by rintro _ ⟨p, hp, rfl⟩ hK; exact hf_hi p hp.1 hp.2 hK)
  let δ_C0 : ℝ := min δ_lo δ_hi
  have hδC0 : 0 < δ_C0 := lt_min hδlo0 hδhi0
  obtain ⟨W_obs, τ, hW_shell, hτ1, hτ2, hlam1, hlam2, htr, hpts, hcrv, hQband, _, hC0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
      (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      (s32c_stage1Obstacle_isClosed Qv hLift S1 S2_r1)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hf_cont hf_bdry hf_disj hf_shell hδC0
      hQ_closed hQ_col_clear hsurf_sm hP_fin hKc_cpt hcurve_sm
  let W : FramedWhitneyDiscOnCollar4D r (extra05_r2WhitRadius η_fill)
      (v0Stage4Obs_noCapBdy Qv) ρ_c Φ_col :=
    r2b_repackage_whitney_disc W_obs
      (subset_union_left.trans subset_union_left) W_obs.small
  have hW_core_sub : W.wCore '' parabLens2D ⊆ W_obs.Ψ_W '' Metric.thickening W_obs.r_W parabLens4D := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W_obs.hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  have hW_disj_obs : Disjoint (W.wCore '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) :=
    W_obs.disj_K.mono_left hW_core_sub
  have hW_lo : ∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → W.wCore p ∉ K_bB := fun p hp hle hmem => by
    have h1 := hδlo (f_core p) ⟨p, ⟨hp, hle⟩, rfl⟩ (W.wCore p) hmem
    have h2 : dist (W.wCore p) (f_core p) < δ_C0 := hC0 p hp
    rw [dist_comm] at h2
    linarith [min_le_left δ_lo δ_hi]
  have hW_hi : ∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → W.wCore p ∉ K_MB := fun p hp hge hmem => by
    have h1 := hδhi (f_core p) ⟨p, ⟨hp, hge⟩, rfl⟩ (W.wCore p) hmem
    have h2 : dist (W.wCore p) (f_core p) < δ_C0 := hC0 p hp
    rw [dist_comm] at h2
    linarith [min_le_right δ_lo δ_hi]
  refine ⟨W, τ, hW_shell,
    v6attack_hasControlDiameter_of_shell_lip (by norm_num : (0 : ℝ) < 9 / 20)
      (by norm_num : (0 : ℝ) ≤ 1 / 12) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      (fun y hy => hW_shell y (hW_core_sub hy)),
    fun l => hW_disj_obs.mono_right (fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))),
    fun l j => hW_disj_obs.mono_right (by
      rintro y (hy | hy)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inl (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩)),
    fun l => hW_disj_obs.mono_right (s32c_outerCollar_subset_stage1Obstacle Qv hLift S1 S2_r1 l),
    fun l => hW_disj_obs.mono_right (by
      rintro _ ⟨u, hu, rfl⟩; exact s32c_retainedCore_subset_stage1Obstacle Qv hLift S1 S2_r1 l u hu),
    hτ1, hτ2, hlam1, hlam2, htr, hpts, hcrv, hQband, hW_lo, hW_hi,
    fun p_q hpq hMB => by
      refine ⟨0, by simpa using hpq.1, fun s hs => ?_⟩
      have hlt1 : p_q 1 - (p_q 0 ^ 2 - 1) < 1 := by
        by_contra hge; push Not at hge
        exact hW_hi p_q (parabLensInt2D_subset_parabLens2D hpq) hge hMB
      let q := parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), s])
      have hq0 : q 0 = p_q 0 := by simp [q, parabGuidingArcDiffeo]
      have hq1 : q 1 = p_q 0 ^ 2 - 1 + s * (p_q 1 - (p_q 0 ^ 2 - 1)) := by
        simp [q, parabGuidingArcDiffeo]
      have hL_nn : 0 ≤ p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
      have hq_lens : q ∈ parabLens2D :=
        ⟨by rw [hq0]; exact hpq.1.le,
         by rw [hq0, hq1]; nlinarith [hs.1],
         by rw [hq0, hq1]; nlinarith [hs.2, hpq.2.2]⟩
      have hq_h : q 1 - (q 0 ^ 2 - 1) ≤ 1 := by
        rw [hq0, hq1]; nlinarith [hs.1, hs.2, hlt1, hL_nn]
      exact hW_lo q hq_lens hq_h⟩

omit [SecondCountableTopology M] in
/-- **Finite-Step Sequential Push-Down & `03D1B` `C⁰`-Close Re-Smoothing Driver (`s32c_finite_pushdown_resmooth_induction`)**:
Iterates `N` sequential push-down + `C⁰`-close re-smoothing steps over closed piece obstacles
`Obs : Fin N → Set M` inside the `(c, L)`-shell (`2*c + c*L ≤ 1`), accumulating the union of
cleared obstacles `K₀ ∪ ⋃ k, Obs k` while preserving `parabLensBdry2D`, the open `(c, L)`-shell,
and BOTH `03D2B1` height-cut clearances (`K_bB`, `K_MB`) at every single step! -/
theorem s32c_finite_pushdown_resmooth_induction
    (hr : Continuous r)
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
    {K₀ : Set M} (hK₀_cl : IsClosed K₀)
    (hΦ_disj0 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K₀)
    {N : ℕ} (Obs : Fin N → Set M)
    (hObs_cl : ∀ k : Fin N, IsClosed (Obs k))
    (hΦ_disj_obs : ∀ k : Fin N, Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (Obs k))
    {K_bB K_MB : Set M} (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    {f₀ : Euc 2 → M}
    (hf₀_cont : ContinuousOn f₀ parabLens2D)
    (hf₀_bdry : ∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₀_disj : Disjoint (f₀ '' parabLens2D) K₀)
    (hf₀_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₀ p)) < c * η_r2W (r p₀))
    (hf₀_lo : ∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → f₀ p ∉ K_bB)
    (hf₀_hi : ∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → f₀ p ∉ K_MB)
    -- Step engine: from a smooth `FramedWhitneyDiscOnCollar4D` avoiding `K_acc` (closed), push off `Obs k`!
    (hStep : ∀ (k : Fin N) (K_acc : Set M),
      IsClosed K_acc →
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc →
      ∀ (W : FramedWhitneyDiscOnCollar4D r η_r2W K_acc ρ_c Φ_col),
        (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D, dist (r p₀) (r y) < c * η_r2W (r p₀)) →
        (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → W.wCore p ∉ K_bB) →
        (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → W.wCore p ∉ K_MB) →
        ∃ f_next : Euc 2 → M,
          ContinuousOn f_next parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f_next p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f_next '' parabLens2D) (K_acc ∪ Obs k) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f_next p)) < c * η_r2W (r p₀)) ∧
          (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → f_next p ∉ K_bB) ∧
          (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → f_next p ∉ K_MB)) :
    ∃ f_fin : Euc 2 → M,
      ContinuousOn f_fin parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_fin p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_fin '' parabLens2D) (K₀ ∪ ⋃ k : Fin N, Obs k) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_fin p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → f_fin p ∉ K_bB) ∧
      (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → f_fin p ∉ K_MB) := by
  let P_lo : Set (Euc 2) := {p ∈ parabLens2D | p 1 - (p 0 ^ 2 - 1) ≤ 1}
  let P_hi : Set (Euc 2) := {p ∈ parabLens2D | 1 ≤ p 1 - (p 0 ^ 2 - 1)}
  have hPlo_cpt : IsCompact P_lo :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const))
          continuous_const))
      (fun _ hp => hp.1)
  have hPhi_cpt : IsCompact P_hi :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter
        (isClosed_le continuous_const
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const))))
      (fun _ hp => hp.1)
  -- Helper: smooth any continuous `f_cur` avoiding closed `K_acc` via `03D1B` preserving `K_bB, K_MB`!
  have hResmooth : ∀ (K_acc : Set M), IsClosed K_acc →
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc →
      ∀ (f_cur : Euc 2 → M),
        ContinuousOn f_cur parabLens2D →
        (∀ p ∈ parabLensBdry2D, f_cur p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f_cur '' parabLens2D) K_acc →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_cur p)) < c * η_r2W (r p₀)) →
        (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → f_cur p ∉ K_bB) →
        (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → f_cur p ∉ K_MB) →
        ∃ W : FramedWhitneyDiscOnCollar4D r η_r2W K_acc ρ_c Φ_col,
          (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → W.wCore p ∉ K_bB) ∧
          (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → W.wCore p ∉ K_MB) := by
    intro K_acc hKacc_cl hΦ_acc f_cur hf_c hf_b hf_d hf_s hf_l hf_h
    obtain ⟨δ_lo, hδlo0, hδlo⟩ := s32c_compact_closed_pos_dist
      (hPlo_cpt.image_of_continuousOn (hf_c.mono (by exact fun _ hp => hp.1))) hKbB_cl
      (Set.disjoint_left.mpr <| by rintro _ ⟨p, hp, rfl⟩ hK; exact hf_l p hp.1 hp.2 hK)
    obtain ⟨δ_hi, hδhi0, hδhi⟩ := s32c_compact_closed_pos_dist
      (hPhi_cpt.image_of_continuousOn (hf_c.mono (by exact fun _ hp => hp.1))) hKMB_cl
      (Set.disjoint_left.mpr <| by rintro _ ⟨p, hp, rfl⟩ hK; exact hf_h p hp.1 hp.2 hK)
    obtain ⟨W, _, hW_sh, _, _, _, _, _, _, _, _, _, hC0⟩ :=
      v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip
        hKacc_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_acc hΦ_shell
        hf_c hf_b hf_d hf_s (lt_min hδlo0 hδhi0)
        isClosed_empty (fun _ _ _ => id)
        (B_pr := 0) (surf := Fin.elim0) (fun j => Fin.elim0 j)
        Set.finite_empty (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    refine ⟨W, hW_sh, fun p hp hle hmem => ?_, fun p hp hge hmem => ?_⟩
    · have h1 := hδlo (f_cur p) ⟨p, ⟨hp, hle⟩, rfl⟩ (W.wCore p) hmem
      have h2 := hC0 p hp; rw [dist_comm] at h2; linarith [min_le_left δ_lo δ_hi]
    · have h1 := hδhi (f_cur p) ⟨p, ⟨hp, hge⟩, rfl⟩ (W.wCore p) hmem
      have h2 := hC0 p hp; rw [dist_comm] at h2; linarith [min_le_right δ_lo δ_hi]
  -- Induction on `m ≤ N` accumulating `K_acc m := K₀ ∪ ⋃ (k : Fin N) (_ : k.1 < m), Obs k`:
  suffices hInd : ∀ m : ℕ, m ≤ N →
      ∃ f_m : Euc 2 → M,
        ContinuousOn f_m parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_m p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f_m '' parabLens2D) (K₀ ∪ ⋃ (k : Fin N) (_ : k.1 < m), Obs k) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_m p)) < c * η_r2W (r p₀)) ∧
        (∀ p ∈ parabLens2D, p 1 - (p 0 ^ 2 - 1) ≤ 1 → f_m p ∉ K_bB) ∧
        (∀ p ∈ parabLens2D, 1 ≤ p 1 - (p 0 ^ 2 - 1) → f_m p ∉ K_MB) by
    obtain ⟨f_fin, hc', hb', hd', hs', hl', hh'⟩ := hInd N le_rfl
    refine ⟨f_fin, hc', hb', hd'.mono_right ?_, hs', hl', hh'⟩
    refine Set.union_subset_union_right K₀ ?_
    rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨k.2, hk⟩⟩
  intro m hm
  induction m with
  | zero =>
    refine ⟨f₀, hf₀_cont, hf₀_bdry, ?_, hf₀_shell, hf₀_lo, hf₀_hi⟩
    simpa using hf₀_disj
  | succ m ih =>
    obtain ⟨f_m, hf_c, hf_b, hf_d, hf_s, hf_l, hf_h⟩ := ih (Nat.le_of_succ_le hm)
    let K_acc : Set M := K₀ ∪ ⋃ (k : Fin N) (_ : k.1 < m), Obs k
    have hKacc_cl : IsClosed K_acc :=
      hK₀_cl.union (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hObs_cl k)
    have hΦ_acc : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc :=
      Disjoint.union_right hΦ_disj0 (disjoint_iUnion_right.mpr fun k =>
        disjoint_iUnion_right.mpr fun _ => hΦ_disj_obs k)
    obtain ⟨W_m, hWm_sh, hWm_lo, hWm_hi⟩ := hResmooth K_acc hKacc_cl hΦ_acc f_m hf_c hf_b hf_d hf_s hf_l hf_h
    let k_cur : Fin N := ⟨m, hm⟩
    obtain ⟨f_next, hfn_c, hfn_b, hfn_d, hfn_s, hfn_l, hfn_h⟩ :=
      hStep k_cur K_acc hKacc_cl hΦ_acc W_m hWm_sh hWm_lo hWm_hi
    refine ⟨f_next, hfn_c, hfn_b, hfn_d.mono_right ?_, hfn_s, hfn_l, hfn_h⟩
    rintro y (h0 | hy)
    · exact Or.inl (Or.inl h0)
    · rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hklt, hyk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hklt with hlt | heq
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hlt, hyk⟩⟩))
      · have hkeq : k = k_cur := Fin.ext heq
        subst hkeq; exact Or.inr hyk

end StepCToStepDPlugIn

/-! ## Section 4: Auto-Chain Closure Reductions (Substituting Closed `Sub3.1_V2`, `Sub3.3`, `Sub3.4_v2`) -/

section AutoChain

/-- **1-Leaf F3 `Sub3` Closure Reduction (`ExtraCore`)**:
Substitutes unconditionally closed `Sub3.1_V2` (`V0_01C`), unconditionally closed `Sub3.3`
(`03C4`), and unconditionally closed `Sub3.4_v2` (`V0_01B`), reducing ALL of Frontier #3 `Sub3`
against `V0CanonicalInv2V2` down to the SINGLE leaf `P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2`! -/
theorem s32c_sub3_v2_of_sub32_extraCore
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2 :=
  swarmP1AF3_V0_sub3_of_v2_123_v2
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond
    h2
    (v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond SwarmP1AStage3ExtraCorePred)

/-- **1-Leaf F3 `Sub3` Closure Reduction (`ExtraFull`)**:
Substitutes unconditionally closed `Sub3.1_V2` (`V0_01C`), unconditionally closed `Sub3.3`
(`03C4`), and unconditionally closed `Sub3.4_v2` (`V0_01B`) for `SwarmP1AStage3ExtraFullPred`. -/
theorem s32c_sub3_v2_of_sub32_extraFull
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2 :=
  swarmP1AF3_V0_sub3_of_v2_123_v2
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond
    h2
    (v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond SwarmP1AStage3ExtraFullPred)

/-- **2-Leaf End-to-End Reduction to Untouched Frozen `hP1A_v3` (`ExtraCore`)**:
`(Sub2, Sub3.2_V2) → Poincare4DModern.Core.hP1A_v3`. -/
theorem s32c_hP1A_v3_of_sub2_and_sub32_extraCore
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraCore hSub2 (s32c_sub3_v2_of_sub32_extraCore h2)

/-- **2-Leaf End-to-End Reduction to Untouched Frozen `hP1A_v3` (`ExtraFull`)**:
`(Sub2, Sub3.2_V2) → Poincare4DModern.Core.hP1A_v3`. -/
theorem s32c_hP1A_v3_of_sub2_and_sub32_extraFull
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull hSub2 (s32c_sub3_v2_of_sub32_extraFull h2)

end AutoChain

#print axioms s32c_single_chart_transverse_pushdown_cap
#print axioms s32c_single_torus_transverse_pushdown_cap
#print axioms s32c_finite_stage1_stage2_in_shell
#print axioms s32c_stepC_shell_resmooth_and_height_cut
#print axioms s32c_finite_pushdown_resmooth_induction
#print axioms s32c_sub3_v2_of_sub32_extraCore
#print axioms s32c_sub3_v2_of_sub32_extraFull
#print axioms s32c_hP1A_v3_of_sub2_and_sub32_extraCore
#print axioms s32c_hP1A_v3_of_sub2_and_sub32_extraFull

end Poincare4DModern.Core
