import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C2_FullLensCollarPushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ThinCleanSupport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.3` Engine — Part 3A: Single-Cap Whitney Move Preserving `doublePoints.Finite` & Future Discs
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03C3A_SingleCapPatchMove4D`)

Executes one framed two-scale Whitney move of a Stage-2 top cap `A₀ : SmoothCap4D b_A` across a
Whitney disc `W`, preserving:
1. Full outer half-collar framing `{1/2 ≤ ‖p.1‖}` (`hA'_half`),
2. Unchanged 2D core outside the moving patch `φ_A '' P_G` (`hA'_out`),
3. Open-cap 4D framing support `swarmTwoRoundOpenCap A₀' ⊆ swarmTwoRoundOpenCap A₀ ∪ S_thin`
   where `S_thin ⊆ W.Ψ_W '' thickening W.r_W parabLens4D` avoids `L_thin`,
4. Complete cancellation of `A₀' ∩ Φ_col '' (parabSheetF '' A_F)` on `P_G` AND avoidance of `K_disj`,
5. **`A₀'.disc.doublePoints.Finite`** (via `IsAlgebraicallyBalanced` self + `D_rest` + `hNoG`!),
6. All transversality, finiteness, no-double-point, and no-crossing invariants against every
   remaining future Whitney disc `W_fut j` (`j : Fin m_fut`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SingleStepHelpers

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Symmetry of `IsManifoldTransverseAt 4`. -/
lemma v6attack_transv_symm
    {α β : Euc 2 → M} {x y : Euc 2}
    (h : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 β α y x := by
  intro hEq
  dsimp only [IsManifoldTransverseAt] at h ⊢
  rw [hEq, sup_comm]
  exact h hEq.symm

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Local germ congruence for `IsManifoldTransverseAt 4`. -/
lemma v6attack_transv_congr_germs
    {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂)
    (htr : IsManifoldTransverseAt 4 α₁ β₁ x y) :
    IsManifoldTransverseAt 4 α₂ β₂ x y := by
  intro hEq
  have hx : α₁ x = α₂ x := hα.self_of_nhds
  have hy : β₁ y = β₂ y := hβ.self_of_nhds
  have hEq1 : α₁ x = β₁ y := hx.trans (hEq.trans hy.symm)
  have hfd1 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x = fderiv ℝ (chartAt Euc4 (α₁ x) ∘ α₁) x := by
    rw [← hx]; exact (hα.fun_comp (chartAt Euc4 (α₁ x))).fderiv_eq.symm
  have hfd2 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₂) y = fderiv ℝ (chartAt Euc4 (α₁ x) ∘ β₁) y := by
    rw [← hx]; exact (hβ.fun_comp (chartAt Euc4 (α₁ x))).fderiv_eq.symm
  dsimp only [IsManifoldTransverseAt] at htr ⊢
  rw [hfd1, hfd2]
  exact htr hEq1

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Pullback of `IsManifoldTransverseAt 4` along a `C^∞` map `φ : Euc 2 ≃ₜ Euc 2`
in the first slot. -/
lemma v6attack_transv_comp_homeo_left
    {α β : Euc 2 → M} {φ : Euc 2 ≃ₜ Euc 2}
    (hφ_cd : ContDiff ℝ ∞ φ)
    {p y : Euc 2}
    (hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (φ p)) ∘ α) (φ p))
    (htr : IsManifoldTransverseAt 4 (α ∘ φ) β p y) :
    IsManifoldTransverseAt 4 α β (φ p) y := by
  intro hEq
  have hfd : fderiv ℝ (chartAt Euc4 (α (φ p)) ∘ (α ∘ φ)) p =
      (fderiv ℝ (chartAt Euc4 (α (φ p)) ∘ α) (φ p)).comp (fderiv ℝ φ p) :=
    fderiv_comp p hα_diff (hφ_cd.differentiable (by simp) p)
  have htr' : (LinearMap.range (fderiv ℝ (chartAt Euc4 (α (φ p)) ∘ (α ∘ φ)) p).toLinearMap) ⊔
      (LinearMap.range (fderiv ℝ (chartAt Euc4 (α (φ p)) ∘ β) y).toLinearMap) = ⊤ :=
    htr hEq
  dsimp only [IsManifoldTransverseAt]
  rw [hfd] at htr'
  refine top_unique (htr'.symm.le.trans (sup_le_sup_right ?_ _))
  rintro _ ⟨v, rfl⟩
  exact ⟨fderiv ℝ φ p v, rfl⟩

/-- Every `SmoothCap4D b` whose total framing range lies in `Set.range A₀.disc.framing ∪ S` has
its open cap framing `swarmTwoRoundOpenCap` inside `swarmTwoRoundOpenCap A₀ ∪ S`. -/
lemma v6attack_openCap_subset_of_range_subset
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {A₀ A' : SmoothCap4D b} {S : Set M}
    (hRng : Set.range A'.disc.framing ⊆ Set.range A₀.disc.framing ∪ S) :
    swarmTwoRoundOpenCap A' ⊆ swarmTwoRoundOpenCap A₀ ∪ S := by
  rintro y ⟨p, hp_open, rfl⟩
  have hnotBdy : A'.disc.framing p ∉ Set.range b.map :=
    Set.disjoint_left.mp A'.open_disj_bdy ⟨p, hp_open, rfl⟩
  rcases hRng ⟨p, rfl⟩ with ⟨q, hq⟩ | hyS
  · by_cases hq_open : (q.1 : Euc 2) ∈ OpenD2
    · exact Or.inl ⟨q, hq_open, hq⟩
    · exfalso
      have h1 : ‖(q.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
          (le_of_not_gt fun h => hq_open (mem_ball_zero_iff.mpr h))
      have hb : A₀.disc.framing q = b.map ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩ :=
        A₀.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩
      exact hnotBdy ⟨⟨q, mem_sphere_zero_iff_norm.mpr h1⟩, hb.symm.trans hq⟩
  · exact Or.inr hyS

/-- Shrinks a strip half-width `δ_s` to `t_00 ∈ (0, δ_s]` avoiding a finite set of points `S_hit`
disjoint from `{0} × [-1 - δ_s, 1 + δ_s]`. -/
lemma v6attack_exists_clear_strip_width
    {δ_s δ_cap : ℝ} (hδs : 0 < δ_s) (hδc : 0 < δ_cap)
    {S_hit : Set (Euc 2)} (hS_fin : S_hit.Finite)
    (hS_arc : ∀ q ∈ S_hit, |q 1| ≤ 1 + δ_s → q 0 ≠ 0) :
    ∃ t_00 : ℝ, 0 < t_00 ∧ t_00 ≤ min δ_s δ_cap ∧
      ∀ q ∈ S_hit, ¬ (|q 0| ≤ t_00 ∧ |q 1| ≤ 1 + t_00) := by
  classical
  let s_bad : Finset (Euc 2) := hS_fin.toFinset.filter fun q => |q 1| ≤ 1 + δ_s
  have hpos : ∀ q ∈ s_bad, 0 < |q 0| / 2 := fun q hq => by
    have h1 := Finset.mem_filter.mp hq
    exact half_pos (abs_pos.mpr (hS_arc q (hS_fin.mem_toFinset.mp h1.1) h1.2))
  have hMin : ∀ s : Finset (Euc 2), (∀ q ∈ s, 0 < |q 0| / 2) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ min δ_s δ_cap ∧ ∀ q ∈ s, ε ≤ |q 0| / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨min δ_s δ_cap, lt_min hδs hδc, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a s _ ih =>
      intro hs
      obtain ⟨ε, hε0, hεle, hεs⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have ha := hs a (Finset.mem_insert_self a s)
      refine ⟨min ε (|a 0| / 2), lt_min hε0 ha, (min_le_left _ _).trans hεle, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs q hqs)
  obtain ⟨t_00, ht0, htle, htmin⟩ := hMin s_bad hpos
  refine ⟨t_00, ht0, htle, fun q hqS ⟨hq0, hq1⟩ => ?_⟩
  have hq1' : |q 1| ≤ 1 + δ_s := hq1.trans (by linarith [htle.trans (min_le_left _ _)])
  have hmem : q ∈ s_bad := Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr hqS, hq1'⟩
  have h1 := htmin q hmem
  have h2 := hpos q hmem
  linarith

end SingleStepHelpers

section SingleCapPatchMove

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
set_option maxHeartbeats 2400000 in
/-- **Single-Step Stage-2 Top-Cap Framed Whitney Move (`v6attack_cancel_one_cap_patch_step`)**:
Moves `A₀ : SmoothCap4D b_A` across a framed immersed Whitney disc `W` on `φ_A '' P_G`, preserving
`{1/2 ≤ ‖p.1‖}`, `A₀'.disc.doublePoints.Finite`, `swarmTwoRoundOpenCap` containment, cancellation
on `A_F`, disjointness from `K_disj`, and all transversality/finiteness/no-triple invariants
against every future Whitney disc `W_fut j`! -/
theorem v6attack_cancel_one_cap_patch_step
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_W : ControlRadius} {K_obs K_fill : Set M}
    {b_A : FramedDiskBoundary M K_obs} (A₀ : SmoothCap4D b_A)
    (hA₀_finDP : A₀.disc.doublePoints.Finite)
    (φ_A : Euc 2 ≃ₜ Euc 2) (hφA_cd : ContDiff ℝ ∞ φ_A) (hφA_inv : ContDiff ℝ ∞ φ_A.symm)
    {δ_s ρ_c : ℝ} (hδs0 : 0 < δ_s) (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4) (hδs_le : δ_s ≤ ρ_c / 4)
    (hφA_ball : φ_A '' {p : Euc 2 | |p 0| ≤ δ_s ∧ |p 1| ≤ 1 + δ_s} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hA₀_match_G : ∀ t s : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])))
    (hG_strip_clean : ∀ u : ClosedD2, ∀ t s : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
      A₀.disc.core u = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) →
      u.1 = φ_A (WithLp.toLp 2 ![t, s]))
    {r_F : ℝ} (hrF0 : 0 < r_F) (hrF_le : r_F ≤ min (W.r_top / 8) (ρ_c / 8))
    (hAF_clear : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_F → |q 1| ≤ r_F →
      W.wCore p ≠ Φ_col (parabSheetF q))
    (hAG_arc_clear : ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_s →
      W.wCore p ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    (hW_fin_A : {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ W.wCore pu.1 = A₀.disc.core pu.2}.Finite)
    (hW_tr_A : ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, W.wCore p = A₀.disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 W.wCore (discCoreMap4D A₀.disc) p u.1)
    (hW_A_no_dp : ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, W.wCore p = A₀.disc.core u →
      ∀ u' : ClosedD2, A₀.disc.core u' = W.wCore p → u' = u)
    (hW_bdry_disj_A : ∀ p ∈ parabLensBdry2D, ∀ u : ClosedD2, W.wCore p = A₀.disc.core u →
      p 1 = 1 - p 0 ^ 2 ∧ u.1 = φ_A (WithLp.toLp 2 ![0, p 0]))
    {K_disj L_thin : Set M} (hKdisj_cl : IsClosed K_disj) (hLthin_cl : IsClosed L_thin)
    (hW_disj_K : Disjoint (W.wCore '' parabLens2D) K_disj)
    (hW_disj_L : Disjoint (W.wCore '' parabLens2D) L_thin)
    (hKobs_sub_L : K_obs ⊆ L_thin) (hBdy_sub_L : Set.range b_A.map ⊆ L_thin)
    {m_fut : ℕ} {δ_fut : Fin m_fut → ControlRadius} {ρ_fut : Fin m_fut → ℝ} {Φ_fut : Fin m_fut → Euc4 → M}
    (W_fut : ∀ j : Fin m_fut, FramedWhitneyDiscOnCollar4D r (δ_fut j) K_fill (ρ_fut j) (Φ_fut j))
    (hFut_bdry_sub_L : ∀ j : Fin m_fut, (W_fut j).wCore '' parabLensBdry2D ⊆ L_thin)
    (hFut_int : ∀ j, ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, W.wCore p = (W_fut j).wCore q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D)
    (hFut_tr : ∀ j, ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 W.wCore (W_fut j).wCore p q)
    (hFut_uniq : ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂, q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
      W.wCore p = (W_fut j₁).wCore q₁ → W.wCore p = (W_fut j₂).wCore q₂ → j₁ = j₂ ∧ q₁ = q₂)
    (hFut_no_A : ∀ j, ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, W.wCore p = (W_fut j).wCore q →
      W.wCore p ∉ Set.range A₀.disc.core)
    (hFut_fin_A0 : ∀ j, {qu : Euc 2 × ClosedD2 | qu.1 ∈ parabLensInt2D ∧ (W_fut j).wCore qu.1 = A₀.disc.core qu.2}.Finite)
    (hFut_tr_A0 : ∀ j, ∀ q ∈ parabLensInt2D, ∀ u : ClosedD2, (W_fut j).wCore q = A₀.disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 (W_fut j).wCore (discCoreMap4D A₀.disc) q u.1)
    (hFut_no_dp_A0 : ∀ j, ∀ q ∈ parabLensInt2D, ∀ u : ClosedD2, (W_fut j).wCore q = A₀.disc.core u →
      ∀ u' : ClosedD2, A₀.disc.core u' = (W_fut j).wCore q → u' = u)
    (hFut_no_cross_A0 : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ q ∈ parabLensInt2D, ∀ u : ClosedD2,
      (W_fut j₁).wCore q = A₀.disc.core u → (W_fut j₁).wCore q ∉ (W_fut j₂).wCore '' parabLens2D) :
    ∃ (t_0 s_0 : ℝ) (A₀' : SmoothCap4D b_A) (S_thin : Set M),
      0 < t_0 ∧ t_0 ≤ δ_s ∧ 1 < s_0 ∧ s_0 ≤ 1 + δ_s ∧
      let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
      S_thin ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      Disjoint S_thin L_thin ∧
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → A₀'.disc.framing p = A₀.disc.framing p) ∧
      (∀ x : ClosedD2, x.1 ∉ φ_A '' P_G → A₀'.disc.core x = A₀.disc.core x) ∧
      (∀ x : ClosedD2, x.1 ∈ φ_A '' P_G → A₀'.disc.core x ∈ S_thin) ∧
      Set.range A₀'.disc.framing ⊆ Set.range A₀.disc.framing ∪ S_thin ∧
      swarmTwoRoundOpenCap A₀' ⊆ swarmTwoRoundOpenCap A₀ ∪ S_thin ∧
      (∀ x : ClosedD2, x.1 ∈ φ_A '' P_G →
        A₀'.disc.core x ∉ K_disj ∧
        (∀ q : Euc 2, |q 0| ≤ 1 + r_F → |q 1| ≤ r_F → A₀'.disc.core x ≠ Φ_col (parabSheetF q))) ∧
      A₀'.disc.doublePoints.Finite ∧
      (∀ j : Fin m_fut, {qu : Euc 2 × ClosedD2 | qu.1 ∈ parabLensInt2D ∧ (W_fut j).wCore qu.1 = A₀'.disc.core qu.2}.Finite) ∧
      (∀ j : Fin m_fut, ∀ q ∈ parabLensInt2D, ∀ u : ClosedD2, (W_fut j).wCore q = A₀'.disc.core u →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 (W_fut j).wCore (discCoreMap4D A₀'.disc) q u.1) ∧
      (∀ j : Fin m_fut, ∀ q ∈ parabLensInt2D, ∀ u : ClosedD2, (W_fut j).wCore q = A₀'.disc.core u →
        ∀ u' : ClosedD2, A₀'.disc.core u' = (W_fut j).wCore q → u' = u) ∧
      (∀ j₁ j₂ : Fin m_fut, j₁ ≠ j₂ → ∀ q ∈ parabLensInt2D, ∀ u : ClosedD2,
        (W_fut j₁).wCore q = A₀'.disc.core u → (W_fut j₁).wCore q ∉ (W_fut j₂).wCore '' parabLens2D) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A₀.disc) :=
    A₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  -- Step 1: Choose `t_00 ∈ (0, min δ_s (min (W.r_top / 8) (ρ_c / 8))]` so `A_G` misses all `W ∩ A₀` interior hits.
  let S_hit : Set (Euc 2) := (fun pu : Euc 2 × ClosedD2 => φ_A.symm pu.2.1) ''
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ W.wCore pu.1 = A₀.disc.core pu.2}
  have hShit_fin : S_hit.Finite := hW_fin_A.image _
  have hShit_arc : ∀ q ∈ S_hit, |q 1| ≤ 1 + δ_s → q 0 ≠ 0 := by
    rintro q ⟨⟨p, u⟩, ⟨hp, hEq⟩, rfl⟩ hq1 hq0
    have hq_eq : φ_A.symm u.1 = WithLp.toLp 2 ![(0 : ℝ), (φ_A.symm u.1) 1] := by
      ext i; fin_cases i
      · exact hq0
      · rfl
    have hG := hA₀_match_G 0 ((φ_A.symm u.1) 1) hq1 (by simp [hδs0.le])
    have hG2 : Φ_col (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), (φ_A.symm u.1) 1])) = A₀.disc.core u := by
      rw [hG, ← hq_eq, φ_A.apply_symm_apply, v6attack_discCoreMap4D_eq_core]
    exact hAG_arc_clear p hp _ hq1 (hEq.trans hG2.symm)
  obtain ⟨t_00, ht00_pos, ht00_le, ht00_clear⟩ :=
    v6attack_exists_clear_strip_width (δ_cap := min (W.r_top / 8) (ρ_c / 8)) hδs0
      (lt_min (by linarith [W.hrtop_pos]) (by linarith)) hShit_fin hShit_arc
  have ht00_δs : t_00 ≤ δ_s := ht00_le.trans (min_le_left _ _)
  have ht00_rtop : t_00 ≤ W.r_top / 8 := (ht00_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht00_ρc : t_00 ≤ ρ_c / 8 := (ht00_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  let s_00 : ℝ := 1 + t_00
  have hs00_gt : 1 < s_00 := by dsimp [s_00]; linarith
  let A_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_00 ∧ |p 1| ≤ s_00}
  let A_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_F ∧ |q 1| ≤ r_F}
  have hAG_cpt : IsCompact A_G := by
    have hsub : A_G ⊆ Metric.closedBall (0 : Euc 2) (t_00 + s_00) := fun p hp => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : (p 0) ^ 2 ≤ t_00 ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hp.1
      have h2 : (p 1) ^ 2 ≤ s_00 ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hp.2
      nlinarith [norm_nonneg p]
    have hcl : IsClosed A_G :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact (isCompact_closedBall (0 : Euc 2) (t_00 + s_00)).of_isClosed_subset hcl hsub
  have hAF_cpt : IsCompact A_F := by
    have hsub : A_F ⊆ Metric.closedBall (0 : Euc 2) ((1 + r_F) + r_F) := fun q hq => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : (q 0) ^ 2 ≤ (1 + r_F) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0)]) hq.1
      have h2 : (q 1) ^ 2 ≤ r_F ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1)]) hq.2
      nlinarith [norm_nonneg q]
    have hcl : IsClosed A_F :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact (isCompact_closedBall (0 : Euc 2) ((1 + r_F) + r_F)).of_isClosed_subset hcl hsub
  have hAG_sub_ball : φ_A '' A_G ⊆ Metric.ball (0 : Euc 2) (1 / 2) :=
    (Set.image_mono (show A_G ⊆ {p : Euc 2 | |p 0| ≤ δ_s ∧ |p 1| ≤ 1 + δ_s} from
      fun _ hp => ⟨hp.1.trans ht00_δs, hp.2.trans (by dsimp [s_00]; linarith)⟩)).trans hφA_ball
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    (hAG_cpt.image φ_A.continuous).exists_isMaxOn ⟨φ_A 0, 0, ⟨by simp [ht00_pos.le], by dsimp [s_00]; simp; linarith⟩, rfl⟩
      continuous_norm.continuousOn
  have hMlt : ‖u_max‖ < 1 / 2 := mem_ball_zero_iff.mp (hAG_sub_ball hu_max_mem)
  let a : ℝ := (‖u_max‖ + 1 / 2) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [norm_nonneg u_max]
  have ha1 : a < 1 / 2 := by dsimp [a]; linarith
  have hAG_sub_a : φ_A '' A_G ⊆ Metric.ball (0 : Euc 2) a := fun x hx =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (hu_max hx) (by dsimp [a]; linarith))
  have hAG_clear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_G, W.wCore p ≠ Φ_col (parabSheetG q) := by
    intro p hp q hq hEq
    have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    have hG := hA₀_match_G (q 0) (q 1) (hq.2.trans (by dsimp [s_00]; linarith)) (hq.1.trans ht00_δs)
    rw [← hq_vec] at hG
    let uq : ClosedD2 := ⟨φ_A q, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith : a ≤ 1) (hAG_sub_a ⟨q, hq, rfl⟩))⟩
    have hEq' : W.wCore p = A₀.disc.core uq := by
      rw [hEq, hG, ← v6attack_discCoreMap4D_eq_core]
    have hmem : q ∈ S_hit := ⟨(p, uq), ⟨hp, hEq'⟩, by change φ_A.symm (φ_A q) = q; exact φ_A.symm_apply_apply q⟩
    exact ht00_clear q hmem hq
  -- Step 2: Build `D_rest` for `A₀` outside `φ_A '' (-t_00, t_00) × (-s_00, s_00)` and exact foreign patches for `W_fut`.
  let U_AG_open : Set (Euc 2) := φ_A '' {p : Euc 2 | |p 0| < t_00 ∧ |p 1| < s_00}
  have hUAG_open : IsOpen U_AG_open :=
    φ_A.isOpenMap _ ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
  let D_rest : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 \ U_AG_open
  have hDrest_cpt : IsCompact D_rest := (isCompact_closedBall (0 : Euc 2) 1).diff hUAG_open
  have hW_Drest_int : ∀ p ∈ parabLens2D, ∀ y ∈ D_rest, W.wCore p = discCoreMap4D A₀.disc y →
      p ∈ parabLensInt2D ∧ y ∈ interior D_rest := by
    intro p hp y hy hEq
    let yu : ClosedD2 := ⟨y, hy.1⟩
    have hEq' : W.wCore p = A₀.disc.core yu := hEq.trans (v6attack_discCoreMap4D_eq_core A₀ yu)
    have hp_int : p ∈ parabLensInt2D := by
      by_contra hnot
      have hpb : p ∈ parabLensBdry2D := by
        refine ⟨hp.1, ?_⟩
        by_contra hnb; push Not at hnb
        have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
        have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnb.2
        have h0sq : p 0 ^ 2 < 1 := by linarith
        exact hnot ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
      obtain ⟨_, hy_eq⟩ := hW_bdry_disj_A p hpb yu hEq'
      exact hy.2 ⟨WithLp.toLp 2 ![(0 : ℝ), p 0], ⟨by simp [ht00_pos], by simpa [s_00] using hp.1.trans_lt (by linarith)⟩, hy_eq.symm⟩
    have hyn : ‖y‖ < 1 / 2 := (hW_tr_A p hp_int yu hEq').1
    have hy_not_AG : y ∉ φ_A '' A_G := by
      rintro ⟨q, hq, rfl⟩
      have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
      have hG := hA₀_match_G (q 0) (q 1) (hq.2.trans (by dsimp [s_00]; linarith)) (hq.1.trans ht00_δs)
      rw [← hq_vec] at hG
      exact hAG_clear p hp_int q hq (hEq.trans hG.symm)
    have hO_open : IsOpen (Metric.ball (0 : Euc 2) 1 ∩ (φ_A '' A_G)ᶜ) :=
      Metric.isOpen_ball.inter (hAG_cpt.image φ_A.continuous).isClosed.isOpen_compl
    have hO_sub : Metric.ball (0 : Euc 2) 1 ∩ (φ_A '' A_G)ᶜ ⊆ D_rest := fun z ⟨hz1, hz2⟩ =>
      ⟨Metric.ball_subset_closedBall hz1, fun ⟨q, hq, hqz⟩ => hz2 ⟨q, ⟨hq.1.le, hq.2.le⟩, hqz⟩⟩
    exact ⟨hp_int, mem_interior.mpr ⟨_, hO_sub, hO_open, mem_ball_zero_iff.mpr (by linarith), hy_not_AG⟩⟩
  -- Build exact foreign patches for `W_fut` via `stage3_exists_foreign_whitney_exact_patches`!
  let U_lens (r_w : ℝ) : Set (Euc 2) := {p : Euc 2 | (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening r_w parabLens4D}
  have hU_open (r_w : ℝ) : IsOpen (U_lens r_w) :=
    Metric.isOpen_thickening.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact continuous_const))
  have hLU (r_w : ℝ) (hrw : 0 < r_w) : parabLens2D ⊆ U_lens r_w := fun p hp =>
    Metric.self_subset_thickening hrw _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
  have hW_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore (U_lens W.r_W) :=
    W.contMDiffOn_Ψ.comp (((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const)).contMDiff.contMDiffOn) (fun _ h => h)
  have hFut_sm (j : Fin m_fut) : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (W_fut j).wCore (U_lens (W_fut j).r_W) :=
    (W_fut j).contMDiffOn_Ψ.comp (((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const)).contMDiff.contMDiffOn) (fun _ h => h)
  let B_for : Set M := K_disj ∪ Set.range A₀.disc.core
  have hBfor_cl : IsClosed B_for := hKdisj_cl.union (isCompact_range A₀.disc.core.continuous).isClosed
  obtain ⟨n_f, source, fsurf, fc, fr, Q_fut, hsrc_inj, hfc_eq, hfr_pos, hfsurf_sm, hfc_int, hfsurf_eq,
      hfsurf_disjB, _, hfsurf_exact, hfsurf_tr, hfsurf_fin, hfsurf_nodp, hQfut_cl, hW_disj_Qfut, hQfut_cov⟩ :=
    stage3_exists_foreign_whitney_exact_patches (hU_open W.r_W) (hLU W.r_W W.hrW_pos) hW_sm
      (fun j => (W_fut j).wCore) (fun j => U_lens (W_fut j).r_W)
      (fun j => hU_open (W_fut j).r_W) (fun j => hLU (W_fut j).r_W (W_fut j).hrW_pos)
      hFut_sm (locallyFinite_of_finite _)
      (fun p hp j q hq => hFut_tr j p hp q hq)
      (fun p hp j q hq hEq => hFut_int j p hp q hq hEq)
      (fun p hp j₁ q₁ j₂ q₂ hq₁ hq₂ h1 h2 => hFut_uniq p hp j₁ q₁ j₂ q₂ hq₁ hq₂ h1 h2)
      hBfor_cl (fun p hp j q hq hEq hmem => hmem.elim
        (Set.disjoint_left.mp hW_disj_K ⟨p, hp, rfl⟩)
        (hFut_no_A j p hp q hq hEq))
  -- Step 3: Assemble `CleanWhitneyState` `C₀` with `extSurf = Fin.cons (discCoreMap4D A₀.disc) fsurf`!
  let extSurf : Fin (n_f + 1) → Euc 2 → M := Fin.cons (discCoreMap4D A₀.disc) fsurf
  let extDom : Fin (n_f + 1) → Set (Euc 2) := Fin.cons D_rest (fun j => Metric.closedBall (fc j) (fr j))
  have hext_sm : ∀ k : Fin (n_f + 1), ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf k) :=
    Fin.cases hAcore_sm hfsurf_sm
  have hext_cpt : ∀ k : Fin (n_f + 1), IsCompact (extDom k) :=
    Fin.cases hDrest_cpt fun j => isCompact_closedBall (fc j) (fr j)
  let r_top0 : ℝ := min (8 * r_F) (ρ_c / 8)
  have hrt0_pos : 0 < r_top0 := lt_min (by positivity) (by positivity)
  have hrt0_le_rt : r_top0 ≤ W.r_top := (min_le_left _ _).trans (by linarith [hrF_le.trans (min_le_left _ _)])
  have hrt0_le_rW : r_top0 ≤ W.r_W := hrt0_le_rt.trans W.hrtop_le
  have hrt0_lt_ρc4 : r_top0 < ρ_c / 4 := (min_le_right _ _).trans_lt (by linarith)
  let C₀ : CleanWhitneyState W.m W.r_W r_top0 Φ_col (K_disj ∪ Q_fut) extSurf extDom := {
    rW_pos := W.hrW_pos
    rtop_pos := hrt0_pos
    rtop_le := hrt0_le_rW
    rtop_lt := hrt0_lt_ρc4.trans (by linarith)
    Ψ_W := W.Ψ_W
    sm := W.contMDiffOn_Ψ
    bij := W.bij_fderiv_Ψ
    eq_top := fun z hz => W.eq_topTwist_near_bdry z (Metric.thickening_mono hrt0_le_rt _ hz)
    img_sub := W.Ψ_W '' Metric.thickening W.r_W parabLens4D
    img_in := Subset.rfl
    disj_K := fun p hp hmem => hmem.elim
      (Set.disjoint_left.mp hW_disj_K ⟨p, hp, rfl⟩)
      (Set.disjoint_left.mp hW_disj_Qfut ⟨p, hp, rfl⟩)
    F_disj_int := fun p hp q hq0 hq1 =>
      hAF_clear p hp q (by linarith [min_le_left (8 * r_F) (ρ_c / 8)])
        (by linarith [min_le_left (8 * r_F) (ρ_c / 8)])
    self_tr := W.core_self_transv
    dp_fin := W.core_finite_dp
    dp_int := W.core_dp_int
    ext_int := Fin.cases (fun p hp y hy hEq => (hW_Drest_int p hp y hy hEq).1)
      (fun j p hp y hy hEq => (hfsurf_exact j p hp y hy hEq).1)
    ext_dom_int := Fin.cases (fun p hp y hy hEq => (hW_Drest_int p hp y hy hEq).2)
      (fun j p hp y hy hEq => by
        obtain ⟨_, rfl⟩ := hfsurf_exact j p hp y hy hEq
        exact mem_interior.mpr ⟨Metric.ball (fc j) (fr j), Metric.ball_subset_closedBall,
          Metric.isOpen_ball, Metric.mem_ball_self (hfr_pos j)⟩)
    ext_tr := Fin.cases
      (fun p hp y hy hEq => (hW_tr_A p (hW_Drest_int p hp y hy hEq).1 ⟨y, hy.1⟩
        (hEq.trans (v6attack_discCoreMap4D_eq_core A₀ ⟨y, hy.1⟩))).2 hEq)
      (fun j p hp y hy => hfsurf_tr j p hp y hy)
    ext_fin := Fin.cases
      ((hW_fin_A.image fun pu : Euc 2 × ClosedD2 => (pu.1, pu.2.1)).subset fun py hpy => by
        have h1 := hW_Drest_int py.1 hpy.1 py.2 hpy.2.1 hpy.2.2
        exact ⟨(py.1, ⟨py.2, hpy.2.1.1⟩), ⟨h1.1, hpy.2.2.trans (v6attack_discCoreMap4D_eq_core A₀ ⟨py.2, hpy.2.1.1⟩)⟩, rfl⟩)
      (fun j => hfsurf_fin j)
    ext_no_dp_on_W := fun k₁ k₂ => by
      cases k₁ using Fin.cases with
      | zero =>
        cases k₂ using Fin.cases with
        | zero =>
          intro y₁ hy₁ y₂ hy₂ hne hEq p hp hWp
          have hyne : y₁ ≠ y₂ := hne.resolve_left (not_not.mpr rfl)
          have h1 := hW_Drest_int p hp y₁ hy₁ hWp
          have h2 := hW_A_no_dp p h1.1 ⟨y₁, hy₁.1⟩ (hWp.trans (v6attack_discCoreMap4D_eq_core A₀ ⟨y₁, hy₁.1⟩))
            ⟨y₂, hy₂.1⟩ ((v6attack_discCoreMap4D_eq_core A₀ ⟨y₂, hy₂.1⟩).symm.trans (hEq.symm.trans hWp.symm))
          exact hyne (congrArg Subtype.val h2).symm
        | succ j₂ =>
          intro y₁ hy₁ y₂ hy₂ _ hEq _ _ _
          exact Set.disjoint_left.mp (hfsurf_disjB j₂) ⟨y₂, hy₂, rfl⟩
            (Or.inr ⟨⟨y₁, hy₁.1⟩, (v6attack_discCoreMap4D_eq_core A₀ ⟨y₁, hy₁.1⟩).symm.trans hEq⟩)
      | succ j₁ =>
        cases k₂ using Fin.cases with
        | zero =>
          intro y₁ hy₁ y₂ hy₂ _ hEq _ _ _
          exact Set.disjoint_left.mp (hfsurf_disjB j₁) ⟨y₁, hy₁, rfl⟩
            (Or.inr ⟨⟨y₂, hy₂.1⟩, (v6attack_discCoreMap4D_eq_core A₀ ⟨y₂, hy₂.1⟩).symm.trans hEq.symm⟩)
        | succ j₂ =>
          intro y₁ hy₁ y₂ hy₂ hne hEq p hp hWp
          have hne' : j₁ ≠ j₂ ∨ y₁ ≠ y₂ := hne.imp (fun h hEqj => h (congrArg Fin.succ hEqj)) id
          exact hfsurf_nodp j₁ j₂ y₁ hy₁ y₂ hy₂ hne' hEq p hp hWp
  }
  -- Step 4: Thin `C₀` away from `L_thin`, execute full-guide Whitney move, and patch into `A₀`.
  obtain ⟨r_th, C_thin, hrth0, hrth_le_rt, _, hthinΨ, _, _, hthinSub, hthinDis⟩ :=
    C₀.exists_thin_support hLthin_cl (fun p hp => Set.disjoint_left.mp hW_disj_L ⟨p, hp, rfl⟩)
  have hrth_lt_ρc4 : r_th < ρ_c / 4 := hrth_le_rt.trans_lt hrt0_lt_ρc4
  have hAFdom : Set.MapsTo parabSheetF A_F (Metric.thickening ρ_c parabLensBdry4D) := fun q hq => by
    have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_vec]
    exact stage3_parabSheetF_mem_bdryThickening hρc0 (by linarith) (q 0) (q 1)
      (hq.1.trans (by linarith [hrF_le.trans (min_le_right _ _)]))
      (hq.2.trans (hrF_le.trans (min_le_right _ _)))
  have hAGdom : Set.MapsTo parabSheetG A_G (Metric.thickening ρ_c parabLensBdry4D) := fun q hq => by
    have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_vec]
    exact stage3_parabSheetG_mem_bdryThickening hρc0 (by linarith) (q 0) (q 1)
      (hq.2.trans (by dsimp [s_00]; linarith)) (hq.1.trans ht00_ρc)
  let ψ_4d : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ_A (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let ψ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ_A.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hψ_cd : ContDiff ℝ ∞ ψ_4d :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψinv_cd : ContDiff ℝ ∞ ψ_inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφA_inv.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ_4d z) := fun z => by
    have hli : ψ_inv ∘ ψ_4d = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, ψ_inv, ψ_4d]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ_A.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hcomp := fderiv_comp (g := ψ_inv) (f := ψ_4d) z
      (hψinv_cd.differentiable (by simp) _) (hψ_cd.differentiable (by simp) _)
    rw [hli, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ ψ_4d z) := fun v₁ v₂ hv => by
      have h1 : fderiv ℝ ψ_inv (ψ_4d z) (fderiv ℝ ψ_4d z v₁) = v₁ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 : fderiv ℝ ψ_inv (ψ_4d z) (fderiv ℝ ψ_4d z v₂) = v₂ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let U_B : Set Euc4 := {z : Euc4 | ‖φ_A (euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUB_open : IsOpen U_B :=
    (isOpen_lt (φ_A.continuous.comp euc4FstCLM.continuous).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let f_B : Euc4 → M := fun z => A₀.disc.extMap (ψ_4d z)
  have hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B :=
    (A₀.disc.contMDiff_extMap.comp hψ_cd.contMDiff).contMDiffOn
  have hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := fun z hz => by
    let p : StandardHandle :=
      (⟨φ_A (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩)
    have hA_at : DifferentiableAt ℝ (chartAt Euc4 (A₀.disc.extMap (ψ_4d z)) ∘ A₀.disc.extMap) (ψ_4d z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (ψ_4d z) A₀.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z =
        (fderiv ℝ (chartAt Euc4 (A₀.disc.extMap (ψ_4d z)) ∘ A₀.disc.extMap) (ψ_4d z)).comp (fderiv ℝ ψ_4d z) :=
      fderiv_comp z hA_at (hψ_cd.differentiable (by simp) z)
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact (A₀.bij_fderiv p).comp (hψ_bij z)
  have hPG0_sub_UB : {z : Euc4 | |z 0| ≤ t_00 ∧ |z 1| ≤ s_00 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B := by
    intro z ⟨h0, h1, h2, h3⟩
    have hsnd : (euc4ToEuc2Prod z).2 = 0 := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, h2, h3]
    refine ⟨(mem_ball_zero_iff.mp (hAG_sub_a ⟨(euc4ToEuc2Prod z).1, ⟨h0, h1⟩, rfl⟩)).trans (by linarith), ?_⟩
    rw [hsnd, norm_zero]; exact zero_lt_one
  have hfB_core : ∀ t s : ℝ, |t| ≤ t_00 → |s| ≤ s_00 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) := fun t s ht hs => by
    have h1 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).1 = WithLp.toLp 2 ![t, s] := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).2 = 0 := by
      ext i; fin_cases i <;> rfl
    have h_eq : f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])) := by
      dsimp only [f_B, ψ_4d, discCoreMap4D]; rw [h1, h2]
    exact h_eq.trans (hA₀_match_G t s (hs.trans (by dsimp [s_00]; linarith)) (ht.trans ht00_δs)).symm
  obtain ⟨t_0, s_0, η, U_P, U_col, f_moved, ht0, ht0_le, hs0, hs0_le, hη0, hη1,
    hUP_open, hPG_UP, hUcol_open, hbdy_Ucol, hfmv_sm, hfmv_bij, hfmv_col, -, hfmv_img,
    hKdisj, hAF_avoid, hAG_avoid, -, hBal_ext, hBal_self, -, hn2, hn3, hInt_ext, -⟩ :=
    whitney_move_twoScale_core_full_guides_with_homotopy_4d orient hρc0 hρc1 hrth_lt_ρc4
      hΦ_sm hΦ_inj hΦ_bij (hKdisj_cl.union hQfut_cl) hext_sm hext_cpt C_thin
      hAF_cpt hAG_cpt hAFdom hAGdom
      (fun p hp q hq => by rw [hthinΨ]; exact hAF_clear p hp q hq.1 hq.2)
      (fun p hp q hq => by rw [hthinΨ]; exact hAG_clear p hp q hq)
      ht00_pos hs00_gt hUB_open hfB_sm hfB_bij hPG0_sub_UB hfB_core
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
  have hPG_sub_AG : P_G ⊆ A_G := fun _ hp => ⟨hp.1.trans ht0_le, hp.2.trans hs0_le⟩
  have hPG_ball : φ_A '' P_G ⊆ Metric.ball (0 : Euc 2) a := (Set.image_mono hPG_sub_AG).trans hAG_sub_a
  have hfmv_col' : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = A₀.disc.extMap (euc2ProdToEuc4
        (φ_A (euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)) := fun z hz => by
    rw [hfmv_col z hz]; dsimp only [f_B, ψ_4d]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨A₀', hA'_half, hA'_in, hA'_out, hA'_rng, hA'_germ_out, hA'_germ_in⟩ :=
    close3_replaceCapByMovedPatch4D A₀ φ_A hφA_cd hφA_inv ha0 ha1 hη0 hη1 hUP_open hPG_UP hUcol_open hbdy_Ucol
      hPG_ball (hthinDis.mono_right hKobs_sub_L) (hthinDis.mono_right hBdy_sub_L)
      hfmv_sm hfmv_col' hfmv_bij hfmv_img
  have hA'_core_in : ∀ p : Euc 2, p ∈ P_G → ∀ x : ClosedD2, x.1 = φ_A p → A₀'.disc.core x = f_core p := by
    intro p hp x hx
    let xp : ClosedD2 := ⟨φ_A p, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith : a ≤ 1) (hPG_ball ⟨p, hp, rfl⟩))⟩
    have hxeq : x = xp := Subtype.ext hx
    rw [hxeq]
    have h1 := hA'_in p hp ⟨0, mem_closedBall_self zero_le_one⟩
    have h3 : euc2ProdToEuc4 (p, (0 : Euc 2)) = WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    change A₀'.disc.framing (xp, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [h1, h3]
  have hA'_in_Sthin : ∀ x : ClosedD2, x.1 ∈ φ_A '' P_G → A₀'.disc.core x ∈ C_thin.img_sub := by
    rintro x ⟨p, hp, hxp⟩
    rw [hA'_core_in p hp x hxp.symm]
    exact hfmv_img (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]) hp.1 hp.2 (by
      have h0 : (euc4ToEuc2Prod (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])).2 = 0 := by ext i; fin_cases i <;> rfl
      rw [h0, norm_zero]; exact zero_le_one)
  have hNo_ann : ∀ p ∈ P_G, ∀ v : ClosedD2, v.1 ∉ φ_A '' P_G → f_core p = A₀'.disc.core v → v.1 ∈ D_rest := by
    intro p hp v hv hEq
    refine ⟨v.2, fun hvU => ?_⟩
    rcases hvU with ⟨q, hq, hqv⟩
    have hqA : q ∈ A_G := ⟨hq.1.le, hq.2.le⟩
    have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    have hG := hA₀_match_G (q 0) (q 1) (hqA.2.trans (by dsimp [s_00]; linarith)) (hqA.1.trans ht00_δs)
    rw [← hq_vec, hqv, v6attack_discCoreMap4D_eq_core] at hG
    have hEq' : f_core p = Φ_col (parabSheetG q) := by rw [hEq, hA'_out v hv, hG]
    have hpq : p = q := hAG_avoid p hp q hqA hEq'
    exact hv ⟨p, hp, hpq ▸ hqv⟩
  -- Step 5: Prove `A₀'.disc.doublePoints.Finite`!
  have hFinDP : A₀'.disc.doublePoints.Finite := by
    let toD2 (x : Euc 2) : ClosedD2 := if hx : ‖x‖ ≤ 1 then ⟨x, mem_closedBall_zero_iff.mpr hx⟩
      else ⟨0, mem_closedBall_self zero_le_one⟩
    have htoD2 (u : ClosedD2) : toD2 u.1 = u := by
      dsimp only [toD2]; rw [dite_eq_left (mem_closedBall_zero_iff.mp u.2)]
    let S_self : Set (ClosedD2 × ClosedD2) :=
      (fun pq : Euc 2 × Euc 2 => (toD2 (φ_A pq.1), toD2 (φ_A pq.2))) ''
        {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2}
    let S_lr : Set (ClosedD2 × ClosedD2) :=
      (fun py : Euc 2 × Euc 2 => (toD2 (φ_A py.1), toD2 py.2)) ''
        {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ D_rest ∧ f_core py.1 = extSurf 0 py.2}
    have hAll_fin : (A₀.disc.doublePoints ∪ S_self ∪ S_lr ∪ Prod.swap '' S_lr).Finite :=
      ((hA₀_finDP.union (hBal_self.1.image _)).union ((hBal_ext 0).1.image _)).union
        (((hBal_ext 0).1.image _).image Prod.swap)
    refine hAll_fin.subset ?_
    rintro ⟨u, v⟩ ⟨huv_ne, huv_eq⟩
    by_cases hu : u.1 ∈ φ_A '' P_G <;> by_cases hv : v.1 ∈ φ_A '' P_G
    · rcases hu with ⟨p₁, hp₁, hup₁⟩; rcases hv with ⟨p₂, hp₂, hvp₂⟩
      refine Or.inl (Or.inl (Or.inr ⟨(p₁, p₂), ⟨hp₁, hp₂, fun h => huv_ne (Subtype.ext (hup₁.symm.trans ((congrArg φ_A h).trans hvp₂))), ?_⟩, ?_⟩))
      · change f_core p₁ = f_core p₂
        rw [← hA'_core_in p₁ hp₁ u hup₁.symm, ← hA'_core_in p₂ hp₂ v hvp₂.symm, huv_eq]
      · exact Prod.ext (by dsimp only; rw [hup₁, htoD2]) (by dsimp only; rw [hvp₂, htoD2])
    · rcases hu with ⟨p, hp, hup⟩
      have hvD : v.1 ∈ D_rest := hNo_ann p hp v hv ((hA'_core_in p hp u hup.symm).symm.trans huv_eq)
      refine Or.inl (Or.inr ⟨(p, v.1), ⟨hp, hvD, ?_⟩, Prod.ext (by dsimp only; rw [hup, htoD2]) (htoD2 v)⟩)
      change f_core p = discCoreMap4D A₀.disc v.1
      rw [v6attack_discCoreMap4D_eq_core, ← hA'_out v hv, ← huv_eq, hA'_core_in p hp u hup.symm]
    · rcases hv with ⟨p, hp, hvp⟩
      have huD : u.1 ∈ D_rest := hNo_ann p hp u hu ((hA'_core_in p hp v hvp.symm).symm.trans huv_eq.symm)
      refine Or.inr ⟨(v, u), ⟨(p, u.1), ⟨hp, huD, ?_⟩, Prod.ext (by dsimp only; rw [hvp, htoD2]) (htoD2 u)⟩, rfl⟩
      change f_core p = discCoreMap4D A₀.disc u.1
      rw [v6attack_discCoreMap4D_eq_core, ← hA'_out u hu, huv_eq, hA'_core_in p hp v hvp.symm]
    · exact Or.inl (Or.inl (Or.inl ⟨huv_ne, by rw [← hA'_out u hu, ← hA'_out v hv, huv_eq]⟩))
  -- Helper: any hit of `f_core p` (`p ∈ P_G`) with `(W_fut j).wCore q` (`q ∈ parabLens2D`) comes from a `Fin n_f` patch!
  have hFut_hit_patch : ∀ (p : Euc 2), p ∈ P_G → ∀ (j : Fin m_fut) (q : Euc 2), q ∈ parabLens2D →
      f_core p = (W_fut j).wCore q →
      ∃ k : Fin n_f, (source k).1 = j ∧ q ∈ Metric.ball (fc k) (fr k) ∧
        f_core p = extSurf (Fin.succ k) q := by
    intro p hp j q hq hEq
    have hnotQ : (W_fut j).wCore q ∉ Q_fut := fun hQ =>
      hKdisj p hp (Or.inr (show f_core p ∈ Q_fut by rw [hEq]; exact hQ))
    obtain ⟨k, hkj, hqb⟩ := hQfut_cov j q hq hnotQ
    have hfs_eq : fsurf k q = (W_fut j).wCore q := by
      have h1 := hfsurf_eq k (Metric.ball_subset_ball (by linarith [hfr_pos k]) hqb)
      rwa [hkj] at h1
    exact ⟨k, hkj, hqb, hEq.trans hfs_eq.symm⟩
  -- Step 6: Assemble all conclusions!
  refine ⟨t_0, s_0, A₀', C_thin.img_sub, ht0, ht0_le.trans ht00_δs, hs0, hs0_le.trans (by dsimp [s_00]; linarith),
    hthinSub, hthinDis, hA'_half, hA'_out, hA'_in_Sthin, hA'_rng,
    v6attack_openCap_subset_of_range_subset hA'_rng, ?_, hFinDP, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨p, hp, hxp⟩
    rw [hA'_core_in p hp x hxp.symm]
    exact ⟨fun hK => hKdisj p hp (Or.inl hK), fun q hq0 hq1 => hAF_avoid p hp q ⟨hq0, hq1⟩⟩
  · -- `hFut_fin_A0'`
    intro j
    let toD2 (x : Euc 2) : ClosedD2 := if hx : ‖x‖ ≤ 1 then ⟨x, mem_closedBall_zero_iff.mpr hx⟩
      else ⟨0, mem_closedBall_self zero_le_one⟩
    have htoD2 (u : ClosedD2) : toD2 u.1 = u := by
      dsimp only [toD2]; rw [dite_eq_left (mem_closedBall_zero_iff.mp u.2)]
    let S_new : Set (Euc 2 × ClosedD2) :=
      ⋃ k : Fin n_f, (fun py : Euc 2 × Euc 2 => (py.2, toD2 (φ_A py.1))) ''
        {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom (Fin.succ k) ∧ f_core py.1 = extSurf (Fin.succ k) py.2}
    have hSnew_fin : S_new.Finite := Set.finite_iUnion fun k => (hBal_ext (Fin.succ k)).1.image _
    refine ((hFut_fin_A0 j).union hSnew_fin).subset ?_
    rintro ⟨q, u⟩ ⟨hq, hEq⟩
    by_cases hu : u.1 ∈ φ_A '' P_G
    · rcases hu with ⟨p, hp, hup⟩
      have hEq' : f_core p = (W_fut j).wCore q := (hA'_core_in p hp u hup.symm).symm.trans hEq.symm
      obtain ⟨k, _, hqb, hfs⟩ := hFut_hit_patch p hp j q (v6attack_parabLensInt2D_sub hq) hEq'
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, (p, q), ⟨hp, Metric.ball_subset_closedBall hqb, hfs⟩,
        Prod.ext rfl (by dsimp only; rw [hup, htoD2])⟩)
    · exact Or.inl ⟨hq, hEq.trans (hA'_out u hu)⟩
  · -- `hFut_tr_A0'`
    intro j q hq u hEq
    by_cases hu : u.1 ∈ φ_A '' P_G
    · rcases hu with ⟨p, hp, hup⟩
      have hEq' : f_core p = (W_fut j).wCore q := (hA'_core_in p hp u hup.symm).symm.trans hEq.symm
      obtain ⟨k, hkj, hqb, hfs⟩ := hFut_hit_patch p hp j q (v6attack_parabLensInt2D_sub hq) hEq'
      obtain ⟨hp0, hp1, _⟩ := hInt_ext (Fin.succ k) p hp q (Metric.ball_subset_closedBall hqb) hfs
      have hsgn_ne : manifoldTransverseSign4D orient f_core (extSurf (Fin.succ k)) p q ≠ 0 := by
        rcases (hBal_ext (Fin.succ k)).2.1 (p, q) ⟨hp, Metric.ball_subset_closedBall hqb, hfs⟩ with h1 | h1
        · dsimp only at h1; rw [h1]; decide
        · dsimp only at h1; rw [h1]; decide
      have htr_fk : IsManifoldTransverseAt 4 f_core (extSurf (Fin.succ k)) p q :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient hfs).mp hsgn_ne
      have hgerm_A : (discCoreMap4D A₀'.disc ∘ φ_A) =ᶠ[𝓝 p] f_core := by
        have hEv := (hφA_cd.continuous.continuousAt (x := p)).eventually (hA'_germ_in p hp0 hp1)
        exact hEv.mono fun v hv => by
          change discCoreMap4D A₀'.disc (φ_A v) = f_moved (euc2ProdToEuc4 (φ_A.symm (φ_A v), 0)) at hv
          rw [φ_A.symm_apply_apply] at hv
          have h3 : euc2ProdToEuc4 (v, (0 : Euc 2)) = WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] := by
            ext i; fin_cases i <;> rfl
          rwa [h3] at hv
      have hgerm_W : extSurf (Fin.succ k) =ᶠ[𝓝 q] (W_fut j).wCore := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (show fr k ≤ 2 * fr k by linarith [hfr_pos k]) hqb)] with y hy
        have h1 := hfsurf_eq k hy
        rwa [hkj] at h1
      have htr_comp : IsManifoldTransverseAt 4 (discCoreMap4D A₀'.disc ∘ φ_A) (W_fut j).wCore p q :=
        v6attack_transv_congr_germs hgerm_A.symm hgerm_W htr_fk
      have hA'_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D A₀'.disc (φ_A p)) ∘ discCoreMap4D A₀'.disc) (φ_A p) := by
        have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A₀'.disc) :=
          A₀'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        exact (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
            (mem_chart_source Euc4 _)).comp (φ_A p) hsm.contMDiffAt)).differentiableAt (by simp)
      have htr_u : IsManifoldTransverseAt 4 (discCoreMap4D A₀'.disc) (W_fut j).wCore u.1 q := by
        rw [← hup]; exact v6attack_transv_comp_homeo_left hφA_cd hA'_diff htr_comp
      exact ⟨(mem_ball_zero_iff.mp (hPG_ball ⟨p, hp, hup⟩)).trans ha1, v6attack_transv_symm htr_u⟩
    · obtain ⟨hnorm, htr0⟩ := hFut_tr_A0 j q hq u (hEq.trans (hA'_out u hu))
      exact ⟨hnorm, v6attack_transv_congr_germs EventuallyEq.rfl (hA'_germ_out u hu).symm htr0⟩
  · -- `hFut_no_dp_A0'`
    intro j q hq u hEq u' hEq'
    by_cases hu : u.1 ∈ φ_A '' P_G
    · rcases hu with ⟨p, hp, hup⟩
      have hfc : f_core p = (W_fut j).wCore q := (hA'_core_in p hp u hup.symm).symm.trans hEq.symm
      obtain ⟨k, _, hqb, hfs⟩ := hFut_hit_patch p hp j q (v6attack_parabLensInt2D_sub hq) hfc
      by_cases hu' : u'.1 ∈ φ_A '' P_G
      · rcases hu' with ⟨p', hp', hup'⟩
        by_contra hne
        have hpne : p ≠ p' := fun h => hne (Subtype.ext (by rw [← hup, ← hup', h]))
        have hfc' : f_core p = f_core p' :=
          (hA'_core_in p hp u hup.symm).symm.trans (hEq.symm.trans (hEq'.symm.trans (hA'_core_in p' hp' u' hup'.symm)))
        exact hn2 p hp p' hp' hpne hfc' (Fin.succ k) q (Metric.ball_subset_closedBall hqb) hfs
      · exfalso
        have hu'D : u'.1 ∈ D_rest := hNo_ann p hp u' hu' (hfc.trans hEq'.symm)
        have hEq0 : f_core p = extSurf 0 u'.1 := by
          change f_core p = discCoreMap4D A₀.disc u'.1
          rw [v6attack_discCoreMap4D_eq_core, ← hA'_out u' hu', hEq', ← hfc]
        exact hn3 p hp 0 (Fin.succ k) u'.1 hu'D q (Metric.ball_subset_closedBall hqb)
          (Or.inl (Fin.succ_ne_zero k).symm) hEq0 hfs
    · by_cases hu' : u'.1 ∈ φ_A '' P_G
      · rcases hu' with ⟨p', hp', hup'⟩
        exfalso
        have hfc' : f_core p' = (W_fut j).wCore q := (hA'_core_in p' hp' u' hup'.symm).symm.trans hEq'
        obtain ⟨k, _, hqb, hfs⟩ := hFut_hit_patch p' hp' j q (v6attack_parabLensInt2D_sub hq) hfc'
        have huD : u.1 ∈ D_rest := hNo_ann p' hp' u hu (hfc'.trans hEq)
        have hEq0 : f_core p' = extSurf 0 u.1 := by
          change f_core p' = discCoreMap4D A₀.disc u.1
          rw [v6attack_discCoreMap4D_eq_core, ← hA'_out u hu, ← hEq, ← hfc']
        exact hn3 p' hp' 0 (Fin.succ k) u.1 huD q (Metric.ball_subset_closedBall hqb)
          (Or.inl (Fin.succ_ne_zero k).symm) hEq0 hfs
      · exact hFut_no_dp_A0 j q hq u (hEq.trans (hA'_out u hu)) u' ((hA'_out u' hu').symm.trans hEq')
  · -- `hFut_no_cross_A0'`
    intro j₁ j₂ hjne q hq u hEq hmem
    by_cases hu : u.1 ∈ φ_A '' P_G
    · rcases hu with ⟨p, hp, hup⟩
      rcases hmem with ⟨q₂, hq₂, hq₂eq⟩
      have hfc₁ : f_core p = (W_fut j₁).wCore q := (hA'_core_in p hp u hup.symm).symm.trans hEq.symm
      have hfc₂ : f_core p = (W_fut j₂).wCore q₂ := hfc₁.trans hq₂eq.symm
      obtain ⟨k₁, hk₁, hqb₁, hfs₁⟩ := hFut_hit_patch p hp j₁ q (v6attack_parabLensInt2D_sub hq) hfc₁
      obtain ⟨k₂, hk₂, hqb₂, hfs₂⟩ := hFut_hit_patch p hp j₂ q₂ hq₂ hfc₂
      have hkne : Fin.succ k₁ ≠ Fin.succ k₂ := fun h => hjne (hk₁.symm.trans ((congrArg (fun k => (source k).1) (Fin.succ_injective _ h)).trans hk₂))
      exact hn3 p hp (Fin.succ k₁) (Fin.succ k₂) q (Metric.ball_subset_closedBall hqb₁) q₂ (Metric.ball_subset_closedBall hqb₂)
        (Or.inl hkne) hfs₁ hfs₂
    · exact hFut_no_cross_A0 j₁ j₂ hjne q hq u (hEq.trans (hA'_out u hu)) hmem

end SingleCapPatchMove

#print axioms v6attack_transv_symm
#print axioms v6attack_transv_congr_germs
#print axioms v6attack_transv_comp_homeo_left
#print axioms v6attack_openCap_subset_of_range_subset
#print axioms v6attack_exists_clear_strip_width
#print axioms v6attack_cancel_one_cap_patch_step

end Poincare4DModern.Core
