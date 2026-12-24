import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMove4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePointsAvoiding4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FullGuideEnvelope4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The complete local Whitney move with full compact guide-strip
control, rather than only its final thin cancellation substrip. -/

noncomputable section
open Metric Set Filter Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff
namespace Poincare4DModern.Core
private lemma manifoldTransverseSign4D_congr_nhds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2 → M} {x y : Euc 2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y = manifoldTransverseSign4D orient α' β' x y := by
  have hαx : α x = α' x := hα.eq_of_nhds
  unfold manifoldTransverseSign4D
  rw [hαx]
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  have h1 : fderiv ℝ (chartAt Euc4 (α' x) ∘ α) x = fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x :=
    (hα.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  have h2 : fderiv ℝ (chartAt Euc4 (α' x) ∘ β) y = fderiv ℝ (chartAt Euc4 (α' x) ∘ β') y :=
    (hβ.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  rw [h1, h2]

private lemma manifoldTransverseSign4D_eq_pm_one_of_ne_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨ manifoldTransverseSign4D orient α β x y = -1 := by
  have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne
  have hts := transverseSign_eq_one_or_neg_one_of_isTransverseAt (show 2 + 2 = 4 by norm_num)
    (congrArg (chartAt Euc4 (α x)) hEq) (fun _ => htr hEq)
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x)) (α x) (mem_chart_source Euc4 (α x))
  unfold manifoldTransverseSign4D
  rcases hcs with h1 | h1 <;> rcases hts with h2 | h2 <;> simp [h1, h2]

set_option maxHeartbeats 12000000 in
/-- **Master Two-Scale Immersed Whitney Move on a Framed Patch (`whitney_move_twoScale_core_4d`)**:
Takes ANY `CleanWhitneyState` `S0` (with framing twist `m`), eliminates triple points, separates
`s`-coordinates, chooses two-scale widths `ε_inner ≪ ε_outer` and zero-blending shear move
`f_moved = Ψ_W' ∘ S_move ∘ K_B`, and proves:
1. Smooth immersion `f_moved` with bijective `fderiv` on `P_G × ClosedD2`, agreeing identically with
   `f_B (·, η • smoothClamp2DR (3/2) ·)` on an open collar of `∂P_G`,
2. Image `f_moved '' (P_G × ClosedD2) ⊆ S0.img_sub`,
3. Core `f_core` unchanged outside `M_strip`, disjoint from `K_disj`, and **ZERO intersections** with
   `Φ_col ∘ parabSheetF` (cancelling `{p_+, p_-}`!),
4. **`IsAlgebraicallyBalanced`** on every external surface `extSurf j` (with exact opposite-sign pairs),
5. **`IsAlgebraicallyBalanced`** on self-intersections inside `P_G × P_G` (4 self-double points = 2
   opposite-sign pairs per self-double point of `W`),
6. **ZERO triple points** among `f_core` on `P_G` and all `extSurf j`! -/
theorem whitney_move_twoScale_core_full_guides_with_homotopy_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {m : ℤ} {ρ_c r_W0 r_top0 : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hrtop0_lt : r_top0 < ρ_c / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {K_disj : Set M} (hKdisj_cl : IsClosed K_disj)
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    {extDom : Fin N_ext → Set (Euc 2)} (hext_cpt : ∀ j, IsCompact (extDom j))
    (S0 : CleanWhitneyState m r_W0 r_top0 Φ_col K_disj extSurf extDom)
    {A_F A_G : Set (Euc 2)} (hAF : IsCompact A_F) (hAG : IsCompact A_G)
    (hAFdom : Set.MapsTo parabSheetF A_F (Metric.thickening ρ_c parabLensBdry4D))
    (hAGdom : Set.MapsTo parabSheetG A_G (Metric.thickening ρ_c parabLensBdry4D))
    (hAFclear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_F,
      S0.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ≠ Φ_col (parabSheetF q))
    (hAGclear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_G,
      S0.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ≠ Φ_col (parabSheetG q))
    {t_00 s_00 : ℝ} (ht00 : 0 < t_00) (hs00 : 1 < s_00)
    {U_B : Set Euc4} (hUB_open : IsOpen U_B)
    {f_B : Euc4 → M}
    (hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B)
    (hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z))
    (hPG0_sub_UB : {z : Euc4 | |z 0| ≤ t_00 ∧ |z 1| ≤ s_00 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B)
    (hfB_core : ∀ t s : ℝ, |t| ≤ t_00 → |s| ≤ s_00 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) :
    ∃ (t_0 s_0 η : ℝ) (U_P U_col : Set (Euc 2)) (f_moved : Euc4 → M),
      0 < t_0 ∧ t_0 ≤ t_00 ∧ 1 < s_0 ∧ s_0 ≤ s_00 ∧ 0 < η ∧ η ≤ 1 ∧
      IsOpen U_P ∧ ({p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P) ∧
      IsOpen U_col ∧
      ({p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
        f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
      (∃ H_moved : ℝ → Euc4 → M,
        ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => H_moved p.1 p.2)
          (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) ∧
        (∀ τ : ℝ, 1 ≤ τ → ∀ z : Euc4, H_moved τ z = f_moved z) ∧
        (∀ τ : ℝ, τ ≤ 0 → ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P →
          H_moved τ z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
        (∀ τ : ℝ, ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
          H_moved τ z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)))) ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ S0.img_sub) ∧
      let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
      let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
      (∀ p ∈ P_G, f_core p ∉ K_disj) ∧
      (∀ p ∈ P_G, ∀ q ∈ A_F, f_core p ≠ Φ_col (parabSheetF q)) ∧
      (∀ p ∈ P_G, ∀ q ∈ A_G, f_core p = Φ_col (parabSheetG q) → p = q) ∧
      (∃ r_F_cancel > 0, r_F_cancel ≤ r_top0 ∧
        ∀ p ∈ P_G, ∀ q : Euc 2, |q 0| ≤ 1 + r_F_cancel / 8 → |q 1| ≤ r_F_cancel / 8 →
          f_core p ≠ Φ_col (parabSheetF q)) ∧
      (∀ j : Fin N_ext,
        IsAlgebraicallyBalanced {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom j ∧ f_core py.1 = extSurf j py.2}
          (fun py => manifoldTransverseSign4D orient f_core (extSurf j) py.1 py.2)) ∧
      IsAlgebraicallyBalanced {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2}
        (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, ∀ p₃ ∈ P_G, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        f_core p₁ = f_core p₂ → f_core p₁ ≠ f_core p₃) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, p₁ ≠ p₂ → f_core p₁ = f_core p₂ →
        ∀ j, ∀ y ∈ extDom j, f_core p₁ ≠ extSurf j y) ∧
      (∀ p ∈ P_G, ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂, (j₁ ≠ j₂ ∨ y₁ ≠ y₂) →
        f_core p = extSurf j₁ y₁ → f_core p ≠ extSurf j₂ y₂) ∧
      (∀ j p, p ∈ P_G → ∀ y ∈ extDom j, f_core p = extSurf j y →
        |p 0| < t_0 ∧ |p 1| < s_0 ∧ y ∈ interior (extDom j)) ∧
      (∀ p ∈ P_G, ∀ q ∈ P_G, p ≠ q → f_core p = f_core q →
        (|p 0| < t_0 ∧ |p 1| < s_0) ∧ (|q 0| < t_0 ∧ |q 1| < s_0)) := by
  classical
  -- Step 1: Eliminate all triple points of `S0`!
  let L_F := (Φ_col ∘ parabSheetF) '' A_F
  let L_G := (Φ_col ∘ parabSheetG) '' A_G
  let L := L_F ∪ L_G
  have hL : IsClosed L :=
    ((hAF.image_of_continuousOn
      (hΦ_sm.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn hAFdom)).union
      (hAG.image_of_continuousOn
      (hΦ_sm.continuousOn.comp parabSheetG_contDiff.continuous.continuousOn hAGdom))).isClosed
  have hLtr : ∀ p ∈ S0.tripleSet, S0.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∉ L := by
    intro p hp h
    have hpint : p ∈ parabLensInt2D := by
      rcases hp.2 with ⟨q,hq,_,_,hne,_,_,he,_⟩|⟨q,hq,hne,he,_⟩
      · exact (S0.dp_int p hp.1 q hq hne he).1
      · exact (S0.dp_int p hp.1 q hq hne he).1
    rcases h with ⟨q,hq,he⟩|⟨q,hq,he⟩
    · exact hAFclear p hpint q hq he.symm
    · exact hAGclear p hpint q hq he.symm
  obtain ⟨r_W1, r_top1, S1, hrt1_le0, hS1_img, hS1_notr,hpres⟩ :=
    eliminate_whitney_triple_points_avoiding_4d hKdisj_cl hext_sm hext_cpt S0 hL hLtr

  let wCore1 : Euc 2 → M := fun p => S1.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  -- Step 2: Enumerate unordered self-double points of `wCore1` (`Fin m_dp`) and external intersections (`Fin m_ext`)!
  let D_ord : Set (Euc 2 × Euc 2) := {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
    (pq.1 0 < pq.2 0 ∨ (pq.1 0 = pq.2 0 ∧ pq.1 1 < pq.2 1)) ∧ wCore1 pq.1 = wCore1 pq.2}
  have hDord_fin : D_ord.Finite := S1.dp_fin.subset fun pq hpq =>
    ⟨hpq.1, hpq.2.1, fun h => by rcases hpq.2.2.1 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> exact lt_irrefl _ hlt, hpq.2.2.2⟩
  let L_dp : List (Euc 2 × Euc 2) := hDord_fin.toFinset.toList
  let m_dp : ℕ := L_dp.length
  let a_orig : Fin m_dp → Euc 2 := fun r => (L_dp.get r).1
  let b_orig : Fin m_dp → Euc 2 := fun r => (L_dp.get r).2
  have hdp_mem : ∀ r : Fin m_dp, (a_orig r, b_orig r) ∈ D_ord := fun r =>
    hDord_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem L_dp r))
  have hdp_ne : ∀ r : Fin m_dp, a_orig r ≠ b_orig r := fun r h => by
    rcases (hdp_mem r).2.2.1 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> exact lt_irrefl _ hlt
  have hdp_int1 : ∀ r : Fin m_dp, a_orig r ∈ parabLensInt2D ∧ b_orig r ∈ parabLensInt2D := fun r =>
    S1.dp_int (a_orig r) (hdp_mem r).1 (b_orig r) (hdp_mem r).2.1 (hdp_ne r) (hdp_mem r).2.2.2
  have hdp_nodup : L_dp.Nodup := Finset.nodup_toList _
  have hdp_all_disj : ∀ r₁ r₂ : Fin m_dp, r₁ ≠ r₂ →
      a_orig r₁ ≠ a_orig r₂ ∧ a_orig r₁ ≠ b_orig r₂ ∧ b_orig r₁ ≠ a_orig r₂ ∧ b_orig r₁ ≠ b_orig r₂ := by
    intro r₁ r₂ hne
    have hpair_ne : (a_orig r₁, b_orig r₁) ≠ (a_orig r₂, b_orig r₂) := fun h =>
      hne (hdp_nodup.get_inj_iff.mp h)
    have hno3 : ∀ p q₁ q₂ : Euc 2, p ∈ parabLens2D → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
        p ≠ q₁ → p ≠ q₂ → wCore1 p = wCore1 q₁ → wCore1 p = wCore1 q₂ → q₁ = q₂ := by
      intro p q₁ q₂ hpL hq1L hq2L h1 h2 hE1 hE2
      by_contra hqne
      have hmem : p ∈ S1.tripleSet := ⟨hpL, Or.inl ⟨q₁, hq1L, q₂, hq2L, h1, h2, hqne, hE1, hE2⟩⟩
      rw [hS1_notr] at hmem; exact hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hpair_ne; refine Prod.ext h ?_
      exact hno3 (a_orig r₁) (b_orig r₁) (b_orig r₂) (hdp_mem r₁).1 (hdp_mem r₁).2.1 (hdp_mem r₂).2.1
        (hdp_ne r₁) (h ▸ hdp_ne r₂) (hdp_mem r₁).2.2.2 (h ▸ (hdp_mem r₂).2.2.2)
    · intro h
      have hb_eq : b_orig r₁ = a_orig r₂ :=
        hno3 (a_orig r₁) (b_orig r₁) (a_orig r₂) (hdp_mem r₁).1 (hdp_mem r₁).2.1 (hdp_mem r₂).1
          (hdp_ne r₁) (h ▸ (hdp_ne r₂).symm) (hdp_mem r₁).2.2.2 (h ▸ (hdp_mem r₂).2.2.2.symm)
      rcases (hdp_mem r₁).2.2.1 with h1 | ⟨h1a, h1b⟩ <;> rcases (hdp_mem r₂).2.2.1 with h2 | ⟨h2a, h2b⟩ <;>
        rw [h, hb_eq] at * <;> linarith
    · intro h
      have ha_eq : a_orig r₁ = b_orig r₂ :=
        hno3 (b_orig r₁) (a_orig r₁) (b_orig r₂) (hdp_mem r₁).2.1 (hdp_mem r₁).1 (hdp_mem r₂).2.1
          (hdp_ne r₁).symm (h ▸ hdp_ne r₂) (hdp_mem r₁).2.2.2.symm (h ▸ (hdp_mem r₂).2.2.2)
      rcases (hdp_mem r₁).2.2.1 with h1 | ⟨h1a, h1b⟩ <;> rcases (hdp_mem r₂).2.2.1 with h2 | ⟨h2a, h2b⟩ <;>
        rw [h, ha_eq] at * <;> linarith
    · intro h; apply hpair_ne; refine Prod.ext ?_ h
      exact hno3 (b_orig r₁) (a_orig r₁) (a_orig r₂) (hdp_mem r₁).2.1 (hdp_mem r₁).1 (hdp_mem r₂).1
        (hdp_ne r₁).symm (h ▸ (hdp_ne r₂).symm) (hdp_mem r₁).2.2.2.symm (h ▸ (hdp_mem r₂).2.2.2.symm)
  let E_all : Set (Fin N_ext × Euc 2 × Euc 2) :=
    {jpy | jpy.2.1 ∈ parabLens2D ∧ jpy.2.2 ∈ extDom jpy.1 ∧ wCore1 jpy.2.1 = extSurf jpy.1 jpy.2.2}
  have hEall_fin : E_all.Finite := by
    have hsub : E_all ⊆ ⋃ j : Fin N_ext, (fun py : Euc 2 × Euc 2 => (j, py)) ''
        {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧ py.2 ∈ extDom j ∧ wCore1 py.1 = extSurf j py.2} := by
      rintro ⟨j, p, y⟩ h; exact Set.mem_iUnion.mpr ⟨j, (p, y), h, rfl⟩
    exact (Set.finite_iUnion fun j => (S1.ext_fin j).image _).subset hsub
  let L_ext : List (Fin N_ext × Euc 2 × Euc 2) := hEall_fin.toFinset.toList
  let m_ext : ℕ := L_ext.length
  let j_ext : Fin m_ext → Fin N_ext := fun k => (L_ext.get k).1
  let p_orig : Fin m_ext → Euc 2 := fun k => (L_ext.get k).2.1
  let y_ext : Fin m_ext → Euc 2 := fun k => (L_ext.get k).2.2
  have hext_mem : ∀ k : Fin m_ext, p_orig k ∈ parabLens2D ∧ y_ext k ∈ extDom (j_ext k) ∧
      wCore1 (p_orig k) = extSurf (j_ext k) (y_ext k) := fun k =>
    hEall_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem L_ext k))
  have hext_int1 : ∀ k : Fin m_ext, p_orig k ∈ parabLensInt2D := fun k =>
    S1.ext_int (j_ext k) (p_orig k) (hext_mem k).1 (y_ext k) (hext_mem k).2.1 (hext_mem k).2.2
  have hext_nodup : L_ext.Nodup := Finset.nodup_toList _
  have hext_p_inj : Function.Injective p_orig := fun k₁ k₂ hEq => by
    by_contra hne
    have hne_tr : (j_ext k₁, p_orig k₁, y_ext k₁) ≠ (j_ext k₂, p_orig k₂, y_ext k₂) := fun h =>
      hne (hext_nodup.get_inj_iff.mp h)
    have hjy_ne : j_ext k₁ ≠ j_ext k₂ ∨ y_ext k₁ ≠ y_ext k₂ := by
      by_contra hnot; push Not at hnot
      exact hne_tr (Prod.ext hnot.1 (Prod.ext hEq hnot.2))
    exact S1.ext_no_dp_on_W (j_ext k₁) (j_ext k₂) (y_ext k₁) (hext_mem k₁).2.1 (y_ext k₂) (hext_mem k₂).2.1
      hjy_ne ((hext_mem k₁).2.2.symm.trans (hEq ▸ (hext_mem k₂).2.2)) (p_orig k₁) (hext_mem k₁).1 (hext_mem k₁).2.2
  have hext_disj_dp : ∀ (k : Fin m_ext) (r : Fin m_dp), p_orig k ≠ a_orig r ∧ p_orig k ≠ b_orig r := by
    intro k r; constructor <;> intro hEq
    · have hmem : a_orig r ∈ S1.tripleSet := ⟨(hdp_mem r).1, Or.inr ⟨b_orig r, (hdp_mem r).2.1, hdp_ne r,
        (hdp_mem r).2.2.2, j_ext k, y_ext k, (hext_mem k).2.1, hEq ▸ (hext_mem k).2.2⟩⟩
      rw [hS1_notr] at hmem; exact hmem
    · have hmem : b_orig r ∈ S1.tripleSet := ⟨(hdp_mem r).2.1, Or.inr ⟨a_orig r, (hdp_mem r).1, (hdp_ne r).symm,
        (hdp_mem r).2.2.2.symm, j_ext k, y_ext k, (hext_mem k).2.1, hEq ▸ (hext_mem k).2.2⟩⟩
      rw [hS1_notr] at hmem; exact hmem
  -- Step 3: Horizontal interior shear `separate_whitney_dp_s_coords` separating ALL `s`-coordinates!
  let P_bad : Set (Euc 2) := Set.range a_orig ∪ Set.range b_orig ∪ Set.range p_orig
  have hPbad_fin : P_bad.Finite := ((Set.finite_range a_orig).union (Set.finite_range b_orig)).union (Set.finite_range p_orig)
  have hPbad_int : P_bad ⊆ parabLensInt2D := by
    rintro p ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨k, rfl⟩)
    · exact (hdp_int1 r).1
    · exact (hdp_int1 r).2
    · exact hext_int1 k
  obtain ⟨Φ_sh, Φ_sh2, r_W2, r_top2, hrW2_pos, hrW2_le, hrtop2_pos, hrtop2_leW, hrtop2_le1,
    hΦsh_cd, hΦsh_inv_cd, hΦsh2_cd, hΦsh2_inv_cd, hΦsh_emb, hΦsh_inv_emb,
    hΦsh2_lens, hΦsh2_int, hΦsh_th_sub, hΦsh_fix_bdry, hsep_s⟩ :=
    separate_whitney_dp_s_coords S1.rW_pos S1.rtop_pos hPbad_fin hPbad_int
  let Ψ_W : Euc4 → M := S1.Ψ_W ∘ Φ_sh.symm
  let wCore : Euc 2 → M := fun p => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  have hwCore_eq : ∀ p : Euc 2, wCore p = wCore1 (Φ_sh2.symm p) := fun p => by
    change S1.Ψ_W (Φ_sh.symm (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) = _
    rw [hΦsh_inv_emb p]
  let a_dp : Fin m_dp → Euc 2 := fun r => Φ_sh2 (a_orig r)
  let b_dp : Fin m_dp → Euc 2 := fun r => Φ_sh2 (b_orig r)
  let p_ext : Fin m_ext → Euc 2 := fun k => Φ_sh2 (p_orig k)
  have ha_int : ∀ r, a_dp r ∈ parabLensInt2D := fun r => (hΦsh2_int _).mpr (hdp_int1 r).1
  have hb_int : ∀ r, b_dp r ∈ parabLensInt2D := fun r => (hΦsh2_int _).mpr (hdp_int1 r).2
  have hp_int : ∀ k, p_ext k ∈ parabLensInt2D := fun k => (hΦsh2_int _).mpr (hext_int1 k)
  have hΨW_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W2 parabLens4D) :=
    S1.sm.comp hΦsh_inv_cd.contMDiff.contMDiffOn fun z hz => hΦsh_th_sub ⟨z, hz, rfl⟩
  have hΦsh_inv_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Φ_sh.symm z) := fun z => by
    have hcomp : (Φ_sh : Euc4 → Euc4) ∘ Φ_sh.symm = id := funext Φ_sh.apply_symm_apply
    have h1 := ((hΦsh_cd.differentiable (by simp) _).hasFDerivAt.comp z
      (hΦsh_inv_cd.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hcomp, fderiv_id] at h1
    have hinj : Function.Injective (fderiv ℝ Φ_sh.symm z) := fun u v hEq => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) h1
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hb, hEq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΨW_bij : ∀ z ∈ Metric.thickening r_W2 parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (S1.Ψ_W (Φ_sh.symm z)) ∘ S1.Ψ_W) (Φ_sh.symm z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S1.Ψ_W (Φ_sh.symm z))) (S1.Ψ_W (Φ_sh.symm z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (S1.sm.contMDiffAt
        (Metric.isOpen_thickening.mem_nhds (hΦsh_th_sub ⟨z, hz, rfl⟩))))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Φ_sh.symm z := hΦsh_inv_cd.differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S1.Ψ_W (Φ_sh.symm z)) ∘ S1.Ψ_W) ∘ Φ_sh.symm) z)
    rw [(hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv]
    exact (S1.bij (Φ_sh.symm z) (hΦsh_th_sub ⟨z, hz, rfl⟩)).comp (hΦsh_inv_bij z)
  have hΨW_eq_top : ∀ z ∈ Metric.thickening r_top2 parabLensBdry4D, Ψ_W z = Φ_col (topTwistDiffeo m z) := fun z hz => by
    change S1.Ψ_W (Φ_sh.symm z) = Φ_col (topTwistDiffeo m z)
    rw [(hΦsh_fix_bdry z hz).2]
    exact S1.eq_top z (Metric.thickening_mono hrtop2_le1 _ hz)
  have hΦsh2_inv_bij : ∀ p : Euc 2, Function.Bijective (fderiv ℝ Φ_sh2.symm p) := fun p => by
    have hcomp : (Φ_sh2 : Euc 2 → Euc 2) ∘ Φ_sh2.symm = id := funext Φ_sh2.apply_symm_apply
    have h1 := ((hΦsh2_cd.differentiable (by simp) _).hasFDerivAt.comp p
      (hΦsh2_inv_cd.differentiable (by simp) p).hasFDerivAt).fderiv
    rw [hcomp, fderiv_id] at h1
    have hinj : Function.Injective (fderiv ℝ Φ_sh2.symm p) := fun u v hEq => by
      have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) h1
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hb, hEq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hwCore_tr_ext : ∀ k : Fin m_ext, IsManifoldTransverseAt 4 wCore (extSurf (j_ext k)) (p_ext k) (y_ext k) := fun k hEq => by
    have hEq1 : wCore1 (p_orig k) = extSurf (j_ext k) (y_ext k) := (hext_mem k).2.2
    have htr1 := S1.ext_tr (j_ext k) (p_orig k) (hext_mem k).1 (y_ext k) (hext_mem k).2.1 hEq1
    have hcomp_eq : chartAt Euc4 (wCore (p_ext k)) ∘ wCore = (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) ∘ Φ_sh2.symm := by
      funext p; dsimp only [Function.comp_def]; rw [hwCore_eq p, hwCore_eq (p_ext k), Φ_sh2.symm_apply_apply]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (wCore1 (p_orig k))) (wCore1 (p_orig k)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
      have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contMDiff
        fin_cases i; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
      have hsm1 := (S1.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening S1.rW_pos parabLens4D ⟨rfl, rfl, (hext_mem k).1.1, (hext_mem k).1.2.1, (hext_mem k).1.2.2⟩))).comp _ hcore_in.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hsm1)).differentiableAt (by simp)
    have hfd_w : fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ wCore) (p_ext k) =
        (fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)).comp (fderiv ℝ Φ_sh2.symm (p_ext k)) := by
      rw [hcomp_eq]
      have h1 : HasFDerivAt (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1)
          (fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)) (Φ_sh2.symm (p_ext k)) := by
        rw [Φ_sh2.symm_apply_apply]; exact hd1.hasFDerivAt
      exact (h1.comp (p_ext k) (hΦsh2_inv_cd.differentiable (by simp) (p_ext k)).hasFDerivAt).fderiv
    have hrange_eq : LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ wCore) (p_ext k)).toLinearMap =
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)).toLinearMap := by
      rw [hfd_w]
      change LinearMap.range ((fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)).toLinearMap.comp (fderiv ℝ Φ_sh2.symm (p_ext k)).toLinearMap) = _
      rw [LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (hΦsh2_inv_bij (p_ext k)).2, Submodule.map_top]
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ wCore) (p_ext k)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ extSurf (j_ext k)) (y_ext k)).toLinearMap = ⊤
    rw [hrange_eq, hwCore_eq (p_ext k), Φ_sh2.symm_apply_apply]
    exact htr1
  have hwCore_tr_dp : ∀ r : Fin m_dp, IsManifoldTransverseAt 4 wCore wCore (b_dp r) (a_dp r) := fun r hEq => by
    have hEq1 : wCore1 (b_orig r) = wCore1 (a_orig r) := (hdp_mem r).2.2.2.symm
    have htr1 := S1.self_tr (b_orig r) (hdp_mem r).2.1 (a_orig r) (hdp_mem r).1 (hdp_ne r).symm hEq1
    have hch_eq : wCore (b_dp r) = wCore1 (b_orig r) := by rw [hwCore_eq, Φ_sh2.symm_apply_apply]
    have hcomp_eq : chartAt Euc4 (wCore (b_dp r)) ∘ wCore = (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) ∘ Φ_sh2.symm := by
      funext p; dsimp only [Function.comp_def]; rw [hch_eq, hwCore_eq p]
    have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contMDiff
      fin_cases i; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
    have hrange_at : ∀ p_o : Euc 2, p_o ∈ parabLens2D → wCore1 p_o = wCore1 (b_orig r) →
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (Φ_sh2 p_o)).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o).toLinearMap := fun p_o hpL hpoEq => by
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o := by
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (wCore1 (b_orig r))) (wCore1 p_o) := by
          rw [hpoEq]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
        have hsm1 := (S1.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (Metric.self_subset_thickening S1.rW_pos parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩))).comp _ hcore_in.contMDiffAt
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hsm1)).differentiableAt (by simp)
      have hfd : fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (Φ_sh2 p_o) =
          (fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o).comp (fderiv ℝ Φ_sh2.symm (Φ_sh2 p_o)) := by
        rw [hcomp_eq]
        have h1 : HasFDerivAt (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1)
            (fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o) (Φ_sh2.symm (Φ_sh2 p_o)) := by
          rw [Φ_sh2.symm_apply_apply]; exact hd1.hasFDerivAt
        exact (h1.comp (Φ_sh2 p_o) (hΦsh2_inv_cd.differentiable (by simp) (Φ_sh2 p_o)).hasFDerivAt).fderiv
      rw [hfd]
      change LinearMap.range ((fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o).toLinearMap.comp (fderiv ℝ Φ_sh2.symm (Φ_sh2 p_o)).toLinearMap) = _
      rw [LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (hΦsh2_inv_bij (Φ_sh2 p_o)).2, Submodule.map_top]
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (b_dp r)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (a_dp r)).toLinearMap = ⊤
    rw [hrange_at (b_orig r) (hdp_mem r).2.1 rfl, hrange_at (a_orig r) (hdp_mem r).1 (hdp_mem r).2.2.2]
    exact htr1
  -- Step 4: Minimum `s`-spacing `δ_s0` across ALL `a_dp, b_dp, p_ext`, and boundary clearance `r_clr`!
  let S_all : Finset (Euc 2) := (Finset.univ.image a_dp) ∪ (Finset.univ.image b_dp) ∪ (Finset.univ.image p_ext)
  have hSall_s_inj : ∀ p ∈ S_all, ∀ q ∈ S_all, p ≠ q → p 0 ≠ q 0 := fun p hp q hq hne => by
    have hmem : ∀ x ∈ S_all, Φ_sh2.symm x ∈ P_bad := fun x hx => by
      simp only [S_all, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨k, rfl⟩
      · exact Or.inl (Or.inl ⟨r, (Φ_sh2.symm_apply_apply _).symm⟩)
      · exact Or.inl (Or.inr ⟨r, (Φ_sh2.symm_apply_apply _).symm⟩)
      · exact Or.inr ⟨k, (Φ_sh2.symm_apply_apply _).symm⟩
    have h1 := hsep_s (Φ_sh2.symm p) (hmem p hp) (Φ_sh2.symm q) (hmem q hq)
      (fun h => hne (Φ_sh2.symm.injective h))
    simpa [Φ_sh2.apply_symm_apply] using h1
  have hSall_int : ∀ p ∈ S_all, p ∈ parabLensInt2D := fun p hp => by
    simp only [S_all, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨k, rfl⟩
    · exact ha_int r
    · exact hb_int r
    · exact hp_int k
  let pairs_s := (S_all ×ˢ S_all).filter fun pq => pq.1 ≠ pq.2
  let d_s_min : ℝ := if hne : pairs_s.Nonempty then (pairs_s.image fun pq => |pq.1 0 - pq.2 0|).min' (hne.image _) else 1
  have hds_min_pos : 0 < d_s_min := by
    dsimp [d_s_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
      rcases Finset.mem_filter.mp hpq with ⟨hpr, hne_pq⟩
      rcases Finset.mem_product.mp hpr with ⟨hp1, hp2⟩
      exact abs_pos.mpr (sub_ne_zero.mpr (hSall_s_inj pq.1 hp1 pq.2 hp2 hne_pq))
    · exact zero_lt_one
  let d_y_min : ℝ := if hne : S_all.Nonempty then
    (S_all.image fun p => min ((1 - |p 0|) / 4) (min ((1 - p 0 ^ 2 - p 1) / 4) ((p 1 - (p 0 ^ 2 - 1)) / 4))).min' (hne.image _) else 1
  have hdy_min_pos : 0 < d_y_min := by
    dsimp [d_y_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      have hint := hSall_int p hp
      exact lt_min (by linarith [hint.1]) (lt_min (by linarith [hint.2.2]) (by linarith [hint.2.1]))
    · exact zero_lt_one
  let r_loc0 : ℝ := min (d_s_min / 8) (min (d_y_min / 2) (r_W2 / 4))
  have hrloc0_pos : 0 < r_loc0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Also minimum separation between `y_ext k₁, y_ext k₂` with `j_ext k₁ = j_ext k₂` and `k₁ ≠ k₂`!
  let pairs_y := (Finset.univ ×ˢ Finset.univ : Finset (Fin m_ext × Fin m_ext)).filter fun kk =>
    kk.1 ≠ kk.2 ∧ j_ext kk.1 = j_ext kk.2
  let d_y_ext : ℝ := if hne : pairs_y.Nonempty then (pairs_y.image fun kk => ‖y_ext kk.1 - y_ext kk.2‖).min' (hne.image _) else 1
  have hdyext_pos : 0 < d_y_ext := by
    dsimp [d_y_ext]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨kk, hkk, rfl⟩
      rcases Finset.mem_filter.mp hkk with ⟨_, hne_k, hj_eq⟩
      refine norm_sub_pos_iff.mpr fun hy_eq => hne_k ?_
      have hp_eq : p_orig kk.1 = p_orig kk.2 := by
        by_contra hpn
        have hW_eq : wCore1 (p_orig kk.1) = wCore1 (p_orig kk.2) := by
          rw [(hext_mem kk.1).2.2, (hext_mem kk.2).2.2, hj_eq, hy_eq]
        have hmem : p_orig kk.1 ∈ S1.tripleSet := ⟨(hext_mem kk.1).1, Or.inr ⟨p_orig kk.2, (hext_mem kk.2).1, hpn,
          hW_eq, j_ext kk.1, y_ext kk.1, (hext_mem kk.1).2.1, (hext_mem kk.1).2.2⟩⟩
        rw [hS1_notr] at hmem; exact hmem
      exact hext_p_inj hp_eq
    · exact zero_lt_one
  -- Step 5: Run `whitneyMove_local_pair_of_transverse_graph` at EVERY `p_ext k` AND EVERY `b_dp r`!
  have hext_loc : ∀ k : Fin m_ext, ∃ (r_loc r_y δ_s_loc : ℝ),
      0 < r_loc ∧ r_loc ≤ r_loc0 ∧ 0 < r_y ∧ r_y ≤ d_y_ext / 4 ∧ 0 < δ_s_loc ∧ δ_s_loc ≤ r_loc ∧
      Metric.ball (y_ext k) r_y ⊆ extDom (j_ext k) ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc ⊆ Metric.thickening r_W2 parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc) ∧
      (∀ y ∈ Metric.closedBall (y_ext k) r_y,
        extSurf (j_ext k) y ∈ Ψ_W '' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc) ∧
      ∀ δ_mv : ℝ, 0 < δ_mv → ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_max →
        (∀ s, |s - (p_ext k) 0| ≤ δ_s_loc → ε_fun s = ε) →
        ∃ (p_pos p_neg y_pos y_neg : Euc 2),
          0 < p_pos 0 ∧ p_pos 0 < ε ∧ -ε < p_neg 0 ∧ p_neg 0 < 0 ∧
          |p_pos 1 - (p_ext k) 0| < δ_s_loc ∧ |p_neg 1 - (p_ext k) 0| < δ_s_loc ∧
          whitneyMovedCoreVar δ_mv ε_fun p_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc ∧
          whitneyMovedCoreVar δ_mv ε_fun p_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc ∧
          y_pos ∈ Metric.ball (y_ext k) r_y ∧ y_neg ∈ Metric.ball (y_ext k) r_y ∧
          p_pos ≠ p_neg ∧ y_pos ≠ y_neg ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos) = extSurf (j_ext k) y_pos ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg) = extSurf (j_ext k) y_neg ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) p_pos y_pos ≠ 0 ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) p_pos y_pos =
            -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) p_neg y_neg ∧
          (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (y_ext k) r_y,
            |p 0| ≤ ε → |p 1 - (p_ext k) 0| ≤ δ_s_loc →
            whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc →
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = extSurf (j_ext k) y →
            (p = p_pos ∧ y = y_pos) ∨ (p = p_neg ∧ y = y_neg)) := fun k => by
    have hy_int := S1.ext_dom_int (j_ext k) (p_orig k) (hext_mem k).1 (y_ext k) (hext_mem k).2.1 (hext_mem k).2.2
    obtain ⟨r_yi, hryi_pos, hryi_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (y_ext k) hy_int
    obtain ⟨rl, ry, δs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij (hp_int k) (hext_sm (j_ext k))
        (by change wCore (p_ext k) = _; rw [hwCore_eq, Φ_sh2.symm_apply_apply]; exact (hext_mem k).2.2)
        (hwCore_tr_ext k) hrloc0_pos (lt_min (show (0 : ℝ) < d_y_ext / 4 by positivity) hryi_pos)
    exact ⟨rl, ry, δs, h1, h2, h3, h4.trans (min_le_left _ _), h5, h6,
      (Metric.ball_subset_ball (h4.trans (min_le_right _ _))).trans (hryi_sub.trans interior_subset),
      h7, h8, h9, h10⟩
  choose r_loc_ext r_y_ext δ_s_ext hrle_pos hrle_le hrye_pos hrye_le hδse_pos hδse_le hrye_in_dom hbe_th hbe_inj hbe_cov hext_pair using hext_loc
  -- Global smooth extension `wCore_glob` of `wCore` near `a_dp r` (using `smoothClamp2DR` into `ball (a_dp r) (d_y_min/2)`)!
  let wCore_at_a : Fin m_dp → Euc 2 → M := fun r p =>
    wCore (a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r))
  have hwa_in_int : ∀ r (p : Euc 2), a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r) ∈ parabLensInt2D := fun r p => by
    have hlt : ‖smoothClamp2DR (d_y_min / 4) (p - a_dp r)‖ < d_y_min / 2 := by
      have := smoothClamp2DR_norm_lt (by positivity : (0 : ℝ) < d_y_min / 4) (p - a_dp r); linarith
    have ha_mem : a_dp r ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    have hdy_le : d_y_min ≤ min ((1 - |(a_dp r) 0|) / 4) (min ((1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4)
        (((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4)) := by
      dsimp only [d_y_min]; rw [dif_pos ⟨a_dp r, ha_mem⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a_dp r, ha_mem, rfl⟩)
    set q := a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)
    have hq_dist : ‖q - a_dp r‖ < d_y_min / 2 := by simpa [q] using hlt
    have h0 : |q 0 - (a_dp r) 0| < d_y_min / 2 :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (q - a_dp r) (0 : Fin 2))).trans_lt hq_dist
    have h1 : |q 1 - (a_dp r) 1| < d_y_min / 2 :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (q - a_dp r) (1 : Fin 2))).trans_lt hq_dist
    have ha_lt1 : |(a_dp r) 0| < 1 := (ha_int r).1
    have hq0_lt1 : |q 0| < 1 := by
      have htri : |q 0| ≤ |(a_dp r) 0| + |q 0 - (a_dp r) 0| := by
        simpa only [add_sub_cancel] using abs_add_le ((a_dp r) 0) (q 0 - (a_dp r) 0)
      have : d_y_min ≤ (1 - |(a_dp r) 0|) / 4 := hdy_le.trans (min_le_left _ _)
      linarith
    have hsq_diff : |q 0 ^ 2 - (a_dp r) 0 ^ 2| < d_y_min := by
      rw [show q 0 ^ 2 - (a_dp r) 0 ^ 2 = (q 0 + (a_dp r) 0) * (q 0 - (a_dp r) 0) by ring, abs_mul]
      have hsum : |q 0 + (a_dp r) 0| < 2 := (abs_add_le (q 0) ((a_dp r) 0)).trans_lt (by linarith)
      calc |q 0 + (a_dp r) 0| * |q 0 - (a_dp r) 0| ≤ 2 * |q 0 - (a_dp r) 0| := mul_le_mul_of_nonneg_right hsum.le (abs_nonneg _)
        _ < d_y_min := by linarith
    have hdy_hi : d_y_min ≤ (1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4 :=
      hdy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdy_lo : d_y_min ≤ ((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4 :=
      hdy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨hq0_lt1, by linarith [(abs_lt.mp h1).1, (abs_lt.mp hsq_diff).2, hdy_lo, hdy_min_pos],
      by linarith [(abs_lt.mp h1).2, (abs_lt.mp hsq_diff).2, hdy_hi, hdy_min_pos]⟩
  have hwa_sm : ∀ r : Fin m_dp, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (wCore_at_a r) := fun r => by
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ),
        (a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)) 0,
        (a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)) 1, 0]) := by
      have ha_cd : ContDiff ℝ ∞ (fun p : Euc 2 => a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)) :=
        contDiff_const.add ((smoothClamp2DR_contDiff (d_y_min / 4)).comp (contDiff_id.sub contDiff_const))
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp ha_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp ha_cd
      · exact contDiff_const
    exact hΨW_sm.comp_contMDiff h1.contMDiff fun p =>
      Metric.self_subset_thickening hrW2_pos parabLens4D
        ⟨rfl, rfl, (hwa_in_int r p).1.le, (hwa_in_int r p).2.1.le, (hwa_in_int r p).2.2.le⟩
  have hwa_eq_near : ∀ r : Fin m_dp, ∀ p : Euc 2, ‖p - a_dp r‖ ≤ d_y_min / 4 → wCore_at_a r p = wCore p := fun r p hp => by
    dsimp only [wCore_at_a]; rw [smoothClamp2DR_eq_self (by positivity) hp, add_sub_cancel]
  -- Injective radius `r_a r ≤ min r_loc0 (d_y_min / 4)` around `z_{a_dp r}` for `Ψ_W` (chosen BEFORE `hdp_b_loc` so `r_a_y r ≤ r_a r / 2`!)
  have hr_a_ex : ∀ r : Fin m_dp, ∃ r_a > 0, r_a ≤ min r_loc0 (d_y_min / 4) ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) r_a ⊆ Metric.thickening r_W2 parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) r_a) := fun r => by
    let za : Euc4 := WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]
    have hza_th : za ∈ Metric.thickening r_W2 parabLens4D :=
      Metric.self_subset_thickening hrW2_pos parabLens4D ⟨rfl, rfl, (ha_int r).1.le, (ha_int r).2.1.le, (ha_int r).2.2.le⟩
    obtain ⟨Wloc, hWloc_open, hza_W, hWloc_sub, hWloc_inj⟩ :=
      exists_open_nhds_injOn_of_bij_fderiv_4d Metric.isOpen_thickening hΨW_sm hza_th (hΨW_bij za hza_th)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hWloc_open za hza_W
    refine ⟨min ρ (min r_loc0 (d_y_min / 4)), lt_min hρ_pos (lt_min hrloc0_pos (by positivity)), min_le_right _ _,
      ((Metric.ball_subset_ball (min_le_left _ _)).trans hρ_sub).trans hWloc_sub,
      hWloc_inj.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hρ_sub)⟩
  choose r_a hra_pos hra_le hba_th hba_inj using hr_a_ex
  have hdp_b_loc : ∀ r : Fin m_dp, ∃ (r_loc_b r_a_y δ_s_b : ℝ),
      0 < r_loc_b ∧ r_loc_b ≤ r_loc0 ∧ 0 < r_a_y ∧ r_a_y ≤ min (r_a r / 2) (d_y_min / 8) ∧ 0 < δ_s_b ∧ δ_s_b ≤ r_loc_b ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b ⊆ Metric.thickening r_W2 parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b) ∧
      (∀ y ∈ Metric.closedBall (a_dp r) r_a_y,
        wCore_at_a r y ∈ Ψ_W '' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b) ∧
      ∀ δ_mv : ℝ, 0 < δ_mv → ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_max →
        (∀ s, |s - (b_dp r) 0| ≤ δ_s_b → ε_fun s = ε) →
        ∃ (p_pos p_neg y_pos y_neg : Euc 2),
          0 < p_pos 0 ∧ p_pos 0 < ε ∧ -ε < p_neg 0 ∧ p_neg 0 < 0 ∧
          |p_pos 1 - (b_dp r) 0| < δ_s_b ∧ |p_neg 1 - (b_dp r) 0| < δ_s_b ∧
          whitneyMovedCoreVar δ_mv ε_fun p_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b ∧
          whitneyMovedCoreVar δ_mv ε_fun p_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b ∧
          y_pos ∈ Metric.ball (a_dp r) r_a_y ∧ y_neg ∈ Metric.ball (a_dp r) r_a_y ∧
          p_pos ≠ p_neg ∧ y_pos ≠ y_neg ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos) = wCore_at_a r y_pos ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg) = wCore_at_a r y_neg ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (wCore_at_a r) p_pos y_pos ≠ 0 ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (wCore_at_a r) p_pos y_pos =
            -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (wCore_at_a r) p_neg y_neg ∧
          (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (a_dp r) r_a_y,
            |p 0| ≤ ε → |p 1 - (b_dp r) 0| ≤ δ_s_b →
            whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b →
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = wCore_at_a r y →
            (p = p_pos ∧ y = y_pos) ∨ (p = p_neg ∧ y = y_neg)) := fun r => by
    have hEq_ba : wCore (b_dp r) = wCore_at_a r (a_dp r) := by
      rw [hwa_eq_near r (a_dp r) (by simp; positivity), hwCore_eq, hwCore_eq, Φ_sh2.symm_apply_apply, Φ_sh2.symm_apply_apply]
      exact (hdp_mem r).2.2.2.symm
    have htr_ba : IsManifoldTransverseAt 4 wCore (wCore_at_a r) (b_dp r) (a_dp r) := by
      intro _
      have hev : wCore_at_a r =ᶠ[𝓝 (a_dp r)] wCore :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < d_y_min / 4)))
          fun p hp => hwa_eq_near r p (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp))
      have htr0 := hwCore_tr_dp r (by rw [← hwa_eq_near r (a_dp r) (by simp; positivity)]; exact hEq_ba)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (b_dp r)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore_at_a r) (a_dp r)).toLinearMap = ⊤
      rw [(hev.fun_comp (chartAt Euc4 (wCore (b_dp r)))).fderiv_eq]
      exact htr0
    exact whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij (hb_int r) (hwa_sm r)
      hEq_ba htr_ba hrloc0_pos (lt_min (half_pos (hra_pos r)) (by positivity))
  choose r_loc_b r_a_y δ_s_b hrlb_pos hrlb_le hray_pos hray_le hδsb_pos hδsb_le hbb_th hbb_inj hbb_cov hdp_b_pair using hdp_b_loc
  -- Step 6: Envelope `ρ_env` from `exists_env_thickening_for_whitney_move`!
  have hrtop2_lt_ρ : r_top2 < ρ_c / 4 := (hrtop2_le1.trans hrt1_le0).trans_lt hrtop0_lt
  obtain ⟨ρ_base, hρbase_pos, hρbase_le, hρbase_disjK, hρbase_F, hρbase_ext, hρbase_dp⟩ :=
    exists_env_thickening_for_whitney_move hρc0 hρc1 hrW2_pos hrtop2_pos hrtop2_leW hrtop2_lt_ρ
      hΦ_inj hΨW_sm hΨW_bij hΨW_eq_top hKdisj_cl
      (fun p hpL => by change wCore p ∉ K_disj; rw [hwCore_eq p]; exact S1.disj_K _ ((hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpL)))
      (fun p hpInt q hq0 hq1 => by
        change wCore p ≠ Φ_col (parabSheetF q)
        rw [hwCore_eq p]
        exact S1.F_disj_int _ ((hΦsh2_int _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpInt)) q
          (by linarith [hrtop2_le1]) (by linarith [hrtop2_le1]))
      hext_sm hext_cpt hδse_pos hrye_pos
      (fun j p hpL y hyDom hEq => by
        have hp1L : Φ_sh2.symm p ∈ parabLens2D := (hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpL)
        have hmem : (j, Φ_sh2.symm p, y) ∈ E_all := ⟨hp1L, hyDom, by rwa [← hwCore_eq p]⟩
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hEall_fin.mem_toFinset.mpr hmem))
        refine ⟨k, congrArg Prod.fst hk, ?_, (congrArg (fun x => x.2.2) hk).symm⟩
        change p = Φ_sh2 ((L_ext.get k).2.1); rw [hk]; exact (Φ_sh2.apply_symm_apply p).symm)
      (fun r => half_pos (hray_pos r)) (fun r => half_pos (hδsb_pos r))
      (fun p hpL q hqL hne hEq => by
        have hp1 : Φ_sh2.symm p ∈ parabLens2D := (hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpL)
        have hq1 : Φ_sh2.symm q ∈ parabLens2D := (hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hqL)
        have hne1 : Φ_sh2.symm p ≠ Φ_sh2.symm q := fun h => hne (Φ_sh2.symm.injective h)
        have hEq1 : wCore1 (Φ_sh2.symm p) = wCore1 (Φ_sh2.symm q) := by rwa [← hwCore_eq p, ← hwCore_eq q]
        by_cases hlt : (Φ_sh2.symm p) 0 < (Φ_sh2.symm q) 0 ∨ ((Φ_sh2.symm p) 0 = (Φ_sh2.symm q) 0 ∧ (Φ_sh2.symm p) 1 < (Φ_sh2.symm q) 1)
        · have hmemD : (Φ_sh2.symm p, Φ_sh2.symm q) ∈ D_ord := ⟨hp1, hq1, hlt, hEq1⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hDord_fin.mem_toFinset.mpr hmemD))
          refine ⟨r, Or.inl ⟨by change p = Φ_sh2 ((L_dp.get r).1); rw [hr, Φ_sh2.apply_symm_apply],
            by change q = Φ_sh2 ((L_dp.get r).2); rw [hr, Φ_sh2.apply_symm_apply]⟩⟩
        · have hgt : (Φ_sh2.symm q) 0 < (Φ_sh2.symm p) 0 ∨ ((Φ_sh2.symm q) 0 = (Φ_sh2.symm p) 0 ∧ (Φ_sh2.symm q) 1 < (Φ_sh2.symm p) 1) := by
            rcases lt_trichotomy ((Φ_sh2.symm p) 0) ((Φ_sh2.symm q) 0) with h1 | h1 | h1
            · exact absurd (Or.inl h1) hlt
            · right; refine ⟨h1.symm, ?_⟩
              rcases lt_trichotomy ((Φ_sh2.symm p) 1) ((Φ_sh2.symm q) 1) with h2 | h2 | h2
              · exact absurd (Or.inr ⟨h1, h2⟩) hlt
              · exfalso; exact hne1 (by ext i; fin_cases i; exact h1; exact h2)
              · exact h2
            · exact Or.inl h1
          have hmemD : (Φ_sh2.symm q, Φ_sh2.symm p) ∈ D_ord := ⟨hq1, hp1, hgt, hEq1.symm⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hDord_fin.mem_toFinset.mpr hmemD))
          refine ⟨r, Or.inr ⟨by change p = Φ_sh2 ((L_dp.get r).2); rw [hr, Φ_sh2.apply_symm_apply],
            by change q = Φ_sh2 ((L_dp.get r).1); rw [hr, Φ_sh2.apply_symm_apply]⟩⟩)
  -- Full-guide capture is independent of the final collar's width.
  have hFwide : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_F, wCore p ≠ Φ_col (parabSheetF q) := by
    intro p hp q hq he
    rw [hwCore_eq] at he
    have hp1 : Φ_sh2.symm p ∈ parabLensInt2D :=
      (hΦsh2_int _).mp (by simpa [Φ_sh2.apply_symm_apply] using hp)
    have hmem : wCore1 (Φ_sh2.symm p) ∈ L := Or.inl ⟨q,hq,he.symm⟩
    exact hAFclear _ hp1 q hq
      ((hpres _ (parabLensInt2D_subset_parabLens2D hp1) hmem).symm.trans he)
  have hGwide : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_G, wCore p ≠ Φ_col (parabSheetG q) := by
    intro p hp q hq he
    rw [hwCore_eq] at he
    have hp1 : Φ_sh2.symm p ∈ parabLensInt2D :=
      (hΦsh2_int _).mp (by simpa [Φ_sh2.apply_symm_apply] using hp)
    have hmem : wCore1 (Φ_sh2.symm p) ∈ L := Or.inr ⟨q,hq,he.symm⟩
    exact hAGclear _ hp1 q hq
      ((hpres _ (parabLensInt2D_subset_parabLens2D hp1) hmem).symm.trans he)
  have hfixF : ∀ q ∈ A_F, topTwistDiffeo (-m) (parabSheetF q) = parabSheetF q := by
    intro q _
    have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    rw [← hq,topTwistDiffeo_fixes_parabSheetF]
  have hfixG : ∀ q ∈ A_G, topTwistDiffeo (-m) (parabSheetG q) = parabSheetG q := by
    intro q _
    have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    rw [← hq,topTwistDiffeo_fixes_parabSheetG]
  obtain ⟨ρ_F,hρF,_,hcapF⟩ := stage3_exists_full_guide_envelope hρc0 hρc1 hrW2_pos hrtop2_pos
    hΦ_sm hΦ_inj hΨW_sm hΨW_eq_top hAF parabSheetF_contDiff.continuous hAFdom hfixF hFwide
  obtain ⟨ρ_G,hρG,_,hcapG⟩ := stage3_exists_full_guide_envelope hρc0 hρc1 hrW2_pos hrtop2_pos
    hΦ_sm hΦ_inj hΨW_sm hΨW_eq_top hAG parabSheetG_contDiff.continuous hAGdom hfixG hGwide
  let ρ_env := min ρ_base (min ρ_F ρ_G)
  have hρenv_pos : 0 < ρ_env := lt_min hρbase_pos (lt_min hρF hρG)
  have henv_base : Metric.thickening ρ_env parabLens4D ⊆ Metric.thickening ρ_base parabLens4D :=
    Metric.thickening_mono (min_le_left _ _) _
  have henv_F : Metric.thickening ρ_env parabLens4D ⊆ Metric.thickening ρ_F parabLens4D :=
    Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _
  have henv_G : Metric.thickening ρ_env parabLens4D ⊆ Metric.thickening ρ_G parabLens4D :=
    Metric.thickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _
  have hρenv_le : ρ_env ≤ r_W2/2 := (min_le_left _ _).trans hρbase_le
  have hρenv_disjK := hρbase_disjK.mono_left (Set.image_mono henv_base)
  have hρenv_F := fun z hz q hq0 hq1 hEq => hρbase_F z (henv_base hz) q hq0 hq1 hEq
  have hρenv_ext := fun j z hz y hy hEq => hρbase_ext j z (henv_base hz) y hy hEq
  have hρenv_dp := fun z hz w hw hne he => hρbase_dp z (henv_base hz) w (henv_base hw) hne he
  -- Step 7: Fix `t_0, s_0, δ_mv` so ALL of `whitneyMovedCoreVar δ_mv ε_fun '' P_G ⊆ Metric.thickening ρ_env parabLens4D`!
  let bud : ℝ := min (r_top2 / 4) (min (r_W2 / 2) ρ_env)
  have hbud_pos : 0 < bud := lt_min (by positivity) (lt_min (by positivity) hρenv_pos)
  let t_0 : ℝ := min t_00 (bud / 16)
  have ht0_pos : 0 < t_0 := lt_min ht00 (by positivity)
  have ht0_le00 : t_0 ≤ t_00 := min_le_left _ _
  let ds0 : ℝ := min (s_00 - 1) (min (bud / 32) (1 / 4))
  have hds0_pos : 0 < ds0 := lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  let s_0 : ℝ := 1 + ds0
  have hs0_gt1 : 1 < s_0 := by dsimp [s_0]; linarith
  have hs0_le00 : s_0 ≤ s_00 := by dsimp [s_0, ds0]; linarith [min_le_left (s_00 - 1) (min (bud / 32) (1 / 4))]
  let δ_mv : ℝ := min ((s_0 ^ 2 - 1) / 2) (bud / 32)
  have hδmv_pos : 0 < δ_mv := lt_min (by nlinarith [hs0_gt1]) (by positivity)
  have hδmv_lt : 1 + δ_mv < s_0 ^ 2 := by have : δ_mv ≤ (s_0 ^ 2 - 1) / 2 := min_le_left _ _; nlinarith [hs0_gt1]
  have hs0_sq_diff : s_0 ^ 2 - 1 ≤ 3 * ds0 := by
    have hds_le : ds0 ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [s_0]; nlinarith [hds0_pos]
  have hsize_bud : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < bud / 2 := by
    have h1 : t_0 ≤ bud / 16 := min_le_right _ _
    have h2 : δ_mv ≤ bud / 32 := min_le_right _ _
    have h3 : ds0 ≤ bud / 32 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : s_0 - 1 = ds0 := by dsimp [s_0]; ring
    linarith [hs0_sq_diff, hbud_pos]
  have hsize_rtop2 : t_0 + (s_0 - 1) + (s_0 ^ 2 - 1) < r_top2 / 4 := by
    have : bud ≤ r_top2 / 4 := min_le_left _ _; linarith [hδmv_pos]
  have hsize_rW2 : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < r_W2 / 2 := by
    have : bud ≤ r_W2 / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hrW2_pos]
  have hsize_env : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < ρ_env / 2 := by
    have : bud ≤ ρ_env := (min_le_right _ _).trans (min_le_right _ _); linarith
  -- Step 8: Choose `δ_s_step := d_s_min / 4` and `ε_outer` (freezing all `b_dp r` branches and external pairs)!
  let δ_s_step : ℝ := d_s_min / 4
  have hδstep_pos : 0 < δ_s_step := by positivity
  let A_s : Finset ℝ := Finset.univ.image fun r : Fin m_dp => (a_dp r) 0
  have hA_sep : ∀ a₁ ∈ A_s, ∀ a₂ ∈ A_s, a₁ ≠ a₂ → 2 * δ_s_step ≤ |a₁ - a₂| := by
    intro a₁ ha₁ a₂ ha₂ hne
    rcases Finset.mem_image.mp ha₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨r₂, _, rfl⟩
    have hrne : a_dp r₁ ≠ a_dp r₂ := fun h => hne (congrArg (fun p : Euc 2 => p 0) h)
    have hmem_pr : (a_dp r₁, a_dp r₂) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩)),
       Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, rfl⟩))⟩, hrne⟩
    have h1 : d_s_min ≤ |(a_dp r₁) 0 - (a_dp r₂) 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem_pr⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem_pr, rfl⟩)
    dsimp [δ_s_step]; linarith
  have hB_sep_ext : ∀ k : Fin m_ext, ∀ a ∈ A_s, 2 * δ_s_step ≤ |a - (p_ext k) 0| := by
    intro k a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    have hne : a_dp r ≠ p_ext k := fun h => (hext_disj_dp k r).1 (Φ_sh2.injective h).symm
    have hmem_pr : (a_dp r, p_ext k) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)),
       Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩, hne⟩
    have h1 : d_s_min ≤ |(a_dp r) 0 - (p_ext k) 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem_pr⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem_pr, rfl⟩)
    dsimp [δ_s_step]; linarith
  have hB_sep_b : ∀ r : Fin m_dp, ∀ a ∈ A_s, 2 * δ_s_step ≤ |a - (b_dp r) 0| := by
    intro r a ha
    rcases Finset.mem_image.mp ha with ⟨r₁, _, rfl⟩
    have hne : a_dp r₁ ≠ b_dp r := by
      by_cases hrr : r₁ = r
      · subst hrr; exact fun h => hdp_ne r₁ (Φ_sh2.injective h)
      · exact fun h => (hdp_all_disj r₁ r hrr).2.1 (Φ_sh2.injective h)
    have hmem_pr : (a_dp r₁, b_dp r) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩)),
       Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))⟩, hne⟩
    have h1 : d_s_min ≤ |(a_dp r₁) 0 - (b_dp r) 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem_pr⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem_pr, rfl⟩)
    dsimp [δ_s_step]; linarith
  -- Instantiate `ε_max` at `δ_mv` for every `k : Fin m_ext` and every `r : Fin m_dp`!
  have hext_eps : ∀ k : Fin m_ext, ∃ ε_k > 0,
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_k →
        (∀ s, |s - (p_ext k) 0| ≤ δ_s_ext k → ε_fun s = ε) → _ := fun k => hext_pair k δ_mv hδmv_pos
  choose ε_ext_max hεext_pos hext_exec using hext_eps
  have hb_eps : ∀ r : Fin m_dp, ∃ ε_r > 0,
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_r →
        (∀ s, |s - (b_dp r) 0| ≤ δ_s_b r → ε_fun s = ε) → _ := fun r => hdp_b_pair r δ_mv hδmv_pos
  choose ε_b_max hεb_pos hb_exec using hb_eps
  let ε_ext_min : ℝ := if hne : (Finset.univ : Finset (Fin m_ext)).Nonempty then
    (Finset.univ.image ε_ext_max).min' (hne.image _) else 1
  have hεext_min_pos : 0 < ε_ext_min := by
    dsimp [ε_ext_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hεext_pos k
    · exact zero_lt_one
  let ε_b_min : ℝ := if hne : (Finset.univ : Finset (Fin m_dp)).Nonempty then
    (Finset.univ.image ε_b_max).min' (hne.image _) else 1
  have hεb_min_pos : 0 < ε_b_min := by
    dsimp [ε_b_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hεb_pos r
    · exact zero_lt_one
  let ε_outer : ℝ := min (t_0 / 4) (min ε_ext_min ε_b_min)
  have hεout_pos : 0 < ε_outer := lt_min (by positivity) (lt_min hεext_min_pos hεb_min_pos)
  have hεout_lt_t0 : ε_outer < t_0 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεout_le_ext : ∀ k : Fin m_ext, ε_outer ≤ ε_ext_max k := fun k => by
    have h1 : ε_outer ≤ ε_ext_min := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε_ext_min ≤ ε_ext_max k := by
      dsimp only [ε_ext_min]; rw [dif_pos ⟨k, Finset.mem_univ k⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    exact h1.trans h2
  have hεout_le_b : ∀ r : Fin m_dp, ε_outer ≤ ε_b_max r := fun r => by
    have h1 : ε_outer ≤ ε_b_min := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε_b_min ≤ ε_b_max r := by
      dsimp only [ε_b_min]; rw [dif_pos ⟨r, Finset.mem_univ r⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    exact h1.trans h2
  -- Freeze the `b_dp r` branches at constant width `ε_outer` and extract the TWO frozen transverse
  -- intersection points `(p_b_pos r, q_a_pos r)` and `(p_b_neg r, q_a_neg r)` near `a_dp r`!
  let S_outer : Euc 2 → M := fun p => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer)
    (WithLp.toLp 2 ![max (-t_0) (min t_0 (p 0)), max (-s_0) (min s_0 (p 1))]))
  -- Use `smoothClamp2DR` around `0` to get a globally `C^∞` map `Σ_out_glob` agreeing with `Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)` on `P_G`!
  let R_pg : ℝ := Real.sqrt (t_0 ^ 2 + s_0 ^ 2) + 1
  have hRpg_pos : 0 < R_pg := by positivity
  -- Better: clamp each coordinate smoothly into `(-t_0 - bud/64, t_0 + bud/64)` and `(-s_0 - bud/64, s_0 + bud/64)`!
  -- Actually `whitneyMovedCoreVar_mem_thickening` works on `[-t_0, t_0] × [-s_0, s_0]`, so use `fig15_9Stretch` or simply
  -- note `t_0` and `s_0` have `t_0 + 4*δ_mv + (s_0 - 1) + (s_0^2 - 1) < r_W2 / 2` — even simpler:
  -- on `ball p_b r_loc`, clamp `p - p_b` via `smoothClamp2DR r_c` for small `r_c > 0`!
  have hb_frozen : ∀ r : Fin m_dp,
      ∃ (p_b_pos p_b_neg q_a_pos q_a_neg : Euc 2),
        0 < p_b_pos 0 ∧ p_b_pos 0 < ε_outer ∧ -ε_outer < p_b_neg 0 ∧ p_b_neg 0 < 0 ∧
        |p_b_pos 1 - (b_dp r) 0| < δ_s_b r ∧ |p_b_neg 1 - (b_dp r) 0| < δ_s_b r ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) ∧
        q_a_pos ∈ Metric.ball (a_dp r) (r_a_y r) ∧ q_a_neg ∈ Metric.ball (a_dp r) (r_a_y r) ∧
        p_b_pos ≠ p_b_neg ∧ q_a_pos ≠ q_a_neg ∧
        Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_pos) = wCore_at_a r q_a_pos ∧
        Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_neg) = wCore_at_a r q_a_neg ∧
        manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) (wCore_at_a r) p_b_pos q_a_pos ≠ 0 ∧
        manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) (wCore_at_a r) p_b_neg q_a_neg ≠ 0 ∧
        (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (a_dp r) (r_a_y r),
          |p 0| ≤ ε_outer → |p 1 - (b_dp r) 0| ≤ δ_s_b r →
          whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) →
          Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p) = wCore_at_a r y →
          (p = p_b_pos ∧ y = q_a_pos) ∨ (p = p_b_neg ∧ y = q_a_neg)) := fun r => by
    obtain ⟨pp, pn, qp, qn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      hb_exec r (fun _ => ε_outer) ε_outer contDiff_const (fun _ => hεout_pos) hεout_pos (hεout_le_b r) (fun _ _ => rfl)
    exact ⟨pp, pn, qp, qn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      fun h0 => h15 (by rw [h16, h0, neg_zero]), h17⟩
  choose p_b_pos p_b_neg q_a_pos q_a_neg hp_bp0 hp_bplt hp_bngt hp_bn0 hp_bps hp_bns
    hp_bp_ball hp_bn_ball hq_ap_ball hq_an_ball hpb_ne hqa_ne hEq_bp hEq_bn hsgn_bp hsgn_bn hb_uniq using hb_frozen
  -- Step 9: For each `r : Fin m_dp` and BOTH `q_a_pos r, q_a_neg r`, run `whitneyMove_local_pair_of_transverse_graph`
  -- against the frozen `b_dp r` sheet, AND pick `ε_inner ∈ (0, ε_outer]` so ONLY those 4 points occur!
  have hqa_int : ∀ (r : Fin m_dp) (q : Euc 2), q ∈ Metric.ball (a_dp r) (r_a_y r) → q ∈ parabLensInt2D := fun r q hq => by
    have hq_norm : ‖q - a_dp r‖ < r_a_y r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hq_le : ‖q - a_dp r‖ ≤ d_y_min / 4 := hq_norm.le.trans ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
    have hEq_cl : a_dp r + smoothClamp2DR (d_y_min / 4) (q - a_dp r) = q := by
      rw [smoothClamp2DR_eq_self (by positivity) hq_le, add_sub_cancel]
    exact hEq_cl ▸ hwa_in_int r q
  -- Localized globally smooth version of `Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)` around `p_b_pos r` and `p_b_neg r`!
  have hdy_a : ∀ r : Fin m_dp, d_y_min ≤ min ((1 - |(a_dp r) 0|) / 4) (min ((1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4) (((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4)) := fun r => by
    have hm : a_dp r ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    dsimp only [d_y_min]; rw [dif_pos ⟨a_dp r, hm⟩]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a_dp r, hm, rfl⟩)
  have hdy_b : ∀ r : Fin m_dp, d_y_min ≤ min ((1 - |(b_dp r) 0|) / 4) (min ((1 - (b_dp r) 0 ^ 2 - (b_dp r) 1) / 4) (((b_dp r) 1 - ((b_dp r) 0 ^ 2 - 1)) / 4)) := fun r => by
    have hm : b_dp r ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    dsimp only [d_y_min]; rw [dif_pos ⟨b_dp r, hm⟩]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b_dp r, hm, rfl⟩)
  have hba_step2 := stage3_second_width_pairs orient Ψ_W
    a_dp b_dp p_b_pos p_b_neg q_a_pos q_a_neg wCore_at_a r_a r_a_y r_loc_b δ_s_b
    r_W2 δ_mv ε_outer δ_s_step d_y_min r_loc0 t_0 s_0
    hrW2_pos hδmv_pos hεout_pos hδstep_pos hdy_min_pos
    (by exact (min_le_left _ _).trans (by dsimp [δ_s_step]; linarith))
    ((min_le_right _ _).trans (min_le_left _ _))
    hΨW_sm hΨW_bij ha_int hb_int hdy_a hdy_b
    hwa_eq_near hra_pos hra_le hba_th hray_pos hray_le hrlb_le hδsb_pos hδsb_le hbb_th
    hp_bp0 hp_bplt hp_bngt hp_bn0 hp_bps hp_bns hp_bp_ball hp_bn_ball
    hq_ap_ball hq_an_ball hpb_ne hqa_ne hEq_bp hEq_bn hsgn_bp hsgn_bn hb_uniq hqa_int
  choose ε_in_r r_yb_p r_yb_n hεinr_pos hεinr_le hrybp_pos hrybn_pos hdisj_b hbp_prop hbn_prop hba_exec using hba_step2
  -- Step 10: Pick global `ε_inner`, define `ε_fun := varWidthStepFun A_s δ_s_step ε_inner ε_outer`, run
  -- `whitneyMove_framed_sheared_patch`, and assemble ALL conclusions!
  let ε_inner : ℝ := if hne : (Finset.univ : Finset (Fin m_dp)).Nonempty then
    (Finset.univ.image ε_in_r).min' (hne.image _) else ε_outer
  have hεin_pos : 0 < ε_inner := by
    dsimp [ε_inner]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hεinr_pos r
    · exact hεout_pos
  have hεin_le_out : ε_inner ≤ ε_outer := by
    dsimp [ε_inner]; split_ifs with hne
    · obtain ⟨r, _⟩ := hne
      exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).trans (hεinr_le r)
    · exact le_rfl
  have hεin_le_r : ∀ r : Fin m_dp, ε_inner ≤ ε_in_r r := fun r => by
    dsimp only [ε_inner]; rw [dif_pos ⟨r, Finset.mem_univ r⟩]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  let ε_fun : ℝ → ℝ := varWidthStepFun A_s δ_s_step ε_inner ε_outer
  have hεfun_cd : ContDiff ℝ ∞ ε_fun := varWidthStepFun_contDiff A_s δ_s_step ε_inner ε_outer
  have hεfun_bds : ∀ s, ε_inner ≤ ε_fun s ∧ ε_fun s ≤ ε_outer := fun s =>
    varWidthStepFun_bounds hδstep_pos hεin_le_out hA_sep s
  have hεfun_pos : ∀ s, 0 < ε_fun s := fun s => lt_of_lt_of_le hεin_pos (hεfun_bds s).1
  have hεfun_le : ∀ s, ε_fun s ≤ ε_outer := fun s => (hεfun_bds s).2
  have hεfun_a : ∀ r : Fin m_dp, ∀ s, |s - (a_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_inner := fun r s hs =>
    varWidthStepFun_eq_inner hδstep_pos hA_sep (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩) hs
  have hεfun_b : ∀ r : Fin m_dp, ∀ s, |s - (b_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_outer := fun r s hs =>
    varWidthStepFun_eq_outer hδstep_pos (hB_sep_b r) hs
  have hεfun_ext : ∀ k : Fin m_ext, ∀ s, |s - (p_ext k) 0| ≤ δ_s_step / 2 → ε_fun s = ε_outer := fun k s hs =>
    varWidthStepFun_eq_outer hδstep_pos (hB_sep_ext k) hs
  -- Run the zero-blending framed patch move `whitneyMove_framed_sheared_patch`!
  obtain ⟨η, U_P, U_col, f_moved, hη0, hη1, hUP_open, hPG_sub_UP, hUcol_open, hbdy_sub_Ucol,
    hfmv_sm, hfmv_bij, hfmv_core, hfmv_col, hfmv_img, hHmv_ex⟩ :=
    whitneyMove_framed_sheared_patch hρc0 hρc1 hrW2_pos hrtop2_pos hrtop2_leW hrtop2_lt_ρ
      hΦ_sm hΦ_inj hΦ_bij hΨW_sm hΨW_bij hΨW_eq_top
      ht0_pos hs0_gt1 hδmv_pos hεout_pos hεout_lt_t0 hδmv_lt hsize_rtop2 hsize_rW2
      hεfun_cd hεfun_pos hεfun_le hUB_open hfB_sm hfB_bij
      (fun z hz => hPG0_sub_UB ⟨hz.1.trans ht0_le00, hz.2.1.trans hs0_le00, hz.2.2⟩)
      (fun t s ht hs => hfB_core t s (ht.trans ht0_le00) (hs.trans hs0_le00))
  let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  have hfcore_eq : ∀ p ∈ P_G, f_core p = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) := fun p hp => by
    have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    change f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]) = _
    rw [hfmv_core (p 0) (p 1) hp.1 hp.2, ← hp_eq]
  have hfcore_ev : ∀ p : Euc 2, |p 0| < t_0 → |p 1| < s_0 →
      f_core =ᶠ[𝓝 p] (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) := fun p hp0 hp1 => by
    have hopen : IsOpen {q : Euc 2 | |q 0| < t_0 ∧ |q 1| < s_0} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hp0, hp1⟩] with q hq
    exact hfcore_eq q ⟨hq.1.le, hq.2.le⟩
  have hPG_in_env : ∀ p ∈ P_G, whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.thickening ρ_env parabLens4D := fun p hp =>
    Metric.thickening_mono (by linarith [hρenv_pos]) _
      (whitneyMovedCoreVar_mem_thickening hδmv_pos ht0_pos hs0_gt1 hεfun_pos hsize_env hp.1 hp.2)
  -- Helper: any point `p` with `|p 0| ≤ ε_outer` and `|p 1 - x 0| ≤ d_y_min / 2` (for `x ∈ S_all`) lies strictly inside `P_G`!
  have h_in_PG_strict : ∀ (x p : Euc 2), x ∈ S_all → |p 0| ≤ ε_outer → |p 1 - x 0| ≤ d_y_min / 2 →
      |p 0| < t_0 ∧ |p 1| < s_0 := fun x p hx hp0 hps => by
    have hdy_x : d_y_min ≤ (1 - |x 0|) / 4 := by
      dsimp only [d_y_min]; rw [dif_pos ⟨x, hx⟩]
      exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)).trans (min_le_left _ _)
    have htri : |p 1| ≤ |x 0| + |p 1 - x 0| := by
      simpa only [add_sub_cancel] using abs_add_le (x 0) (p 1 - x 0)
    exact ⟨lt_of_le_of_lt hp0 (by linarith [hεout_lt_t0, ht0_pos]), by linarith [(hSall_int x hx).1, hs0_gt1]⟩
  -- Helper: pairwise disjointness of `s`-intervals `|s - x 0| < d_s_min / 4` across distinct `x ∈ S_all`!
  have hs_disj_Sall : ∀ (x₁ x₂ : Euc 2) (s : ℝ), x₁ ∈ S_all → x₂ ∈ S_all →
      |s - x₁ 0| < d_s_min / 4 → |s - x₂ 0| < d_s_min / 4 → x₁ = x₂ := fun x₁ x₂ s hx₁ hx₂ h1 h2 => by
    by_contra hne
    have hmem : (x₁, x₂) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, hne⟩
    have hge : d_s_min ≤ |x₁ 0 - x₂ 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
    have htri : |x₁ 0 - x₂ 0| ≤ |s - x₁ 0| + |s - x₂ 0| := by
      have : x₁ 0 - x₂ 0 = (s - x₂ 0) - (s - x₁ 0) := by ring
      rw [this]; exact (abs_sub (s - x₂ 0) (s - x₁ 0)).trans (by linarith)
    linarith [hds_min_pos]
  -- Extract the concrete external pairs `(p_ext_pos k, p_ext_neg k, y_ext_pos k, y_ext_neg k)`!
  have hext_inst : ∀ k : Fin m_ext, ∃ (pp pn yp yn : Euc 2),
      0 < pp 0 ∧ pp 0 < ε_outer ∧ -ε_outer < pn 0 ∧ pn 0 < 0 ∧
      |pp 1 - (p_ext k) 0| < δ_s_ext k ∧ |pn 1 - (p_ext k) 0| < δ_s_ext k ∧
      whitneyMovedCoreVar δ_mv ε_fun pp ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) ∧
      whitneyMovedCoreVar δ_mv ε_fun pn ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) ∧
      yp ∈ Metric.ball (y_ext k) (r_y_ext k) ∧ yn ∈ Metric.ball (y_ext k) (r_y_ext k) ∧
      pp ≠ pn ∧ yp ≠ yn ∧
      Ψ_W (whitneyMovedCoreVar δ_mv ε_fun pp) = extSurf (j_ext k) yp ∧
      Ψ_W (whitneyMovedCoreVar δ_mv ε_fun pn) = extSurf (j_ext k) yn ∧
      manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) pp yp ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) pp yp =
        -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) pn yn ∧
      (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (y_ext k) (r_y_ext k),
        |p 0| ≤ ε_outer → |p 1 - (p_ext k) 0| ≤ δ_s_ext k →
        whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) →
        Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = extSurf (j_ext k) y →
        (p = pp ∧ y = yp) ∨ (p = pn ∧ y = yn)) := fun k =>
    hext_exec k ε_fun ε_outer hεfun_cd hεfun_pos hεout_pos (hεout_le_ext k)
      (fun s hs => hεfun_ext k s (hs.trans ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by dsimp [δ_s_step]; linarith))))))
  choose p_ep p_en y_ep y_en hpep0 hpep_lt hpen_gt hpen0 hpep_s hpen_s hpep_b hpen_b hyep_b hyen_b
    hpe_ne hye_ne hEq_ep hEq_en hsgn_ep hsgn_eopp hext_uniq using hext_inst
  -- Extract the concrete 4 self-double points per `r : Fin m_dp`!
  have hself_inst : ∀ r : Fin m_dp, _ := fun r =>
    hba_exec r ε_fun ε_inner hεfun_cd hεfun_pos hεin_pos (hεin_le_r r) (hεfun_a r) (hεfun_b r)
  choose p_pp p_pm q_pp q_pm p_mp p_mm q_mp q_mm
    hppp0 hppp_s hppm0 hppm_s hpmp0 hpmp_s hpmm0 hpmm_s
    hqpp_b hqpm_b hqmp_b hqmm_b hpp_ne hqp_ne hpm_ne hqm_ne
    hcr1 hcr2 hcr3 hcr4 hEq_pp hEq_pm hEq_mp hEq_mm
    hsgn_pp hsgn_popp hsgn_mp hsgn_mopp hself_uniq using hself_inst
  -- Membership helpers in `S_all`!
  have hma_mem : ∀ r : Fin m_dp, a_dp r ∈ S_all := fun r =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
  have hmb_mem : ∀ r : Fin m_dp, b_dp r ∈ S_all := fun r =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
  have hmp_mem : ∀ k : Fin m_ext, p_ext k ∈ S_all := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  -- All external hits `p_ep k, p_en k` and self hits `p_**, q_**` lie strictly inside `P_G`!
  have hpe_PG : ∀ k : Fin m_ext, (|p_ep k 0| < t_0 ∧ |p_ep k 1| < s_0) ∧ (|p_en k 0| < t_0 ∧ |p_en k 1| < s_0) := fun k => by
    have hδ_le : δ_s_ext k ≤ d_y_min / 2 := (hδse_le k).trans ((hrle_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨h_in_PG_strict (p_ext k) (p_ep k) (hmp_mem k) (by rw [abs_of_pos (hpep0 k)]; exact (hpep_lt k).le) ((hpep_s k).le.trans hδ_le),
           h_in_PG_strict (p_ext k) (p_en k) (hmp_mem k) (by rw [abs_of_neg (hpen0 k)]; linarith [hpen_gt k]) ((hpen_s k).le.trans hδ_le)⟩
  have hpself_PG : ∀ r : Fin m_dp,
      (|p_pp r 0| < t_0 ∧ |p_pp r 1| < s_0) ∧ (|p_pm r 0| < t_0 ∧ |p_pm r 1| < s_0) ∧
      (|p_mp r 0| < t_0 ∧ |p_mp r 1| < s_0) ∧ (|p_mm r 0| < t_0 ∧ |p_mm r 1| < s_0) ∧
      (|q_pp r 0| < t_0 ∧ |q_pp r 1| < s_0) ∧ (|q_pm r 0| < t_0 ∧ |q_pm r 1| < s_0) ∧
      (|q_mp r 0| < t_0 ∧ |q_mp r 1| < s_0) ∧ (|q_mm r 0| < t_0 ∧ |q_mm r 1| < s_0) := fun r => by
    have hra_le_dy : r_a r ≤ d_y_min / 2 := (hra_le r).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hδb_le_dy : δ_s_b r ≤ d_y_min / 2 := (hδsb_le r).trans ((hrlb_le r).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hqpp_p := hbp_prop r (q_pp r) (Metric.ball_subset_closedBall (hqpp_b r))
    have hqpm_p := hbp_prop r (q_pm r) (Metric.ball_subset_closedBall (hqpm_b r))
    have hqmp_p := hbn_prop r (q_mp r) (Metric.ball_subset_closedBall (hqmp_b r))
    have hqmm_p := hbn_prop r (q_mm r) (Metric.ball_subset_closedBall (hqmm_b r))
    exact ⟨h_in_PG_strict (a_dp r) (p_pp r) (hma_mem r) ((hppp0 r).le.trans hεin_le_out) ((hppp_s r).le.trans hra_le_dy),
           h_in_PG_strict (a_dp r) (p_pm r) (hma_mem r) ((hppm0 r).le.trans hεin_le_out) ((hppm_s r).le.trans hra_le_dy),
           h_in_PG_strict (a_dp r) (p_mp r) (hma_mem r) ((hpmp0 r).le.trans hεin_le_out) ((hpmp_s r).le.trans hra_le_dy),
           h_in_PG_strict (a_dp r) (p_mm r) (hma_mem r) ((hpmm0 r).le.trans hεin_le_out) ((hpmm_s r).le.trans hra_le_dy),
           h_in_PG_strict (b_dp r) (q_pp r) (hmb_mem r) hqpp_p.1 (hqpp_p.2.1.trans hδb_le_dy),
           h_in_PG_strict (b_dp r) (q_pm r) (hmb_mem r) hqpm_p.1 (hqpm_p.2.1.trans hδb_le_dy),
           h_in_PG_strict (b_dp r) (q_mp r) (hmb_mem r) hqmp_p.1 (hqmp_p.2.1.trans hδb_le_dy),
           h_in_PG_strict (b_dp r) (q_mm r) (hmb_mem r) hqmm_p.1 (hqmm_p.2.1.trans hδb_le_dy)⟩
  -- Short `s`-proximity bounds (`< d_s_min / 4`) for EVERY hit point!
  have hs_ep : ∀ k : Fin m_ext, |p_ep k 1 - (p_ext k) 0| < d_s_min / 4 := fun k =>
    lt_of_lt_of_le (hpep_s k) ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by linarith [hds_min_pos]))))
  have hs_en : ∀ k : Fin m_ext, |p_en k 1 - (p_ext k) 0| < d_s_min / 4 := fun k =>
    lt_of_lt_of_le (hpen_s k) ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by linarith [hds_min_pos]))))
  have hra_lt_ds : ∀ r : Fin m_dp, r_a r < d_s_min / 4 := fun r =>
    lt_of_le_of_lt ((hra_le r).trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith [hds_min_pos])
  have hδb_lt_ds : ∀ r : Fin m_dp, δ_s_b r < d_s_min / 4 := fun r =>
    lt_of_le_of_lt ((hδsb_le r).trans ((hrlb_le r).trans (min_le_left _ _))) (by linarith [hds_min_pos])
  have hs_qpp : ∀ r : Fin m_dp, |q_pp r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbp_prop r (q_pp r) (Metric.ball_subset_closedBall (hqpp_b r))).2.1 (hδb_lt_ds r)
  have hs_qpm : ∀ r : Fin m_dp, |q_pm r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbp_prop r (q_pm r) (Metric.ball_subset_closedBall (hqpm_b r))).2.1 (hδb_lt_ds r)
  have hs_qmp : ∀ r : Fin m_dp, |q_mp r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbn_prop r (q_mp r) (Metric.ball_subset_closedBall (hqmp_b r))).2.1 (hδb_lt_ds r)
  have hs_qmm : ∀ r : Fin m_dp, |q_mm r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbn_prop r (q_mm r) (Metric.ball_subset_closedBall (hqmm_b r))).2.1 (hδb_lt_ds r)
  -- Injectivity / disjointness across `a_dp, b_dp, p_ext`!
  have hab_ne : ∀ r₁ r₂ : Fin m_dp, a_dp r₁ ≠ b_dp r₂ := fun r₁ r₂ hEq => by
    have h0 := Φ_sh2.injective hEq
    by_cases hrr : r₁ = r₂
    · subst hrr; exact hdp_ne r₁ h0
    · exact (hdp_all_disj r₁ r₂ hrr).2.1 h0
  have haa_inj : Function.Injective a_dp := fun r₁ r₂ hEq => by
    by_contra hne; exact (hdp_all_disj r₁ r₂ hne).1 (Φ_sh2.injective hEq)
  have hbb_inj_idx : Function.Injective b_dp := fun r₁ r₂ hEq => by
    by_contra hne; exact (hdp_all_disj r₁ r₂ hne).2.2.2 (Φ_sh2.injective hEq)
  have hpp_inj_idx : Function.Injective p_ext := fun k₁ k₂ hEq => hext_p_inj (Φ_sh2.injective hEq)
  have hpa_ne : ∀ (k : Fin m_ext) (r : Fin m_dp), p_ext k ≠ a_dp r := fun k r hEq =>
    (hext_disj_dp k r).1 (Φ_sh2.injective hEq)
  have hpb_ne_ext : ∀ (k : Fin m_ext) (r : Fin m_dp), p_ext k ≠ b_dp r := fun k r hEq =>
    (hext_disj_dp k r).2 (Φ_sh2.injective hEq)
  -- Exact characterization of ALL external intersections!
  have hext_char : ∀ (j : Fin N_ext) (p y : Euc 2), p ∈ P_G → y ∈ extDom j →
      (f_core p = extSurf j y ↔
        ∃ k : Fin m_ext, j_ext k = j ∧ ((p = p_ep k ∧ y = y_ep k) ∨ (p = p_en k ∧ y = y_en k))) := by
    intro j p y hp hy
    constructor
    · intro hEq
      rw [hfcore_eq p hp] at hEq
      obtain ⟨k, hjk, hp_ball, hy_ball⟩ := hρenv_ext j _ (hPG_in_env p hp) y hy hEq
      have hdy_p : d_y_min ≤ min ((1 - |(p_ext k) 0|) / 4) (min ((1 - (p_ext k) 0 ^ 2 - (p_ext k) 1) / 4)
          (((p_ext k) 1 - ((p_ext k) 0 ^ 2 - 1)) / 4)) := by
        dsimp only [d_y_min]; rw [dif_pos ⟨p_ext k, hmp_mem k⟩]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p_ext k, hmp_mem k, rfl⟩)
      have hδse_le_dy2 : δ_s_ext k ≤ d_y_min / 2 :=
        (hδse_le k).trans ((hrle_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hstrip := whitneyMovedCoreVar_mem_ball_implies_strip hδmv_pos hεfun_pos (hp_int k)
        (by have := hdy_p.trans (min_le_left _ _); linarith [hdy_min_pos])
        (by have := hdy_p.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [hdy_min_pos])
        hp_ball
      have hs_step : |p 1 - (p_ext k) 0| ≤ δ_s_step / 2 :=
        hstrip.2.2.le.trans ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by dsimp [δ_s_step]; linarith))))
      have hp0_le : |p 0| ≤ ε_outer := by
        have hlt := hstrip.1; rw [hεfun_ext k (p 1) hs_step] at hlt; exact hlt.le
      refine ⟨k, hjk, ?_⟩
      exact hext_uniq k p y (Metric.ball_subset_closedBall hy_ball) hp0_le hstrip.2.2.le
        (Metric.ball_subset_ball (hδse_le k) hp_ball) (by simpa only [← hjk] using hEq)
    · rintro ⟨k, hjk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hfcore_eq (p_ep k) ⟨(hpe_PG k).1.1.le, (hpe_PG k).1.2.le⟩, ← hjk]
        exact hEq_ep k
      · rw [hfcore_eq (p_en k) ⟨(hpe_PG k).2.1.le, (hpe_PG k).2.2.le⟩, ← hjk]
        exact hEq_en k
  -- Exact characterization of ALL self-intersections inside `P_G × P_G`!
  have hself_char : ∀ (p q : Euc 2), p ∈ P_G → q ∈ P_G → p ≠ q →
      (f_core p = f_core q ↔
        ∃ r : Fin m_dp,
          (p = p_pp r ∧ q = q_pp r) ∨ (p = p_pm r ∧ q = q_pm r) ∨
          (p = p_mp r ∧ q = q_mp r) ∨ (p = p_mm r ∧ q = q_mm r) ∨
          (p = q_pp r ∧ q = p_pp r) ∨ (p = q_pm r ∧ q = p_pm r) ∨
          (p = q_mp r ∧ q = p_mp r) ∨ (p = q_mm r ∧ q = p_mm r)) := by
    intro p q hp hq hne
    constructor
    · intro hEq
      rw [hfcore_eq p hp, hfcore_eq q hq] at hEq
      have hne_w : whitneyMovedCoreVar δ_mv ε_fun p ≠ whitneyMovedCoreVar δ_mv ε_fun q := fun h => by
        apply hne; ext i; fin_cases i
        · exact congrArg (fun w : Euc4 => w 0) h
        · exact congrArg (fun w : Euc4 => w 1) h
      obtain ⟨r, ⟨hp_b, hq_b⟩ | ⟨hp_b, hq_b⟩⟩ := hρenv_dp _ (hPG_in_env p hp) _ (hPG_in_env q hq) hne_w hEq
      · refine ⟨r, ?_⟩
        rcases hself_uniq r p q hp.1 hp.2 hq.1 hq.2 hp_b hq_b hEq with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · refine ⟨r, ?_⟩
        rcases hself_uniq r q p hq.1 hq.2 hp.1 hp.2 hq_b hp_b hEq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))))
    · rintro ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_pp r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_pm r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_mp r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_mm r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_pp r).symm
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_pm r).symm
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_mp r).symm
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_mm r).symm
  -- Helper: opposite-sign pair balancing!
  have hpair_bal : ∀ {x y : Euc 2 × Euc 2} {sgn : Euc 2 × Euc 2 → ℤ},
      x ≠ y → (sgn x = 1 ∨ sgn x = -1) → sgn x = -sgn y → IsAlgebraicallyBalanced ({x, y} : Set (Euc 2 × Euc 2)) sgn := by
    intro x y sgn hxy hx hopp
    rcases hx with hx1 | hxm1
    · exact IsAlgebraicallyBalanced.of_pair x y sgn hxy hx1 (by omega)
    · have hswap : ({x, y} : Set (Euc 2 × Euc 2)) = {y, x} := Set.pair_comm x y
      rw [hswap]
      exact IsAlgebraicallyBalanced.of_pair y x sgn hxy.symm (by omega) hxm1
  -- Helper: distinctness of `p_** r` vs `q_** r'` (in particular `p_** r ≠ q_** r`)!
  have hpq_ne_all : ∀ (r₁ r₂ : Fin m_dp) (p q : Euc 2),
      |p 1 - (a_dp r₁) 0| < d_s_min / 4 → |q 1 - (b_dp r₂) 0| < d_s_min / 4 → p ≠ q := fun r₁ r₂ p q hp1 hq1 hEq =>
    hab_ne r₁ r₂ (hs_disj_Sall (a_dp r₁) (b_dp r₂) (p 1) (hma_mem r₁) (hmb_mem r₂) hp1 (hEq ▸ hq1))
  -- Helper: distinctness of `q_pp/q_pm r` vs `q_mp/q_mm r`!
  have hq_cross_ne : ∀ (r : Fin m_dp) (q₁ q₂ : Euc 2),
      q₁ ∈ Metric.ball (p_b_pos r) (r_yb_p r) → q₂ ∈ Metric.ball (p_b_neg r) (r_yb_n r) → q₁ ≠ q₂ :=
    fun r q₁ q₂ h1 h2 hEq => Set.disjoint_left.mp (hdisj_b r)
      (Metric.ball_subset_closedBall h1) (hEq ▸ Metric.ball_subset_closedBall h2)
  -- Assemble all conclusions of `whitney_move_twoScale_core_4d`!
  refine ⟨t_0, s_0, η, U_P, U_col, f_moved,
    ht0_pos, ht0_le00, hs0_gt1, hs0_le00, hη0, hη1,
    hUP_open, hPG_sub_UP, hUcol_open, hbdy_sub_Ucol,
    hfmv_sm, hfmv_bij, hfmv_col, hHmv_ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Image inside `S0.img_sub`
    intro z hz0 hz1 hz2
    rcases hfmv_img z hz0 hz1 hz2 with ⟨w, hw, heq⟩
    rw [← heq, ← hS1_img]
    exact S1.img_in ⟨Φ_sh.symm w, hΦsh_th_sub ⟨w, hw, rfl⟩, rfl⟩
  · -- `f_core` on `P_G` avoids `K_disj`
    intro p hp
    change f_core p ∉ K_disj
    rw [hfcore_eq p hp]
    exact Set.disjoint_left.mp hρenv_disjK ⟨whitneyMovedCoreVar δ_mv ε_fun p, hPG_in_env p hp, rfl⟩
  · -- The whole compact stationary guide patch, not merely its
    -- thin cancellation substrip, is disjoint from the moved sphere.
    intro p hp q hq he
    change f_core p = Φ_col (parabSheetF q) at he
    rw [hfcore_eq p hp] at he
    exact whitneyMovedCoreVar_ne_parabSheetF hδmv_pos hεfun_pos p q
      (hcapF _ (henv_F (hPG_in_env p hp)) q hq he)
  · -- A hit on the original broad moving guide has exactly its own
    -- horizontal parameter, so the stationary complement cannot meet it.
    intro p hp q hq he
    change f_core p = Φ_col (parabSheetG q) at he
    rw [hfcore_eq p hp] at he
    exact stage3_movedCore_eq_original_G_parameter
      (hcapG _ (henv_G (hPG_in_env p hp)) q hq he)
  · -- `f_core` on `P_G` is completely disjoint from `Φ_col ∘ parabSheetF`!
    refine ⟨r_top2, hrtop2_pos, hrtop2_le1.trans hrt1_le0, fun p hp q hq0 hq1 hEq => ?_⟩
    change f_core p = Φ_col (parabSheetF q) at hEq
    rw [hfcore_eq p hp] at hEq
    exact whitneyMovedCoreVar_ne_parabSheetF hδmv_pos hεfun_pos p q (hρenv_F _ (hPG_in_env p hp) q hq0 hq1 hEq)
  · -- External `IsAlgebraicallyBalanced` for each `j : Fin N_ext`!
    intro j
    let T_j : Finset (Fin m_ext) := Finset.univ.filter fun k => j_ext k = j
    let F_k : Fin m_ext → Set (Euc 2 × Euc 2) := fun k => {(p_ep k, y_ep k), (p_en k, y_en k)}
    have hset_eq : {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom j ∧ f_core py.1 = extSurf j py.2} =
        ⋃ k ∈ T_j, F_k k := by
      ext ⟨p, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, T_j, Finset.mem_filter, Finset.mem_univ, true_and, F_k,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hy, hEq⟩
        obtain ⟨k, hk, hh⟩ := (hext_char j p y hp hy).mp hEq
        exact ⟨k,hk,hh⟩
      · rintro ⟨k, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hp : p_ep k ∈ P_G := ⟨(hpe_PG k).1.1.le, (hpe_PG k).1.2.le⟩
          have hy : y_ep k ∈ extDom (j_ext k) := hrye_in_dom k (hyep_b k)
          exact ⟨hp, hy, (hext_char (j_ext k) (p_ep k) (y_ep k) hp hy).mpr ⟨k, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        · have hp : p_en k ∈ P_G := ⟨(hpe_PG k).2.1.le, (hpe_PG k).2.2.le⟩
          have hy : y_en k ∈ extDom (j_ext k) := hrye_in_dom k (hyen_b k)
          exact ⟨hp, hy, (hext_char (j_ext k) (p_en k) (y_en k) hp hy).mpr ⟨k, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hset_eq]
    refine IsAlgebraicallyBalanced.finset_biUnion ?_ ?_
    · intro k hk
      have hjk : j_ext k = j := (Finset.mem_filter.mp hk).2
      have hne_pair : (p_ep k, y_ep k) ≠ (p_en k, y_en k) := fun h => hpe_ne k (congrArg Prod.fst h)
      have hsgn_eq_p : manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_ep k) (y_ep k) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) (p_ep k) (y_ep k) :=
        manifoldTransverseSign4D_congr_nhds orient (hfcore_ev (p_ep k) (hpe_PG k).1.1 (hpe_PG k).1.2) EventuallyEq.rfl
      have hsgn_eq_n : manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_en k) (y_en k) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) (p_en k) (y_en k) :=
        manifoldTransverseSign4D_congr_nhds orient (hfcore_ev (p_en k) (hpe_PG k).2.1 (hpe_PG k).2.2) EventuallyEq.rfl
      have hpm : manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_ep k) (y_ep k) = 1 ∨
          manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_ep k) (y_ep k) = -1 := by
        rw [hsgn_eq_p]
        exact manifoldTransverseSign4D_eq_pm_one_of_ne_zero orient (hEq_ep k) (hsgn_ep k)
      have hbal := hpair_bal
        (sgn := fun py : Euc 2 × Euc 2 => manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) py.1 py.2)
        hne_pair hpm (by dsimp only; rw [hsgn_eq_p, hsgn_eq_n]; exact hsgn_eopp k)
      simpa only [hjk] using hbal
    · intro k₁ _ k₂ _ hne
      rw [Set.disjoint_left]
      rintro ⟨p, y⟩ h1 h2
      have h1s : |p 1 - (p_ext k₁) 0| < d_s_min / 4 := by
        rcases h1 with h | h <;> have hp := congrArg Prod.fst h <;> dsimp only at hp <;> subst hp
        · exact hs_ep k₁
        · exact hs_en k₁
      have h2s : |p 1 - (p_ext k₂) 0| < d_s_min / 4 := by
        rcases h2 with h | h <;> have hp := congrArg Prod.fst h <;> dsimp only at hp <;> subst hp
        · exact hs_ep k₂
        · exact hs_en k₂
      exact hne (hpp_inj_idx (hs_disj_Sall (p_ext k₁) (p_ext k₂) (p 1) (hmp_mem k₁) (hmp_mem k₂) h1s h2s))
  · -- Self `IsAlgebraicallyBalanced` on `P_G × P_G`!
    let P1 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(p_pp r, q_pp r), (p_pm r, q_pm r)}
    let P2 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(p_mp r, q_mp r), (p_mm r, q_mm r)}
    let P3 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(q_pp r, p_pp r), (q_pm r, p_pm r)}
    let P4 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(q_mp r, p_mp r), (q_mm r, p_mm r)}
    let Pr : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => (P1 r ∪ P2 r) ∪ (P3 r ∪ P4 r)
    have hself_eq : {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2} =
        ⋃ r ∈ (Finset.univ : Finset (Fin m_dp)), Pr r := by
      ext ⟨p, q⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ, true_and, Pr, P1, P2, P3, P4,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hq, hne, hEq⟩
        obtain ⟨r, hr⟩ := (hself_char p q hp hq hne).mp hEq
        refine ⟨r, trivial, ?_⟩
        rcases hr with h | h | h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro ⟨r, _, ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))⟩
        · have hp : p_pp r ∈ P_G := ⟨(hpself_PG r).1.1.le, (hpself_PG r).1.2.le⟩
          have hq : q_pp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.1.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hppp_s r).trans (hra_lt_ds r)) (hs_qpp r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inl ⟨rfl, rfl⟩⟩⟩
        · have hp : p_pm r ∈ P_G := ⟨(hpself_PG r).2.1.1.le, (hpself_PG r).2.1.2.le⟩
          have hq : q_pm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.1.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hppm_s r).trans (hra_lt_ds r)) (hs_qpm r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        · have hp : p_mp r ∈ P_G := ⟨(hpself_PG r).2.2.1.1.le, (hpself_PG r).2.2.1.2.le⟩
          have hq : q_mp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.2.1.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hpmp_s r).trans (hra_lt_ds r)) (hs_qmp r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
        · have hp : p_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.1.1.le, (hpself_PG r).2.2.2.1.2.le⟩
          have hq : q_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.2.1.le, (hpself_PG r).2.2.2.2.2.2.2.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hpmm_s r).trans (hra_lt_ds r)) (hs_qmm r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩⟩
        · have hp : q_pp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.1.2.le⟩
          have hq : p_pp r ∈ P_G := ⟨(hpself_PG r).1.1.le, (hpself_PG r).1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hppp_s r).trans (hra_lt_ds r)) (hs_qpp r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩⟩
        · have hp : q_pm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.1.2.le⟩
          have hq : p_pm r ∈ P_G := ⟨(hpself_PG r).2.1.1.le, (hpself_PG r).2.1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hppm_s r).trans (hra_lt_ds r)) (hs_qpm r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩⟩
        · have hp : q_mp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.2.1.2.le⟩
          have hq : p_mp r ∈ P_G := ⟨(hpself_PG r).2.2.1.1.le, (hpself_PG r).2.2.1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hpmp_s r).trans (hra_lt_ds r)) (hs_qmp r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩⟩
        · have hp : q_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.2.1.le, (hpself_PG r).2.2.2.2.2.2.2.2.le⟩
          have hq : p_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.1.1.le, (hpself_PG r).2.2.2.1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hpmm_s r).trans (hra_lt_ds r)) (hs_qmm r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩⟩
    rw [hself_eq]
    refine IsAlgebraicallyBalanced.finset_biUnion ?_ ?_
    · intro r _
      have hs1_pp : manifoldTransverseSign4D orient f_core f_core (p_pp r) (q_pp r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_pp r) (q_pp r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).1.1 (hpself_PG r).1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.1.1 (hpself_PG r).2.2.2.2.1.2)
      have hs1_pm : manifoldTransverseSign4D orient f_core f_core (p_pm r) (q_pm r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_pm r) (q_pm r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).2.1.1 (hpself_PG r).2.1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.2.1.1 (hpself_PG r).2.2.2.2.2.1.2)
      have hs1_mp : manifoldTransverseSign4D orient f_core f_core (p_mp r) (q_mp r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_mp r) (q_mp r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).2.2.1.1 (hpself_PG r).2.2.1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.2.2.1.1 (hpself_PG r).2.2.2.2.2.2.1.2)
      have hs1_mm : manifoldTransverseSign4D orient f_core f_core (p_mm r) (q_mm r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_mm r) (q_mm r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).2.2.2.1.1 (hpself_PG r).2.2.2.1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.2.2.2.1 (hpself_PG r).2.2.2.2.2.2.2.2)
      have hpm_pp := manifoldTransverseSign4D_eq_pm_one_of_ne_zero orient (hEq_pp r) (hsgn_pp r)
      have hpm_mp := manifoldTransverseSign4D_eq_pm_one_of_ne_zero orient (hEq_mp r) (hsgn_mp r)
      have hbal1 : IsAlgebraicallyBalanced (P1 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (sgn := fun pq : Euc 2 × Euc 2 => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2)
          (fun h => hpp_ne r (congrArg Prod.fst h)) (by dsimp only; rwa [hs1_pp]) (by dsimp only; rw [hs1_pp, hs1_pm]; exact hsgn_popp r)
      have hbal2 : IsAlgebraicallyBalanced (P2 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (sgn := fun pq : Euc 2 × Euc 2 => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2)
          (fun h => hpm_ne r (congrArg Prod.fst h)) (by dsimp only; rwa [hs1_mp]) (by dsimp only; rw [hs1_mp, hs1_mm]; exact hsgn_mopp r)
      have hEq_f_pp : f_core (p_pp r) = f_core (q_pp r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).1.1.le, (hpself_PG r).1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.1.2.le⟩]; exact hEq_pp r
      have hEq_f_pm : f_core (p_pm r) = f_core (q_pm r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).2.1.1.le, (hpself_PG r).2.1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.1.2.le⟩]; exact hEq_pm r
      have hEq_f_mp : f_core (p_mp r) = f_core (q_mp r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).2.2.1.1.le, (hpself_PG r).2.2.1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.2.1.2.le⟩]; exact hEq_mp r
      have hEq_f_mm : f_core (p_mm r) = f_core (q_mm r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).2.2.2.1.1.le, (hpself_PG r).2.2.2.1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.2.2.2.1.le, (hpself_PG r).2.2.2.2.2.2.2.2.le⟩]; exact hEq_mm r
      have hbal3 : IsAlgebraicallyBalanced (P3 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (sgn := fun pq : Euc 2 × Euc 2 => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2)
          (fun h => hqp_ne r (congrArg Prod.fst h))
          (by dsimp only; rw [manifoldTransverseSign4D_swap orient hEq_f_pp, hs1_pp]; exact hpm_pp)
          (by dsimp only; rw [manifoldTransverseSign4D_swap orient hEq_f_pp, manifoldTransverseSign4D_swap orient hEq_f_pm,
                  hs1_pp, hs1_pm]; exact hsgn_popp r)
      have hbal4 : IsAlgebraicallyBalanced (P4 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (sgn := fun pq : Euc 2 × Euc 2 => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2)
          (fun h => hqm_ne r (congrArg Prod.fst h))
          (by dsimp only; rw [manifoldTransverseSign4D_swap orient hEq_f_mp, hs1_mp]; exact hpm_mp)
          (by dsimp only; rw [manifoldTransverseSign4D_swap orient hEq_f_mp, manifoldTransverseSign4D_swap orient hEq_f_mm,
                  hs1_mp, hs1_mm]; exact hsgn_mopp r)
      have hdisj12 : Disjoint (P1 r) (P2 r) := by
        rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hcr1 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
        · exact hcr2 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
        · exact hcr3 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
        · exact hcr4 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
      have hdisj34 : Disjoint (P3 r) (P4 r) := by
        rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hcr1 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
        · exact hcr2 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
        · exact hcr3 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
        · exact hcr4 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
      have hdisj12_34 : Disjoint (P1 r ∪ P2 r) (P3 r ∪ P4 r) := by
        rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
        have hp_a : |p 1 - (a_dp r) 0| < d_s_min / 4 := by
          rcases h1 with (h | h) | (h | h) <;> have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
          · exact (hppp_s r).trans (hra_lt_ds r)
          · exact (hppm_s r).trans (hra_lt_ds r)
          · exact (hpmp_s r).trans (hra_lt_ds r)
          · exact (hpmm_s r).trans (hra_lt_ds r)
        have hp_b : |p 1 - (b_dp r) 0| < d_s_min / 4 := by
          rcases h2 with (h | h) | (h | h) <;> have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
          · exact hs_qpp r
          · exact hs_qpm r
          · exact hs_qmp r
          · exact hs_qmm r
        exact hpq_ne_all r r p p hp_a hp_b rfl
      exact (hbal1.union_disjoint hbal2 hdisj12).union_disjoint (hbal3.union_disjoint hbal4 hdisj34) hdisj12_34
    · intro r₁ _ r₂ _ hne
      rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
      have hs1 : |p 1 - (a_dp r₁) 0| < d_s_min / 4 ∨ |p 1 - (b_dp r₁) 0| < d_s_min / 4 := by
        rcases h1 with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;>
          have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
        · exact Or.inl ((hppp_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inl ((hppm_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inl ((hpmp_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inl ((hpmm_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inr (hs_qpp r₁)
        · exact Or.inr (hs_qpm r₁)
        · exact Or.inr (hs_qmp r₁)
        · exact Or.inr (hs_qmm r₁)
      have hs2 : |p 1 - (a_dp r₂) 0| < d_s_min / 4 ∨ |p 1 - (b_dp r₂) 0| < d_s_min / 4 := by
        rcases h2 with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;>
          have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
        · exact Or.inl ((hppp_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inl ((hppm_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inl ((hpmp_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inl ((hpmm_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inr (hs_qpp r₂)
        · exact Or.inr (hs_qpm r₂)
        · exact Or.inr (hs_qmp r₂)
        · exact Or.inr (hs_qmm r₂)
      rcases hs1 with h1a | h1b <;> rcases hs2 with h2a | h2b
      · exact hne (haa_inj (hs_disj_Sall (a_dp r₁) (a_dp r₂) (p 1) (hma_mem r₁) (hma_mem r₂) h1a h2a))
      · exact hab_ne r₁ r₂ (hs_disj_Sall (a_dp r₁) (b_dp r₂) (p 1) (hma_mem r₁) (hmb_mem r₂) h1a h2b)
      · exact hab_ne r₂ r₁ (hs_disj_Sall (a_dp r₂) (b_dp r₁) (p 1) (hma_mem r₂) (hmb_mem r₁) h2a h1b)
      · exact hne (hbb_inj_idx (hs_disj_Sall (b_dp r₁) (b_dp r₂) (p 1) (hmb_mem r₁) (hmb_mem r₂) h1b h2b))
  · -- ZERO self-triple points inside `P_G`!
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23 hEq12 hEq13
    obtain ⟨r₁, hr₁⟩ := (hself_char p₁ p₂ hp₁ hp₂ h12).mp hEq12
    obtain ⟨r₂, hr₂⟩ := (hself_char p₁ p₃ hp₁ hp₃ h13).mp hEq13
    -- First show `r₁ = r₂` via `s`-intervals around `a_dp, b_dp`!
    have hs_slot : ∀ (r : Fin m_dp) (p q : Euc 2),
        ((p = p_pp r ∧ q = q_pp r) ∨ (p = p_pm r ∧ q = q_pm r) ∨
         (p = p_mp r ∧ q = q_mp r) ∨ (p = p_mm r ∧ q = q_mm r) ∨
         (p = q_pp r ∧ q = p_pp r) ∨ (p = q_pm r ∧ q = p_pm r) ∨
         (p = q_mp r ∧ q = p_mp r) ∨ (p = q_mm r ∧ q = p_mm r)) →
        |p 1 - (a_dp r) 0| < d_s_min / 4 ∨ |p 1 - (b_dp r) 0| < d_s_min / 4 := by
      rintro r p q (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl ((hppp_s r).trans (hra_lt_ds r))
      · exact Or.inl ((hppm_s r).trans (hra_lt_ds r))
      · exact Or.inl ((hpmp_s r).trans (hra_lt_ds r))
      · exact Or.inl ((hpmm_s r).trans (hra_lt_ds r))
      · exact Or.inr (hs_qpp r)
      · exact Or.inr (hs_qpm r)
      · exact Or.inr (hs_qmp r)
      · exact Or.inr (hs_qmm r)
    have hr_eq : r₁ = r₂ := by
      rcases hs_slot r₁ p₁ p₂ hr₁ with h1a | h1b <;> rcases hs_slot r₂ p₁ p₃ hr₂ with h2a | h2b
      · exact haa_inj (hs_disj_Sall (a_dp r₁) (a_dp r₂) (p₁ 1) (hma_mem r₁) (hma_mem r₂) h1a h2a)
      · exact absurd (hs_disj_Sall (a_dp r₁) (b_dp r₂) (p₁ 1) (hma_mem r₁) (hmb_mem r₂) h1a h2b) (hab_ne r₁ r₂)
      · exact absurd (hs_disj_Sall (a_dp r₂) (b_dp r₁) (p₁ 1) (hma_mem r₂) (hmb_mem r₁) h2a h1b) (hab_ne r₂ r₁)
      · exact hbb_inj_idx (hs_disj_Sall (b_dp r₁) (b_dp r₂) (p₁ 1) (hmb_mem r₁) (hmb_mem r₂) h1b h2b)
    subst hr_eq
    -- Map the 8 pairwise-distinct slots at `r₁` to `Fin 8` so distinctness is checked ONCE instead of 64×57!
    let slot : Fin 8 → Euc 2 :=
      ![p_pp r₁, p_pm r₁, p_mp r₁, p_mm r₁, q_pp r₁, q_pm r₁, q_mp r₁, q_mm r₁]
    let partner : Fin 8 → Euc 2 :=
      ![q_pp r₁, q_pm r₁, q_mp r₁, q_mm r₁, p_pp r₁, p_pm r₁, p_mp r₁, p_mm r₁]
    have hslot_inj : Function.Injective slot := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij (hpp_ne r₁)
        | exact absurd hij.symm (hpp_ne r₁)
        | exact absurd hij (hpm_ne r₁)
        | exact absurd hij.symm (hpm_ne r₁)
        | exact absurd hij (hqp_ne r₁)
        | exact absurd hij.symm (hqp_ne r₁)
        | exact absurd hij (hqm_ne r₁)
        | exact absurd hij.symm (hqm_ne r₁)
        | exact absurd hij (hcr1 r₁)
        | exact absurd hij.symm (hcr1 r₁)
        | exact absurd hij (hcr2 r₁)
        | exact absurd hij.symm (hcr2 r₁)
        | exact absurd hij (hcr3 r₁)
        | exact absurd hij.symm (hcr3 r₁)
        | exact absurd hij (hcr4 r₁)
        | exact absurd hij.symm (hcr4 r₁)
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmp_b r₁))
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmm_b r₁))
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmp_b r₁))
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmm_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmp_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmm_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmp_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmm_b r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
    have to_slot : ∀ a b : Euc 2,
        ((a = p_pp r₁ ∧ b = q_pp r₁) ∨ (a = p_pm r₁ ∧ b = q_pm r₁) ∨
         (a = p_mp r₁ ∧ b = q_mp r₁) ∨ (a = p_mm r₁ ∧ b = q_mm r₁) ∨
         (a = q_pp r₁ ∧ b = p_pp r₁) ∨ (a = q_pm r₁ ∧ b = p_pm r₁) ∨
         (a = q_mp r₁ ∧ b = p_mp r₁) ∨ (a = q_mm r₁ ∧ b = p_mm r₁)) →
        ∃ i : Fin 8, a = slot i ∧ b = partner i := by
      rintro a b (h | h | h | h | h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
      · exact ⟨6, h⟩
      · exact ⟨7, h⟩
    obtain ⟨i₁, hi1a, hi1b⟩ := to_slot p₁ p₂ hr₁
    obtain ⟨i₂, hi2a, hi2b⟩ := to_slot p₁ p₃ hr₂
    have hi_eq : i₁ = i₂ := hslot_inj (hi1a.symm.trans hi2a)
    exact h23 (hi1b.trans (by rw [hi_eq]; exact hi2b.symm))
  · -- ZERO mixed triple points (`f_core p₁ = f_core p₂ = extSurf j y`)!
    intro p₁ hp₁ p₂ hp₂ h12 hEq12 j y hy hEq_ext
    obtain ⟨r, hr⟩ := (hself_char p₁ p₂ hp₁ hp₂ h12).mp hEq12
    obtain ⟨k, _, hk⟩ := (hext_char j p₁ y hp₁ hy).mp hEq_ext
    have hk_s : |p₁ 1 - (p_ext k) 0| < d_s_min / 4 := by
      rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hs_ep k
      · exact hs_en k
    rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hppp_s r).trans (hra_lt_ds r)))
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hppm_s r).trans (hra_lt_ds r)))
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hpmp_s r).trans (hra_lt_ds r)))
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hpmm_s r).trans (hra_lt_ds r)))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qpp r))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qpm r))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qmp r))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qmm r))
  · -- ZERO external-double-point-on-`f_core` triple points!
    intro p hp j₁ j₂ y₁ hy₁ y₂ hy₂ hne hEq1 hEq2
    obtain ⟨k₁, hj1, hk1⟩ := (hext_char j₁ p y₁ hp hy₁).mp hEq1
    obtain ⟨k₂, hj2, hk2⟩ := (hext_char j₂ p y₂ hp hy₂).mp hEq2
    have h1s : |p 1 - (p_ext k₁) 0| < d_s_min / 4 := by
      rcases hk1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hs_ep k₁
      · exact hs_en k₁
    have h2s : |p 1 - (p_ext k₂) 0| < d_s_min / 4 := by
      rcases hk2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hs_ep k₂
      · exact hs_en k₂
    have hk_eq : k₁ = k₂ := hpp_inj_idx (hs_disj_Sall (p_ext k₁) (p_ext k₂) (p 1) (hmp_mem k₁) (hmp_mem k₂) h1s h2s)
    subst hk_eq
    have hj_eq : j₁ = j₂ := hj1.symm.trans hj2
    have hy_eq : y₁ = y₂ := by
      rcases hk1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hk2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact h1b.trans h2b.symm
      · exact absurd (h1a.symm.trans h2a) (hpe_ne k₁)
      · exact absurd (h2a.symm.trans h1a) (hpe_ne k₁)
      · exact h1b.trans h2b.symm
    rcases hne with hjne | hyne
    · exact hjne hj_eq
    · exact hyne hy_eq

  · intro j p hp y hy he
    obtain ⟨k,hjk,h⟩ := (hext_char j p y hp hy).mp he
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨(hpe_PG k).1.1,(hpe_PG k).1.2,?_⟩
      rw [← hjk]
      exact mem_interior.mpr ⟨Metric.ball (y_ext k) (r_y_ext k),fun y hy => hrye_in_dom k hy,Metric.isOpen_ball,hyep_b k⟩
    · refine ⟨(hpe_PG k).2.1,(hpe_PG k).2.2,?_⟩
      rw [← hjk]
      exact mem_interior.mpr ⟨Metric.ball (y_ext k) (r_y_ext k),fun y hy => hrye_in_dom k hy,Metric.isOpen_ball,hyen_b k⟩
  · intro p hp q hq hne he
    obtain ⟨r,h⟩ := (hself_char p q hp hq hne).mp he
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(hpself_PG r).1,(hpself_PG r).2.2.2.2.1⟩
    · exact ⟨(hpself_PG r).2.1,(hpself_PG r).2.2.2.2.2.1⟩
    · exact ⟨(hpself_PG r).2.2.1,(hpself_PG r).2.2.2.2.2.2.1⟩
    · exact ⟨(hpself_PG r).2.2.2.1,(hpself_PG r).2.2.2.2.2.2.2⟩
    · exact ⟨(hpself_PG r).2.2.2.2.1,(hpself_PG r).1⟩
    · exact ⟨(hpself_PG r).2.2.2.2.2.1,(hpself_PG r).2.1⟩
    · exact ⟨(hpself_PG r).2.2.2.2.2.2.1,(hpself_PG r).2.2.1⟩
    · exact ⟨(hpself_PG r).2.2.2.2.2.2.2,(hpself_PG r).2.2.2.1⟩


#print axioms whitney_move_twoScale_core_full_guides_with_homotopy_4d
end Poincare4DModern.Core
