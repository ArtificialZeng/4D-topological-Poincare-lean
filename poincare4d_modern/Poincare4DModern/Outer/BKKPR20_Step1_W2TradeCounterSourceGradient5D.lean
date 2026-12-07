import Poincare4DModern.Outer.BKKPR20_Step1_ZeroFiveElimination5D
import Batteries.Tactic.OpenPrivate

/-! Relative initial Morse construction with prescribed regular radial walls.
The radial function and cuts are fixed throughout the construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical RealInnerProductSpace
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

open private exists_nested_collar_between_zf isCompact_interior_slab_diff_collar_zf
  exists_pos_gap_on_compact_zf
  from Poincare4DModern.Outer.BKKPR20_Step1_ZeroFiveElimination5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

set_option maxHeartbeats 1200000 in
/-- The existing gradient construction with preassigned radial function and
cuts needs only the displayed regularity and collar conditions. It makes no
changes to the radial function or cuts, including their chamber topology. -/
theorem exists_w2_trade_wallTrapped_gradient_of_radial_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (f : CappedCylinder U → ℝ) (V₀' V₁' : Set (CappedCylinder U)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) →
    (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) →
    Tendsto r_sm (cocompact (CappedCylinder U)) atTop →
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) →
    IsOpen V₀' → IsOpen V₁' → Disjoint V₀' V₁' →
    Set.range (cappedBottom U) ⊆ V₀' → Set.range (cappedTop U) ⊆ V₁' →
    V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} →
    (∀ x : P, f (cappedBottom U x) = 0) →
    (∀ u : U, f (cappedTop U u) = 1) →
    (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) →
    (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) →
    (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) →
    (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) →
    StrictMono slabCut →
    (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) →
    (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) →
    (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) →
    (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) →
    (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) →
    ∃ (F_morse : CappedCylinder U → ℝ)
      (V₀'' V₁'' : Set (CappedCylinder U)) (β : ℝ → ℝ)
      (X_trap : SmoothVectorField 5 (CappedInterior U)) (δ_wall : ℕ → ℝ),
      Continuous r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      Continuous F_morse ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ Disjoint V₀'' V₁'' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧
      Set.range (cappedTop U) ⊆ V₁'' ∧
      V₁'' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      ContDiff ℝ ∞ β ∧
      (∀ s : ℝ, |β s| ≤ 1) ∧
      (∀ w ∈ V₀'' ∪ V₁'',
        F_morse w = (w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * β (r_sm w)) ∧
      (∀ w ∈ V₀'', r_sm w = r_sm (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁'', ∀ hw : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hw⟩)) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
        (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)) ∧
      (∀ x : P, F_morse (cappedBottom U x) = 0) ∧
      (∀ u : U, F_morse (cappedTop U u) = 1) ∧
      (∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1) ∧
      IsMorse 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (F_morse ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w} ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite) ∧
      (∀ k : ℕ, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w →
        ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k|) ∧
      (∀ w : CappedInterior U, 0 ≤ X_trap.lieDeriv (F_morse ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U,
        0 < X_trap.lieDeriv (F_morse ∘ Subtype.val) w ↔
          ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap := by
  classical
  intro _ hr_cyl hr_int hr_close hr_prop hf_cyl hf_int
    hV₀'_open hV₁'_open hV₀₁'_disj hM₀_V₀' hM₁_V₁' hV₁'_O₁
    hf_bot hf_top hf_collar hf_bounds hr_indep_bot hr_indep_top
    hslab_mono hslab_Ioo hslab_step hreg_int hreg_bot hreg_top
  have hr_cont : Continuous r_sm := hr_cyl.continuous
  have hf_cont : Continuous f := hf_cyl.continuous
  have hsub_cpt : ∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k)) := fun k =>
    isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k)
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc 5))
      (M := CappedInterior U) isClosed_univ
      (fun i : CappedInterior U => (chartAt (Euc 5) i).source)
      (fun i => (chartAt (Euc 5) i).open_source)
      (fun w _ => Set.mem_iUnion.mpr ⟨w, mem_chart_source (Euc 5) w⟩)
  let g_fr : CappedInterior U → ℝ := productCometric ρ hρ_sub (f ∘ Subtype.val) hf_int (r_sm ∘ Subtype.val)
  let g_rr : CappedInterior U → ℝ := productCometric ρ hρ_sub (r_sm ∘ Subtype.val) hr_int (r_sm ∘ Subtype.val)
  have hg_fr_cont : Continuous g_fr :=
    ((productChartGradVF ρ hρ_sub (f ∘ Subtype.val) hf_int).contMDiff_lieDeriv hr_int).continuous
  have hg_rr_cont : Continuous g_rr :=
    ((productChartGradVF ρ hρ_sub (r_sm ∘ Subtype.val) hr_int).contMDiff_lieDeriv hr_int).continuous
  have hpick_L : ∀ k : ℕ, ∃ L_k : ℝ, 0 < L_k ∧
      ∀ w : CappedInterior U, r_sm w.1 = slabCut k → w.1 ∉ V₀' ∪ V₁' →
        |g_fr w| < L_k * ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w) := by
    intro k
    let K_k : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k ∧ w.1 ∉ V₀' ∪ V₁'}
    have hKk_cpt : IsCompact K_k :=
      isCompact_interior_slab_diff_collar_zf hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k) (slabCut k)
    rcases K_k.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, zero_lt_one, fun w hrw hnot => ?_⟩
      have hmem : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      rw [hKe] at hmem; exact False.elim hmem
    · let denom : CappedInterior U → ℝ := fun w => (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w
      have hdenom_cont : Continuous denom :=
        ((continuous_const.mul (hf_cont.comp continuous_subtype_val)).mul
          (continuous_const.sub (hf_cont.comp continuous_subtype_val))).mul hg_rr_cont
      obtain ⟨w_min, hw_min_K, hw_min_le⟩ := hKk_cpt.exists_isMinOn hKne hdenom_cont.continuousOn
      obtain ⟨w_max, _, hw_max_ge⟩ :=
        hKk_cpt.exists_isMaxOn hKne (continuous_abs.comp hg_fr_cont).continuousOn
      have hc_pos : 0 < denom w_min := by
        have hfb := hf_bounds w_min
        have hreq : r_sm w_min.1 = slabCut k := le_antisymm hw_min_K.2.1 hw_min_K.1
        have hgrr_pos : 0 < g_rr w_min :=
          (productCometric_self_pos_iff ρ hρ_sub hr_int w_min).mpr (hreg_int k w_min hreq)
        dsimp [denom]
        have h1 : 0 < f w_min.1 * (1 - f w_min.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2)
        nlinarith
      let c_k : ℝ := denom w_min
      let M_k : ℝ := |g_fr w_max|
      have hMk_nn : 0 ≤ M_k := abs_nonneg _
      let L_k : ℝ := M_k / c_k + 1
      have hLk_pos : 0 < L_k := by dsimp [L_k]; positivity
      refine ⟨L_k, hLk_pos, fun w hrw hnot => ?_⟩
      have hwK : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      have h1 : |g_fr w| ≤ M_k := hw_max_ge hwK
      have h2 : c_k ≤ denom w := hw_min_le hwK
      have h3 : L_k * c_k = M_k + c_k := by
        dsimp [L_k]; rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul]
      have h4 : L_k * c_k ≤ L_k * denom w := mul_le_mul_of_nonneg_left h2 hLk_pos.le
      change |g_fr w| < L_k * denom w; linarith
  choose L hL_pos hL_dom using hpick_L
  obtain ⟨β, η, hβ_cd, hβ_Icc, hη_spec, hβ_zero, _, _, hβ'_even, hβ'_odd⟩ :=
    exists_alternating_wall_slope_profile hslab_step hL_pos
  have hβ_bound : ∀ s : ℝ, |β s| ≤ 1 := fun s => by
    have h := hβ_Icc s; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  let F : CappedCylinder U → ℝ := oscillatingCobordismFun f r_sm β
  have hF_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F :=
    contMDiff_oscillatingCobordismFun_cylinder hU hf_cyl hr_cyl hβ_cd
  have hF_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ) :=
    contMDiff_oscillatingCobordismFun_interior hf_int hr_int hβ_cd
  let X_raw : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F ∘ Subtype.val) hF_int
  have hXraw_r_cont : Continuous (X_raw.lieDeriv (r_sm ∘ Subtype.val)) :=
    (X_raw.contMDiff_lieDeriv hr_int).continuous
  have hXraw_r_eq : ∀ w : CappedInterior U,
      X_raw.lieDeriv (r_sm ∘ Subtype.val) w =
        (1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1)) * g_fr w +
        ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * deriv β (r_sm w.1)) * g_rr w := fun w =>
    productCometric_oscillating_r ρ hρ_sub hf_int hr_int hβ_cd w
  have hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
    hr_cyl.comp (contMDiff_cappedBottom hU)
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  let r₁ : Uopen → ℝ := fun v => r_sm (cappedTop U v)
  have hr₁_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ r₁ := hr_cyl.comp (contMDiff_cappedTop hU)
  have hwall_collar : ∀ k : ℕ, ∃ d : ℝ, 0 < d ∧ d ≤ η k / 2 ∧
      ∀ w : CappedInterior U, |r_sm w.1 - slabCut k| < d →
        (Even k → 0 < X_raw.lieDeriv (r_sm ∘ Subtype.val) w) ∧
        (Odd k → X_raw.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
    intro k
    have hηk_pos : 0 < η k := (hη_spec k).1
    let S_int : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k - η k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k + η k ∧
        w.1 ∉ V₀' ∪ V₁'}
    have hSint_cpt : IsCompact S_int :=
      isCompact_interior_slab_diff_collar_zf hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k - η k) (slabCut k + η k)
    let Bad_int : Set (CappedInterior U) :=
      if Even k then
        S_int ∩ {w : CappedInterior U | X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0}
      else
        S_int ∩ {w : CappedInterior U | 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w}
    have hBad_int_cpt : IsCompact Bad_int := by
      dsimp [Bad_int]; split_ifs
      · exact hSint_cpt.inter_right (isClosed_le hXraw_r_cont continuous_const)
      · exact hSint_cpt.inter_right (isClosed_le continuous_const hXraw_r_cont)
    have hBad_int_ne : ∀ w ∈ Bad_int, (r_sm ∘ Subtype.val) w ≠ slabCut k := by
      intro w hw hreq
      change r_sm w.1 = slabCut k at hreq
      have hnot_col : w.1 ∉ V₀' ∪ V₁' := by dsimp [Bad_int] at hw; split_ifs at hw <;> exact hw.1.2.2
      have hdom := hL_dom k w hreq hnot_col
      have hβ0 : β (r_sm w.1) = 0 := by rw [hreq]; exact hβ_zero k
      have hmem_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
        rw [hreq]; exact ⟨by linarith, by linarith⟩
      dsimp [Bad_int] at hw
      split_ifs at hw with hev
      · rcases hev with ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hreq hmem_Ioo hdom
        have hd : deriv β (r_sm w.1) = L (2 * m) := hβ'_even m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : -|g_fr w| ≤ g_fr w := neg_abs_le _
        have hle0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0 := hw.2
        linarith
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, rfl⟩
        have hd : deriv β (r_sm w.1) = -L (2 * m + 1) := hβ'_odd m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : g_fr w ≤ |g_fr w| := le_abs_self _
        have hge0 : 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w := hw.2
        linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_gap⟩ :=
      exists_pos_gap_on_compact_zf hBad_int_cpt (hr_cont.comp continuous_subtype_val)
        (half_pos hηk_pos) hBad_int_ne
    have hK₀_cpt : IsCompact ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedBottom_Icc hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₀ : Set P :=
      ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩
        {x : P | IsCriticalPt 4 (r_sm ∘ cappedBottom U) x}
    have hCrit₀_cpt : IsCompact Crit₀ := hK₀_cpt.inter_right (isClosed_isCriticalPt hr_bot_sm)
    obtain ⟨δ₂, hδ₂_pos, _, hδ₂_gap⟩ :=
      exists_pos_gap_on_compact_zf hCrit₀_cpt hr_bot_sm.continuous (half_pos hηk_pos)
        (fun x hx hreq => hreg_bot k x hreq hx.2)
    have hK₁_cpt : IsCompact (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedTop_Icc hU hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₁ : Set Uopen :=
      (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩ {v : Uopen | IsCriticalPt 4 r₁ v}
    have hCrit₁_cpt : IsCompact Crit₁ := hK₁_cpt.inter_right (isClosed_isCriticalPt hr₁_sm)
    obtain ⟨δ₃, hδ₃_pos, _, hδ₃_gap⟩ :=
      exists_pos_gap_on_compact_zf hCrit₁_cpt hr₁_sm.continuous (half_pos hηk_pos)
        (fun v hv hreq => hreg_top k v hreq hv.2)
    let d : ℝ := min (min δ₁ δ₂) δ₃
    have hd_pos : 0 < d := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    have hd_le : d ≤ η k / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le
    refine ⟨d, hd_pos, hd_le, fun w hw_abs => ?_⟩
    have hw_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
      have habs := abs_lt.mp hw_abs; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    by_cases hw_col : w.1 ∈ V₀' ∪ V₁'
    · have hgfr0 : g_fr w = 0 :=
        productCometric_collar_orthogonal ρ hρ_sub hV₀'_open hV₁'_open hV₁'_O₁
          hf_collar hr_indep_bot hr_indep_top hf_int hr_int w hw_col
      have hreg_w : ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val : CappedInterior U → ℝ) w := by
        rcases hw_col with hw0 | hw1
        · apply not_isCriticalPt_interior_of_bottom_collar hV₀'_open hr_indep_bot hr_int hw0
          intro hcrit₀
          have hr_eq : (r_sm ∘ cappedBottom U) w.1.1.1 = r_sm w.1 := (hr_indep_bot w.1 hw0).symm
          have hmem₀ : w.1.1.1 ∈ Crit₀ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₀⟩
          have hge := hδ₂_gap w.1.1.1 hmem₀
          rw [hr_eq] at hge
          have hd_le2 : d ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        · have hwU : w.1.1.1 ∈ U := (hV₁'_O₁ hw1).2
          apply not_isCriticalPt_interior_of_top_collar hU hV₁'_open hr_indep_top hr_int hw1 hwU
          intro hcrit₁
          have hr_eq : r₁ ⟨w.1.1.1, hwU⟩ = r_sm w.1 := (hr_indep_top w.1 hw1 hwU).symm
          have hmem₁ : (⟨w.1.1.1, hwU⟩ : Uopen) ∈ Crit₁ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₁⟩
          have hge := hδ₃_gap ⟨w.1.1.1, hwU⟩ hmem₁
          rw [hr_eq] at hge
          have hd_le3 : d ≤ δ₃ := min_le_right _ _
          linarith
      have hgrr_pos : 0 < g_rr w :=
        (productCometric_self_pos_iff ρ hρ_sub hr_int w).mpr hreg_w
      have hfb := hf_bounds w
      have hprod_pos : 0 < (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w := by
        have h1 : 0 < f w.1 * (1 - f w.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2); nlinarith
      have hval := hXraw_r_eq w
      rw [hgfr0, mul_zero, zero_add] at hval
      constructor
      · rintro ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hw_Ioo; rw [hval, hβ'_even m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m) := hL_pos (2 * m); nlinarith
      · rintro ⟨m, rfl⟩
        rw [hval, hβ'_odd m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m + 1) := hL_pos (2 * m + 1); nlinarith
    · have hwS : w ∈ S_int := ⟨hw_Ioo.1.le, hw_Ioo.2.le, hw_col⟩
      have hwNotBad : w ∉ Bad_int := fun hbad => by
        have hge : δ₁ ≤ |r_sm w.1 - slabCut k| := hδ₁_gap w hbad
        have hd_le1 : d ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      constructor
      · intro hev; by_contra hle; push Not at hle
        apply hwNotBad; dsimp [Bad_int]; rw [ite_eq_left hev]; exact ⟨hwS, hle⟩
      · intro hodd
        have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
        by_contra hge; push Not at hge
        apply hwNotBad; dsimp [Bad_int]; rw [ite_eq_right hnot_ev]; exact ⟨hwS, hge⟩
  choose δ_raw hδraw_pos hδraw_le hδraw_sign using hwall_collar
  obtain ⟨V₀_mid, C₀_big, hV₀m_open, hC₀b_closed, hM₀_V₀m, hV₀m_C₀b, hC₀b_V₀'⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedBottom U) hV₀'_open hM₀_V₀'
  obtain ⟨V₁_mid, C₁_big, hV₁m_open, hC₁b_closed, hM₁_V₁m, hV₁m_C₁b, hC₁b_V₁'⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedTop U) hV₁'_open hM₁_V₁'
  obtain ⟨V₀'', C₀_small, hV₀''_open, hC₀s_closed, hM₀_V₀'', hV₀''_C₀s, hC₀s_V₀m⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedBottom U) hV₀m_open hM₀_V₀m
  obtain ⟨V₁'', C₁_small, hV₁''_open, hC₁s_closed, hM₁_V₁'', hV₁''_C₁s, hC₁s_V₁m⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedTop U) hV₁m_open hM₁_V₁m
  have hband_locfin : ∀ (c : ℕ → ℝ), (∀ k, c k ≤ 1 / 16) →
      LocallyFinite (fun k : ℕ => {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ c k}) := by
    intro c hc w
    let W_w : Set (CappedInterior U) := {z : CappedInterior U | |r_sm z.1 - r_sm w.1| < 1 / 32}
    have hWw_open : IsOpen W_w :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    refine ⟨W_w, hWw_open.mem_nhds (by change |r_sm w.1 - r_sm w.1| < 1 / 32; norm_num), ?_⟩
    have hsub : {k : ℕ | ({z : CappedInterior U | |r_sm z.1 - slabCut k| ≤ c k} ∩ W_w).Nonempty}.Subsingleton := by
      rintro j ⟨z₁, hz₁_b, hz₁_W⟩ k ⟨z₂, hz₂_b, hz₂_W⟩
      by_contra hne
      have hge := abs_sub_ge_quarter_of_step hslab_step hne
      have htri : |slabCut k - slabCut j| ≤
          |slabCut k - r_sm z₂.1| + |r_sm z₂.1 - r_sm w.1| +
            |r_sm w.1 - r_sm z₁.1| + |r_sm z₁.1 - slabCut j| := by
        have ha1 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) + (r_sm w.1 - r_sm z₁.1))
          (r_sm z₁.1 - slabCut j)
        have ha2 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1))
          (r_sm w.1 - r_sm z₁.1)
        have ha3 := abs_add_le (slabCut k - r_sm z₂.1) (r_sm z₂.1 - r_sm w.1)
        have hEq : (slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) +
            (r_sm w.1 - r_sm z₁.1) + (r_sm z₁.1 - slabCut j) = slabCut k - slabCut j := by ring
        rw [hEq] at ha1; linarith
      rw [abs_sub_comm (slabCut k) (r_sm z₂.1), abs_sub_comm (r_sm w.1) (r_sm z₁.1)] at htri
      have h1 : |r_sm z₁.1 - slabCut j| ≤ c j := hz₁_b
      have h2 : |r_sm z₂.1 - slabCut k| ≤ c k := hz₂_b
      have h3 : |r_sm z₁.1 - r_sm w.1| < 1 / 32 := hz₁_W
      have h4 : |r_sm z₂.1 - r_sm w.1| < 1 / 32 := hz₂_W
      linarith [hc j, hc k]
    exact hsub.finite
  have hδraw_lt16 : ∀ k, δ_raw k ≤ 1 / 16 := fun k => by linarith [(hη_spec k).2, hδraw_le k]
  let U_reg : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀' ∪ V₁')) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < δ_raw k}
  have hUreg_open : IsOpen U_reg :=
    ((hV₀'_open.union hV₁'_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hF_no_crit_Ureg : ∀ w ∈ U_reg, ¬ IsCriticalPt 5 (F ∘ Subtype.val : CappedInterior U → ℝ) w := by
    rintro w (hw_col | hw_wall)
    · exact not_isCriticalPt_oscillatingCobordismFun_collar hV₀'_open hV₁'_open hV₁'_O₁
        hf_collar hf_bounds hf_int hr_int hr_indep_bot hr_indep_top hβ_cd hβ_Icc w hw_col
    · rcases Set.mem_iUnion.mp hw_wall with ⟨k, hwk⟩
      intro hcrit
      have hlie0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w = 0 := by
        change productCometric ρ hρ_sub (F ∘ Subtype.val) hF_int (r_sm ∘ Subtype.val) w = 0
        rw [productCometric_eq_finsum ρ hρ_sub hF_int hr_int w]
        have hzero : ∀ i : CappedInterior U,
            (if w ∈ (chartAt (Euc 5) i).source then
              ρ i w * inner ℝ (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
                (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            else 0) = 0 := by
          intro i
          split_ifs with hw_src
          · have hfd0 : fderiv ℝ ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 :=
              (isCriticalPt_iff_chart (IsManifold.chart_mem_maximalAtlas i) hw_src
                ((hF_int w).of_le (by norm_num))).mp hcrit
            have hg0 : eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 := (eucGrad_eq_zero_iff _ _).mpr hfd0
            rw [hg0, inner_zero_left, mul_zero]
          · rfl
        rw [show (fun i : CappedInterior U =>
            if w ∈ (chartAt (Euc 5) i).source then
              ρ i w * inner ℝ (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
                (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            else 0) = fun _ => 0 from funext hzero, finsum_zero]
      rcases Nat.even_or_odd k with hev | hodd
      · linarith [(hδraw_sign k w hwk).1 hev]
      · linarith [(hδraw_sign k w hwk).2 hodd]
  let C_lock_big : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_big ∪ C₁_big)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4}
  let U_lock : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀_mid ∪ V₁_mid)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4}
  let C_lock_small : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_small ∪ C₁_small)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ δ_raw k / 2}
  have hClock_big_closed : IsClosed C_lock_big :=
    ((hC₀b_closed.union hC₁b_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => 3 * δ_raw k / 4) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hUlock_open : IsOpen U_lock :=
    ((hV₀m_open.union hV₁m_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hClock_small_closed : IsClosed C_lock_small :=
    ((hC₀s_closed.union hC₁s_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => δ_raw k / 2) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hCbig_Ureg : C_lock_big ⊆ U_reg := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀b_V₀' hC₁b_V₁' hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < δ_raw k by linarith [hδraw_pos k]⟩)
  have hUlock_Cbig : U_lock ⊆ C_lock_big := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hV₀m_C₀b hV₁m_C₁b hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 from le_of_lt hwk'⟩)
  have hCsmall_Ulock : C_lock_small ⊆ U_lock := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀s_V₀m hC₁s_V₁m hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ δ_raw k / 2 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 by linarith [hδraw_pos k]⟩)
  let ε₁ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (F w.1 / 4) ((1 - F w.1) / 4))
  have hε₁_cont : Continuous ε₁ :=
    continuous_const.min
      (((hF_int.continuous.div_const 4)).min ((continuous_const.sub hF_int.continuous).div_const 4))
  have hε₁_pos : ∀ w : CappedInterior U, 0 < ε₁ w := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₁, hg₁_sm, hg₁_morse, hg₁_eq, hg₁_close⟩ :=
    exists_morse_approx_manifold hF_int hClock_big_closed hUreg_open hCbig_Ureg
      (fun w hw hc => False.elim (hF_no_crit_Ureg w hw hc)) hε₁_cont hε₁_pos
  have hg₁_bounds : ∀ w : CappedInterior U, 0 < g₁ w ∧ g₁ w < 1 := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    have hcl : -(ε₁ w) < g₁ w - F w.1 ∧ g₁ w - F w.1 < ε₁ w := abs_lt.mp (hg₁_close w)
    have hle1 : ε₁ w ≤ F w.1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₁ w ≤ (1 - F w.1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1, hb.1], by linarith [hcl.2, hb.2]⟩
  have hg₁_reg_small : ∀ w ∈ C_lock_small, ¬ IsCriticalPt 5 g₁ w := by
    intro w hw
    have hev : g₁ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hUlock_open.mem_nhds (hCsmall_Ulock hw)] with z hz
      exact hg₁_eq (hUlock_Cbig hz)
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock hw)))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]; exact hc
  let ε₂ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (g₁ w / 2) ((1 - g₁ w) / 2))
  have hε₂_cont : Continuous ε₂ :=
    continuous_const.min
      ((hg₁_sm.continuous.div_const 2).min ((continuous_const.sub hg₁_sm.continuous).div_const 2))
  have hε₂_pos : ∀ w : CappedInterior U, 0 < ε₂ w := fun w => by
    have hb := hg₁_bounds w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₂, hg₂_sm, hg₂_morse, _, hg₂_eq, hg₂_close, hg₂_inj⟩ :=
    exists_morse_distinct_critical_values_rel hg₁_sm hg₁_morse hClock_small_closed
      hg₁_reg_small hε₂_cont hε₂_pos
  let F_morse : CappedCylinder U → ℝ := fun w =>
    if hw : w ∈ CappedInterior U then g₂ ⟨w, hw⟩ else F w
  have hFmorse_int_eq : (F_morse ∘ Subtype.val : CappedInterior U → ℝ) = g₂ := by
    funext w; simp [F_morse, w.2]
  have hFmorse_eq_F_on_small : ∀ w : CappedInterior U, w ∈ C_lock_small → g₂ w = F w.1 :=
    fun w hw => (hg₂_eq hw).trans (hg₁_eq (hUlock_Cbig (hCsmall_Ulock hw)))
  have hFmorse_eq_F_collar : ∀ w ∈ V₀'' ∪ V₁'', F_morse w = F w := by
    intro w hw; dsimp [F_morse]
    split_ifs with hint
    · exact hFmorse_eq_F_on_small ⟨w, hint⟩ (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw))
    · rfl
  have hFmorse_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F_morse := by
    refine contMDiff_cappedCylinder_of_interior_and_collar hU (hV₀''_open.union hV₁''_open)
      (Set.union_subset_union hM₀_V₀'' hM₁_V₁'') ?_ (by rwa [hFmorse_int_eq])
    exact hF_cyl.contMDiffOn.congr fun w hw => hFmorse_eq_F_collar w hw
  have hFmorse_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (F_morse ∘ Subtype.val : CappedInterior U → ℝ) := by rwa [hFmorse_int_eq]
  have hFmorse_bounds : ∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1 := fun w => by
    change 0 < (F_morse ∘ Subtype.val) w ∧ (F_morse ∘ Subtype.val) w < 1
    rw [hFmorse_int_eq]
    have hb := hg₁_bounds w
    have hcl := abs_lt.mp (hg₂_close w)
    have hle1 : ε₂ w ≤ g₁ w / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₂ w ≤ (1 - g₁ w) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
  have hFmorse_reg_collar : ∀ w : CappedInterior U, w.1 ∈ V₀'' ∪ V₁'' →
      ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) w := by
    intro w hw; rw [hFmorse_int_eq]
    have hev : g₂ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [((hV₀''_open.union hV₁''_open).preimage continuous_subtype_val).mem_nhds hw]
        with z hz
      exact hFmorse_eq_F_on_small z (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hz))
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock
      (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw)))))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]; exact hc
  have hFmorse_crit_fin : ∀ k : ℕ,
      {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite := by
    intro k
    have hK_cpt : IsCompact {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'')) :=
        (hsub_cpt k).diff (hV₀''_open.union hV₁''_open)
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
          {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} =
          r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'') := by
        ext z; constructor
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          have hz_int : z ∈ CappedInterior U := by
            rw [cappedInterior_eq_compl_ends]
            intro hm; exact h2 (Set.union_subset_union hM₀_V₀'' hM₁_V₁'' hm)
          exact ⟨⟨z, hz_int⟩, ⟨h2, h1⟩, rfl⟩
      rw [himg]; exact hdiff_cpt
    have hmorse_K : IsManifoldMorseOn 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ)
        {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      rw [hFmorse_int_eq]; exact hg₂_morse.mono (Set.subset_univ _)
    refine (criticalPoints_inter_compact_finite (hFmorse_int.of_le (by norm_num))
      hK_cpt hmorse_K).subset ?_
    rintro w ⟨hc, hrle⟩; exact ⟨⟨fun hw_col => hFmorse_reg_collar w hw_col hc, hrle⟩, hc⟩
  let X_trap : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F_morse ∘ Subtype.val) hFmorse_int
  -- Choose `δ_wall k := δ_raw k / 4`, keeping `slabCut` 100% UNCHANGED while avoiding ALL critical points!
  let δ_wall : ℕ → ℝ := fun k => δ_raw k / 4
  have hδwall_bd : ∀ k, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16 := fun k =>
    ⟨by dsimp only [δ_wall]; linarith [hδraw_pos k], by dsimp only [δ_wall]; linarith [hδraw_lt16 k]⟩
  have hFmorse_ev_wall : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut k| ≤ δ_wall k →
      (F_morse ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w]
        (F ∘ Subtype.val : CappedInterior U → ℝ) := by
    intro k w hwk
    have hopen : IsOpen {z : CappedInterior U | |r_sm z.1 - slabCut k| < δ_raw k / 2} :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    filter_upwards [hopen.mem_nhds (show |r_sm w.1 - slabCut k| < δ_raw k / 2 by
      dsimp only [δ_wall] at hwk; linarith [hδraw_pos k])] with z hz
    change (F_morse ∘ Subtype.val) z = F z.1
    rw [hFmorse_int_eq]
    exact hFmorse_eq_F_on_small z (Or.inr (Set.mem_iUnion.mpr ⟨k, le_of_lt hz⟩))
  have hFmorse_no_wall : ∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w →
      ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k| := by
    intro w hcw k
    by_contra hle; push Not at hle
    have hev := hFmorse_ev_wall k w hle
    rw [isCriticalPt_congr_of_eventuallyEq hev] at hcw
    exact hF_no_crit_Ureg w (Or.inr (Set.mem_iUnion.mpr ⟨k,
      show |r_sm w.1 - slabCut k| < δ_raw k by dsimp only [δ_wall] at hle; linarith [hδraw_pos k]⟩)) hcw
  have hXtrap_walls : HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap := by
    refine ⟨fun k w hwk => ?_, fun k w hwk => ?_⟩
    · have hXeq : X_trap.toFun w = X_raw.toFun w :=
        productChartGradVF_eq_of_eventuallyEq ρ hρ_sub hFmorse_int hF_int (hFmorse_ev_wall (2 * k) w hwk)
      change 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_trap.toFun w)
      rw [hXeq]
      exact (hδraw_sign (2 * k) w (by dsimp [δ_wall] at hwk; linarith [hδraw_pos (2 * k)])).1 ⟨k, by ring⟩
    · have hXeq : X_trap.toFun w = X_raw.toFun w :=
        productChartGradVF_eq_of_eventuallyEq ρ hρ_sub hFmorse_int hF_int (hFmorse_ev_wall (2 * k + 1) w hwk)
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_trap.toFun w) < 0
      rw [hXeq]
      exact (hδraw_sign (2 * k + 1) w (by dsimp [δ_wall] at hwk; linarith [hδraw_pos (2 * k + 1)])).2 ⟨k, rfl⟩
  have hV₀''_V₀' : V₀'' ⊆ V₀' := (hV₀''_C₀s.trans hC₀s_V₀m).trans (hV₀m_C₀b.trans hC₀b_V₀')
  have hV₁''_V₁' : V₁'' ⊆ V₁' := (hV₁''_C₁s.trans hC₁s_V₁m).trans (hV₁m_C₁b.trans hC₁b_V₁')
  refine ⟨F_morse, V₀'', V₁'', β, X_trap, δ_wall,
    hr_cont, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    hFmorse_cyl.continuous, hFmorse_int, hV₀''_open, hV₁''_open, hV₀₁'_disj.mono hV₀''_V₀' hV₁''_V₁',
    hM₀_V₀'', hM₁_V₁'', hV₁''_V₁'.trans hV₁'_O₁, hβ_cd, hβ_bound, ?_, ?_, ?_, hr_bot_sm, hr₁_sm,
    fun x => by rw [hFmorse_eq_F_collar _ (Or.inl (hM₀_V₀'' ⟨x, rfl⟩))]; exact oscillatingCobordismFun_bot hf_bot x,
    fun u => by rw [hFmorse_eq_F_collar _ (Or.inr (hM₁_V₁'' ⟨u, rfl⟩))]; exact oscillatingCobordismFun_top hf_top u,
    hFmorse_bounds, by rwa [hFmorse_int_eq], by rwa [hFmorse_int_eq], hFmorse_crit_fin,
    hδwall_bd, hFmorse_no_wall,
    fun w => productCometric_self_nonneg ρ hρ_sub hFmorse_int w,
    fun w => productCometric_self_pos_iff ρ hρ_sub hFmorse_int w,
    hXtrap_walls⟩
  · intro w hw
    rw [hFmorse_eq_F_collar w hw]
    unfold F oscillatingCobordismFun
    rw [hf_collar w (Set.union_subset_union hV₀''_V₀' hV₁''_V₁' hw)]
  · exact fun w hw => hr_indep_bot w (hV₀''_V₀' hw)
  · exact fun w hw hwU => hr_indep_top w (hV₁''_V₁' hw) hwU

#print axioms exists_w2_trade_wallTrapped_gradient_of_radial_5d
end Poincare4DModern.Outer
