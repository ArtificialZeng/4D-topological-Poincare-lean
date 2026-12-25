import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TripleFreeCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# V2Assembly — Smooth Arc Concatenation, Uniform Thinning & Triple-Free External Prep
(`OAI_SwarmSep_V2Assembly_SymPrepExt4D`)

Modular building blocks connecting `OAI_SwarmSep_V2Assembly_SymPushOff4D` (`v2Asm_flatFiber_pushOff_diffeo`)
to the full symmetric-contraction + push-off theorem `v2Asm_symContract_with_pushOff_4d`:

1. `v2AsmConcatArc` & `v2AsmConcatArc_props`: `C^∞` plateau-reparametrized concatenation of an
   interior quadratic arc `γ₁` and radial ray `γ₂` (`γ₁ 1 = γ₂ 0`, `‖γ₂ 1‖ = 1`).
2. `v2Asm_thinNormal_into_open_along_arc` & `v2Asm_thinNormal_range_into_open`: uniform `(r_min, ρ_max)`
   thinning guarantees into arbitrary open sets `V`.
3. `v2Asm_smoothCap_of_disc_openCore`: upgrades any regular `CInfFramedDisc b` whose open core
   avoids `Set.range b.map` to a `SmoothCap4D b` with the exact same core and subset framing.
4. `v2Asm_prep_caps_against_fixed`: perturbs a finite family of `SmoothCap4D`s `(C_0, ..., C_{n-1})`
   inside prescribed open rooms `V i` to be self- and pairwise transverse, transverse to every fixed
   external `SmoothCap4D` `E_fix q` (leaving ALL `E_fix q` 100% untouched!), and triple-free on every
   triple involving at least one `C' i`.
5. `v2Asm_torus_pushOff_openEmb_with_collar`: packages `v2Asm_torus_pushOff_openEmb` together with
   standardized exterior collars to yield `(W_big, inv_big, r_col', ρ₀)` simultaneously satisfying
   `hcov_th`, `hcov_ph`, `hCs_col_W`, `hCo_col_W`, `hCs_in_av`, `hCo_in_av`, and `hρ_col`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Smooth Arc Concatenation & Uniform Thinning -/

section ArcConcatAndThinning

/-- Smooth `C^∞` concatenation of two arcs `γ₁, γ₂ : ℝ → Euc2` with `γ₁ 1 = γ₂ 0`,
constant equal to `γ₁ 1` on `(1/3, 2/3)`. -/
def v2AsmConcatArc (γ₁ γ₂ : ℝ → Euc2) (t : ℝ) : Euc2 :=
  if t ≤ (1 / 2 : ℝ) then γ₁ (Real.smoothTransition (3 * t))
  else γ₂ (Real.smoothTransition (3 * t - 2))

lemma v2AsmConcatArc_props {γ₁ γ₂ : ℝ → Euc2}
    (hγ₁_cd : ContDiff ℝ ∞ γ₁) (hγ₂_cd : ContDiff ℝ ∞ γ₂)
    (hjoin : γ₁ 1 = γ₂ 0)
    (hγ₁_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ t‖ < 1)
    (hγ₂_lt : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ₂ t‖ < 1)
    (hγ₂_end : ‖γ₂ 1‖ = 1) :
    ContDiff ℝ ∞ (v2AsmConcatArc γ₁ γ₂) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ‖v2AsmConcatArc γ₁ γ₂ t‖ < 1) ∧
    v2AsmConcatArc γ₁ γ₂ 1 = γ₂ 1 ∧
    ‖v2AsmConcatArc γ₁ γ₂ 1‖ = 1 ∧
    v2AsmConcatArc γ₁ γ₂ '' Set.Icc (0 : ℝ) 1 = (γ₁ '' Set.Icc (0 : ℝ) 1) ∪ (γ₂ '' Set.Icc (0 : ℝ) 1) := by
  have hcd : ContDiff ℝ ∞ (v2AsmConcatArc γ₁ γ₂) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases hlt : t < 1 / 2
    · have hev : v2AsmConcatArc γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₁ (Real.smoothTransition (3 * s)) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => by
          unfold v2AsmConcatArc; rw [ite_eq_left (le_of_lt hs)]
      exact ((hγ₁_cd.comp (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_id))).contDiffAt).congr_of_eventuallyEq hev
    · by_cases hgt : 1 / 2 < t
      · have hev : v2AsmConcatArc γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₂ (Real.smoothTransition (3 * s - 2)) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => by
            unfold v2AsmConcatArc; rw [ite_eq_right (not_le.mpr hs)]
        exact ((hγ₂_cd.comp (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffAt).congr_of_eventuallyEq hev
      · have ht_eq : t = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hmem : t ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by rw [ht_eq]; constructor <;> norm_num
        have hev : v2AsmConcatArc γ₁ γ₂ =ᶠ[𝓝 t] fun _ => γ₁ 1 :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun s hs => by
            unfold v2AsmConcatArc
            split_ifs with h
            · rw [Real.smoothTransition.one_of_one_le (by linarith only [hs.1])]
            · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hs.2]), hjoin]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have h1 : v2AsmConcatArc γ₁ γ₂ 1 = γ₂ 1 := by
    unfold v2AsmConcatArc; rw [ite_eq_right (by norm_num)]
    have harg : (3 : ℝ) * 1 - 2 = 1 := by norm_num
    rw [harg, Real.smoothTransition.one_of_one_le le_rfl]
  have hopen : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖v2AsmConcatArc γ₁ γ₂ t‖ < 1 := by
    intro t ht; unfold v2AsmConcatArc
    split_ifs with h
    · exact hγ₁_lt _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact hγ₂_lt _ ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.lt_one_of_lt_one (by linarith only [ht.2])⟩
  have himg : v2AsmConcatArc γ₁ γ₂ '' Set.Icc (0 : ℝ) 1 =
      (γ₁ '' Set.Icc (0 : ℝ) 1) ∪ (γ₂ '' Set.Icc (0 : ℝ) 1) := by
    ext y; constructor
    · rintro ⟨t, _, rfl⟩; unfold v2AsmConcatArc
      split_ifs with h
      · left; exact ⟨Real.smoothTransition (3 * t),
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩
      · right; exact ⟨Real.smoothTransition (3 * t - 2),
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hcont : ContinuousOn Real.smoothTransition (Set.Icc 0 1) :=
          Real.smoothTransition.continuous.continuousOn
        have hs' : s ∈ Set.Icc (Real.smoothTransition 0) (Real.smoothTransition 1) := by
          rw [Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.one_of_one_le le_rfl]
          exact hs
        obtain ⟨u, hu, hus⟩ := intermediate_value_Icc zero_le_one hcont hs'
        refine ⟨u / 3, ⟨by linarith only [hu.1], by linarith only [hu.2]⟩, ?_⟩
        unfold v2AsmConcatArc; rw [ite_eq_left (by linarith only [hu.2])]
        rw [show (3 : ℝ) * (u / 3) = u by ring, hus]
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          unfold v2AsmConcatArc; rw [ite_eq_left le_rfl,
            Real.smoothTransition.one_of_one_le (by norm_num), hjoin]
        · have hcont : ContinuousOn Real.smoothTransition (Set.Icc 0 1) :=
            Real.smoothTransition.continuous.continuousOn
          have hs' : s ∈ Set.Icc (Real.smoothTransition 0) (Real.smoothTransition 1) := by
            rw [Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.one_of_one_le le_rfl]
            exact hs
          obtain ⟨u, hu, hus⟩ := intermediate_value_Icc zero_le_one hcont hs'
          refine ⟨(u + 2) / 3, ⟨by linarith only [hu.1], by linarith only [hu.2]⟩, ?_⟩
          unfold v2AsmConcatArc; rw [ite_eq_right (by linarith only [hu.1])]
          rw [show (3 : ℝ) * ((u + 2) / 3) - 2 = u by ring, hus]
  exact ⟨hcd, hopen, h1, h1 ▸ hγ₂_end, himg⟩

/-- Uniform `(r_min, ρ_max, U_arc)` guarantee keeping `(C.thinNormal ρ_thin r_thin)(U_arc × ClosedD2)`
inside an arbitrary open set `V` containing `C(γ '' [0, 1] × {0}) ∪ C({γ 1} × ClosedD2)`. -/
theorem v2Asm_thinNormal_into_open_along_arc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_open : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ t‖ < 1)
    {V : Set M} (hV_open : IsOpen V)
    (h_core : ∀ t ∈ Set.Icc (0 : ℝ) 1, C.disc.extMap (euc2ProdToEuc4 (γ t, 0)) ∈ V)
    (h_bdy : ∀ w : Euc2, ‖w‖ ≤ 1 → C.disc.extMap (euc2ProdToEuc4 (γ 1, w)) ∈ V) :
    ∃ (r_min ρ_max : ℝ) (U_arc : Set Euc2),
      0 < r_min ∧ r_min < 1 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      IsOpen U_arc ∧ γ '' Set.Icc (0 : ℝ) 1 ⊆ U_arc ∧
      ∀ (r_thin ρ_thin : ℝ) (hr0 : 0 < r_thin) (_hr_ge : r_min ≤ r_thin) (hr1 : r_thin < 1)
        (hρ0 : 0 < ρ_thin) (_hρ_le : ρ_thin ≤ ρ_max) (hρ1 : ρ_thin ≤ 1),
        ∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          (C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V := by
  classical
  let A : Set Euc2 := γ '' Set.Icc (0 : ℝ) 1
  have hA_cpt : IsCompact A := isCompact_Icc.image hγ_cd.continuous
  let K1 : Set Euc4 := euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ({γ 1} ×ˢ ClosedD2))
  have hK1_cpt : IsCompact K1 :=
    ((hA_cpt.prod isCompact_singleton).union
      (isCompact_singleton.prod (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK1_V : K1 ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, w⟩, h, rfl⟩
    rcases h with ⟨⟨t, ht, rfl⟩, hw⟩ | ⟨rfl, hw⟩
    · have hw0 : w = 0 := hw; subst hw0; exact h_core t ht
    · exact h_bdy w (mem_closedBall_zero_iff.mp hw)
  obtain ⟨η, hη_pos, hη_sub⟩ := hK1_cpt.exists_thickening_subset_open
    (hV_open.preimage C.disc.contMDiff_extMap.continuous) hK1_V
  obtain ⟨δ_t0, hδt0_pos, hδt0⟩ := Metric.continuousAt_iff.mp hγ_cd.continuous.continuousAt (η / 4) (by positivity)
  let δ_t : ℝ := min (δ_t0 / 2) (1 / 2)
  have hδt_pos : 0 < δ_t := lt_min (by positivity) (by norm_num)
  have hδt_le : δ_t ≤ 1 / 2 := min_le_right _ _
  have hγ_tail : ∀ t ∈ Set.Icc (1 - δ_t) 1, ‖γ t - γ 1‖ < η / 4 := fun t ht => by
    have hdt : dist t 1 < δ_t0 := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [ht.2])]
      have : δ_t ≤ δ_t0 / 2 := min_le_left _ _
      linarith only [ht.1, this, hδt0_pos]
    simpa [dist_eq_norm] using hδt0 hdt
  have hhead_cpt : IsCompact ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t)) :=
    isCompact_Icc.image (continuous_norm.comp hγ_cd.continuous)
  have hhead_ne : ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t)).Nonempty :=
    ⟨‖γ 0‖, 0, ⟨le_rfl, by linarith only [hδt_le]⟩, rfl⟩
  obtain ⟨r_in, ⟨t_m, ht_m, hrm_eq⟩, hrm_max⟩ := hhead_cpt.exists_isMaxOn hhead_ne continuousOn_id
  have hrin_lt : r_in < 1 := by
    rw [← hrm_eq]; exact hγ_open t_m ⟨ht_m.1, by linarith only [ht_m.2, hδt_pos]⟩
  let δ_u : ℝ := min (η / 4) ((1 - r_in) / 4)
  have hδu_pos : 0 < δ_u := lt_min (by positivity) (by linarith only [hrin_lt])
  let r_min : ℝ := max (1 / 2) (1 - (1 - r_in) / 4)
  have hrmin_pos : 0 < r_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrmin_lt1 : r_min < 1 := max_lt (by norm_num) (by linarith only [hrin_lt])
  let ρ_max : ℝ := min 1 (η / 4)
  refine ⟨r_min, ρ_max, Metric.thickening δ_u A, hrmin_pos, hrmin_lt1,
    lt_min zero_lt_one (by positivity), min_le_left _ _,
    Metric.isOpen_thickening, Metric.self_subset_thickening hδu_pos A, ?_⟩
  intro r_thin ρ_thin hr0 hr_ge hr1 hρ0 hρ_le hρ1 u hu _ w hw1
  apply hη_sub
  rcases Metric.mem_thickening_iff.mp hu with ⟨_, ⟨t, ht, rfl⟩, hut⟩
  rw [dist_eq_norm] at hut
  have hδu_η : δ_u ≤ η / 4 := min_le_left _ _
  have hδu_r : δ_u ≤ (1 - r_in) / 4 := min_le_right _ _
  have hρ_η : ρ_thin ≤ η / 4 := hρ_le.trans (min_le_right _ _)
  by_cases hle : ‖u‖ ≤ r_thin
  · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ t, 0),
      ⟨(γ t, 0), Or.inl ⟨⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := norm_euc2ProdToEuc4_sub_le u (ρ_thin • w) (γ t) 0
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
    nlinarith only [h1, hut, hδu_η, hρ_η, hρ0, hw1, hη_pos]
  · push Not at hle
    have hgt_rin : r_in < ‖γ t‖ := by
      have htri : ‖u‖ ≤ ‖γ t‖ + ‖u - γ t‖ := by
        simpa [add_sub_cancel] using norm_add_le (γ t) (u - γ t)
      have hrm : 1 - (1 - r_in) / 4 ≤ r_thin := (le_max_right _ _).trans hr_ge
      linarith only [htri, hle, hrm, hut, hδu_r, hrin_lt]
    have ht_tail : 1 - δ_t ≤ t := by
      by_contra hlt; push Not at hlt
      have hle_m : ‖γ t‖ ≤ r_in := hrm_max ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩
      linarith only [hle_m, hgt_rin]
    have hγ1 := hγ_tail t ⟨ht_tail, ht.2⟩
    let s : ℝ := thinNormalScale ρ_thin r_thin ‖u‖
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    have hsw1 : ‖s • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith only [hs0, hs1, hw1]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ 1, s • w),
      ⟨(γ 1, s • w), Or.inr ⟨rfl, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold thinNormalMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := norm_euc2ProdToEuc4_sub_le u (s • w) (γ 1) (s • w)
    rw [sub_self, norm_zero, add_zero] at h1
    have htri : ‖u - γ 1‖ ≤ ‖u - γ t‖ + ‖γ t - γ 1‖ := by
      have : u - γ 1 = (u - γ t) + (γ t - γ 1) := by abel
      rw [this]; exact norm_add_le _ _
    linarith only [h1, htri, hut, hγ1, hδu_η, hη_pos]

/-- Uniform `(r_min, ρ_max)` guarantee keeping `(C.thinNormal ρ_thin r_thin).disc.framing '' {p | p.1 ∈ K_u}`
inside an open set `V` containing `C.disc.core '' {x | x.1 ∈ K_u} ∪ C.disc.framing '' {p | p.1 ∈ K_u ∩ S¹}`. -/
theorem v2Asm_thinNormal_subset_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {K_u : Set Euc2} (hKu_cpt : IsCompact K_u) (hKu_sub : K_u ⊆ ClosedD2)
    {V : Set M} (hV_open : IsOpen V)
    (h_core : ∀ u ∈ K_u, C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V)
    (h_bdy : ∀ p : attachingRegion, (p.1.1 : Euc2) ∈ K_u → b.map p ∈ V) :
    ∃ (r_min ρ_max : ℝ),
      0 < r_min ∧ r_min < 1 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      ∀ (r_thin ρ_thin : ℝ) (hr0 : 0 < r_thin) (_hr_ge : r_min ≤ r_thin) (hr1 : r_thin < 1)
        (hρ0 : 0 < ρ_thin) (_hρ_le : ρ_thin ≤ ρ_max) (hρ1 : ρ_thin ≤ 1),
        ∀ p : StandardHandle, (p.1 : Euc2) ∈ K_u →
          (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing p ∈ V := by
  classical
  have hKS1_cpt : IsCompact (K_u ∩ Metric.sphere (0 : Euc2) 1) :=
    hKu_cpt.inter_right (isClosed_sphere (x := (0 : Euc2)) (ε := 1))
  let A : Set Euc4 :=
    euc2ProdToEuc4 '' ((K_u ×ˢ {(0 : Euc2)}) ∪ ((K_u ∩ Metric.sphere (0 : Euc2) 1) ×ˢ ClosedD2))
  have hA_cpt : IsCompact A :=
    ((hKu_cpt.prod isCompact_singleton).union
      (hKS1_cpt.prod (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hAV : A ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, w⟩, h, rfl⟩
    rcases h with ⟨hu, hw⟩ | ⟨⟨hu, huS⟩, hw⟩
    · have hw0 : w = 0 := hw; subst hw0; exact h_core u hu
    · let p : attachingRegion := ⟨(⟨u, hKu_sub hu⟩, ⟨w, hw⟩), huS⟩
      change C.disc.extMap (handleToEuc4 p.1) ∈ V
      rw [C.disc.extMap_eq p.1, C.disc.agrees_boundary p]
      exact h_bdy p hu
  obtain ⟨η, hη_pos, hη_sub⟩ := hA_cpt.exists_thickening_subset_open
    (hV_open.preimage C.disc.contMDiff_extMap.continuous) hAV
  -- Compact subset of `K_u` away from `K_u ∩ S¹` has norm strictly `< 1`:
  let U_bdy : Set Euc2 := Metric.thickening (η / 2) (K_u ∩ Metric.sphere (0 : Euc2) 1)
  have hUbdy_open : IsOpen U_bdy := Metric.isOpen_thickening
  let K_in : Set Euc2 := K_u \ U_bdy
  have hKin_cpt : IsCompact K_in := hKu_cpt.diff hUbdy_open
  obtain ⟨r_in, hr_in_lt, hr_in_le⟩ : ∃ r_in < (1 : ℝ), ∀ u ∈ K_in, ‖u‖ ≤ r_in := by
    by_cases hne : K_in.Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := hKin_cpt.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖u₀‖, lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hKu_sub hu₀.1)) ?_, fun u hu => hmax hu⟩
      intro heq
      exact hu₀.2 (Metric.self_subset_thickening (by positivity) _ ⟨hu₀.1, mem_sphere_zero_iff_norm.mpr heq⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, zero_lt_one, fun u hu => by rw [hne] at hu; exact hu.elim⟩
  let r_min : ℝ := max (1 / 2) ((1 + r_in) / 2)
  let ρ_max : ℝ := min 1 (η / 2)
  refine ⟨r_min, ρ_max, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith only [hr_in_lt]),
    lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro r_thin ρ_thin hr0 hr_ge hr1 hρ0 hρ_le hρ1 p hpKu
  rw [← (C.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap_eq p]
  apply hη_sub
  by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_thin
  · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), Or.inl ⟨hpKu, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_thin • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
    have hρ_η : ρ_thin ≤ η / 2 := hρ_le.trans (min_le_right _ _)
    have hw1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    nlinarith only [h1, hρ_η, hρ0, hw1, hη_pos]
  · push Not at hle
    have hp_Ubdy : (p.1 : Euc2) ∈ U_bdy := by
      by_contra hnot
      have h1 := hr_in_le p.1.1 ⟨hpKu, hnot⟩
      have h2 : (1 + r_in) / 2 ≤ r_thin := (le_max_right _ _).trans hr_ge
      linarith only [h1, h2, hle, hr_in_lt]
    rcases Metric.mem_thickening_iff.mp hp_Ubdy with ⟨u₁, hu₁, hdu⟩
    rw [dist_eq_norm] at hdu
    let s : ℝ := thinNormalScale ρ_thin r_thin ‖(p.1 : Euc2)‖
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    have hsw1 : ‖s • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₁, s • p.2.1),
      ⟨(u₁, s • p.2.1), Or.inr ⟨hu₁, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold thinNormalMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (s • p.2.1) u₁ (s • p.2.1)
    rw [sub_self, norm_zero, add_zero] at h1
    linarith only [h1, hdu, hη_pos]

/-- Full-disc specialization of `v2Asm_thinNormal_subset_into_open`. -/
theorem v2Asm_thinNormal_range_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {V : Set M} (hV_open : IsOpen V)
    (hV_sub : Set.range C.disc.core ∪ Set.range b.map ⊆ V) :
    ∃ (r_min ρ_max : ℝ),
      0 < r_min ∧ r_min < 1 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      ∀ (r_thin ρ_thin : ℝ) (hr0 : 0 < r_thin) (_hr_ge : r_min ≤ r_thin) (hr1 : r_thin < 1)
        (hρ0 : 0 < ρ_thin) (_hρ_le : ρ_thin ≤ ρ_max) (hρ1 : ρ_thin ≤ 1),
        Set.range (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing ⊆ V := by
  obtain ⟨r_min, ρ_max, h1, h2, h3, h4, h5⟩ :=
    v2Asm_thinNormal_subset_into_open C (isCompact_closedBall _ _) Subset.rfl hV_open
      (fun u hu => by
        let x : ClosedD2 := ⟨u, hu⟩
        have heq : C.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.core x :=
          C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [heq]; exact hV_sub (Or.inl ⟨x, rfl⟩))
      (fun p _ => hV_sub (Or.inr ⟨p, rfl⟩))
  exact ⟨r_min, ρ_max, h1, h2, h3, h4, fun r_thin ρ_thin hr0 hr_ge hr1 hρ0 hρ_le hρ1 => by
    rintro _ ⟨p, rfl⟩; exact h5 r_thin ρ_thin hr0 hr_ge hr1 hρ0 hρ_le hρ1 p p.1.2⟩

end ArcConcatAndThinning

/-! ## Part 2 — Upgrading Regular `CInfFramedDisc` & Triple-Free Prep Against Fixed Caps -/

section TripleFreePrep

/-- Upgrade a regular `CInfFramedDisc b` whose open core avoids `Set.range b.map` to a `SmoothCap4D b`
by thinning its normal fibers away from `S¹`, preserving `.core` and `discCoreMap4D` identically
and keeping `Set.range framing` inside `Set.range D.framing`. -/
theorem v2Asm_smoothCap_of_disc_openCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hcore_disj : ∀ x : ClosedD2, ‖(x : Euc2)‖ < 1 → D.core x ∉ Set.range b.map) :
    ∃ C : SmoothCap4D b,
      Set.range C.disc.framing ⊆ Set.range D.framing ∧
      discCoreMap4D C.disc = discCoreMap4D D ∧
      (∀ x : ClosedD2, C.disc.core x = D.core x) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hb_closed : IsClosed (Set.range b.map) := (isCompact_range b.isEmbedding.continuous).isClosed
  -- Step 1: Collar radius `r_bdy ∈ (0, 1)` where `D.framing '' {r_bdy ≤ ‖p.1‖ < 1}` avoids `range b.map`:
  let K_bdy : Set StandardHandle := attachingRegion
  have hKbdy_cl : IsClosed K_bdy :=
    (isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)
  have hKbdy_cpt : IsCompact K_bdy := hKbdy_cl.isCompact
  have hloc : ∀ p ∈ K_bdy, ∃ r > 0, Set.InjOn D.framing (Metric.ball p r) := fun p _ => by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective p
    obtain ⟨r, hr0, hrU⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr0, hinj.mono hrU⟩
  choose r_loc hr_pos hr_inj using hloc
  obtain ⟨s, hs_mem, hs_sub⟩ := hKbdy_cpt.elim_nhds_subcover
    (fun p : StandardHandle => if hp : p ∈ K_bdy then Metric.ball p (r_loc p hp / 2) else ∅)
    (fun p hp => by simp only [hp, ↓reduceDIte]; exact Metric.ball_mem_nhds p (half_pos (hr_pos p hp)))
  have hKbdy_ne : K_bdy.Nonempty :=
    ⟨(⟨torusAntiE0, mem_closedBall_zero_iff.mpr v2Asm_norm_torusAntiE0.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr v2Asm_norm_torusAntiE0⟩
  have hs_ne : s.Nonempty := by
    rcases hKbdy_ne with ⟨p₀, hp₀⟩
    rcases mem_iUnion₂.mp (hs_sub hp₀) with ⟨q, hqs, _⟩
    exact ⟨q, hqs⟩
  let sImg : Finset ℝ := s.image fun p => if hp : p ∈ K_bdy then r_loc p hp / 2 else 1
  let δ_diag : ℝ := sImg.min' (hs_ne.image _)
  have hδd_pos : 0 < δ_diag := by
    dsimp only [δ_diag, sImg]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hqs, rfl⟩
    have hqK : q ∈ K_bdy := hs_mem q hqs
    simp only [hqK, ↓reduceDIte]; exact half_pos (hr_pos q hqK)
  have hdiag_inj : ∀ p : StandardHandle, ∀ q ∈ K_bdy, dist p q < δ_diag →
      D.framing p = D.framing q → p = q := by
    intro p q hqK hd hEq
    rcases mem_iUnion₂.mp (hs_sub hqK) with ⟨c, hcs, hqc⟩
    have hcK : c ∈ K_bdy := hs_mem c hcs
    simp only [hcK, ↓reduceDIte, Metric.mem_ball] at hqc
    have hle : δ_diag ≤ r_loc c hcK / 2 := by
      have hm := Finset.min'_le sImg _ (Finset.mem_image.mpr ⟨c, hcs, rfl⟩)
      simpa only [hcK, ↓reduceDIte] using hm
    have hpc : p ∈ Metric.ball c (r_loc c hcK) := by
      rw [Metric.mem_ball]
      calc dist p c ≤ dist p q + dist q c := dist_triangle p q c
        _ < δ_diag + r_loc c hcK / 2 := add_lt_add hd hqc
        _ ≤ r_loc c hcK := by linarith only [hle]
    exact hr_inj c hcK hpc (Metric.mem_ball.mpr (by linarith only [hqc, hr_pos c hcK])) hEq
  let K_far : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1 ∈ K_bdy ∧ pq.2 ∈ K_bdy ∧ δ_diag / 2 ≤ dist pq.1 pq.2}
  have hKfar_cpt : IsCompact K_far :=
    ((hKbdy_cl.preimage continuous_fst).inter
      ((hKbdy_cl.preimage continuous_snd).inter
        (isClosed_le continuous_const continuous_dist))).isCompact
  have hKfar_ne : K_far ⊆ (fun pq : StandardHandle × StandardHandle => (D.framing pq.1, D.framing pq.2)) ⁻¹'
      (Set.diagonal M)ᶜ := by
    rintro ⟨p, q⟩ ⟨hp, hq, hd⟩ hEq
    have hbp : b.map ⟨p, hp⟩ = b.map ⟨q, hq⟩ := by
      rw [← D.agrees_boundary ⟨p, hp⟩, ← D.agrees_boundary ⟨q, hq⟩]; exact hEq
    have hpq : p = q := congrArg Subtype.val (b.isEmbedding.injective hbp)
    rw [hpq, dist_self] at hd; linarith only [hd, hδd_pos]
  obtain ⟨η_far, hηf_pos, hηf_sub⟩ := hKfar_cpt.exists_thickening_subset_open
    (isClosed_diagonal.isOpen_compl.preimage
      ((D.framing.continuous.comp continuous_fst).prodMk (D.framing.continuous.comp continuous_snd)))
    hKfar_ne
  let δ_col : ℝ := min (1 / 4) (min (δ_diag / 2) (η_far / 2))
  have hδc_pos : 0 < δ_col := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hcol_disj : ∀ p : StandardHandle, 1 - δ_col < ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
      D.framing p ∉ Set.range b.map := by
    intro p hlo hhi ⟨q, hqEq⟩
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by
      have : δ_col ≤ 1 / 4 := min_le_left _ _; linarith only [hlo, this]
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • p.1.1
    have hu₁_n : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let p₁ : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁_n.le⟩, p.2)
    have hp₁K : p₁ ∈ K_bdy := mem_sphere_zero_iff_norm.mpr hu₁_n
    have hdp : dist p p₁ < δ_col := by
      have hsub : p.1.1 - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      have hd1 : dist p.1 p₁.1 = 1 - ‖(p.1 : Euc2)‖ := by
        change dist p.1.1 u₁ = _; rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hu₁_n, mul_one,
          abs_of_nonpos (by linarith only [hhi])]; ring
      rw [Prod.dist_eq, hd1, dist_self, max_eq_left (by linarith only [hhi])]; linarith only [hlo]
    have hD_eq : D.framing p = D.framing q.1 := hqEq.symm.trans (D.agrees_boundary q).symm
    by_cases hnear : dist p₁ q.1 < δ_diag / 2
    · have hdp_half : dist p p₁ < δ_diag / 2 :=
        lt_of_lt_of_le hdp ((min_le_right _ _).trans (min_le_left _ _))
      have hpq_d : dist p q.1 < δ_diag := by
        calc dist p q.1 ≤ dist p p₁ + dist p₁ q.1 := dist_triangle p p₁ q.1
          _ < δ_diag / 2 + δ_diag / 2 := add_lt_add hdp_half hnear
          _ = δ_diag := by ring
      have heq := hdiag_inj p q.1 q.2 hpq_d hD_eq
      have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [heq] at hhi; linarith only [hhi, h1]
    · push Not at hnear
      have hth : (p, q.1) ∈ Metric.thickening η_far K_far :=
        Metric.mem_thickening_iff.mpr ⟨(p₁, q.1), ⟨hp₁K, q.2, hnear⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hdp ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith only [hηf_pos])))⟩
      exact hηf_sub hth hD_eq
  -- Step 2: Thin `D` on `‖p.1‖ ≤ r₀ := 1 - δ_col / 2` so inner normal fibers also avoid `range b.map`:
  let r₀ : ℝ := 1 - δ_col / 2
  have hr₀_pos : 0 < r₀ := by have : δ_col ≤ 1 / 4 := min_le_left _ _; dsimp only [r₀]; linarith only [this]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith only [hδc_pos]
  let K_in : Set StandardHandle := {p | ‖(p.1 : Euc2)‖ ≤ r₀ ∧ p.2.1 = 0}
  have hKin_cpt : IsCompact K_in :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  have hKin_sub : K_in ⊆ D.framing ⁻¹' (Set.range b.map)ᶜ := by
    rintro ⟨u, w⟩ ⟨hu, hw0⟩
    have hw_eq : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw0
    subst hw_eq
    exact hcore_disj u (lt_of_le_of_lt hu hr₀_lt1)
  obtain ⟨η_in, hηin_pos, hηin_sub⟩ := hKin_cpt.exists_thickening_subset_open
    (hb_closed.isOpen_compl.preimage D.framing.continuous) hKin_sub
  let ρ : ℝ := min 1 (η_in / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let T : Euc4 → Euc4 := thinNormalMap4D ρ r₀
  let hT_cd : ContDiff ℝ ∞ T := contDiff_thinNormalMap4D hr₀_pos hr₀_lt1
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hmapH_eq : ∀ p : StandardHandle, T (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    simp [T, thinNormalMap4D, mapH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH :=
    continuous_fst.prodMk (Continuous.subtype_mk
      (((contDiff_thinNormalScale ρ r₀).continuous.comp
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).smul
        (continuous_subtype_val.comp continuous_snd)) _)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    have h2 := congrArg (thinNormalInv4D ρ r₀) h1
    rw [thinNormalMap4D_leftInv hρ0 hρ1, thinNormalMap4D_leftInv hρ0 hρ1] at h2
    exact isEmbedding_handleToEuc4.injective h2
  let D_th : CInfFramedDisc b :=
    { framing := ⟨fun p => D.framing (mapH p), D.framing.continuous.comp hmapH_cont⟩
      agrees_boundary := fun p => by
        change D.framing (mapH p.1) = b.map p
        have h1 : (1 + r₀) / 2 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]
          linarith only [hr₀_lt1]
        have hmap_id : mapH p.1 = p.1 := isEmbedding_handleToEuc4.injective
          ((hmapH_eq p.1).symm.trans (thinNormalMap4D_eq_id_of_ge hr₀_lt1 h1))
        rw [hmap_id]; exact D.agrees_boundary p
      disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := D.locally_injective (mapH p)
        exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy h => hmapH_inj (hinj hx hy h)⟩
      extMap := D.extMap ∘ T
      contMDiff_extMap := D.contMDiff_extMap.comp hT_cd.contMDiff
      extMap_eq := fun p => by
        change D.extMap (T (handleToEuc4 p)) = D.framing (mapH p)
        rw [hmapH_eq p, D.extMap_eq] }
  refine ⟨⟨D_th, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p
    let z := handleToEuc4 p
    have hT_diff : DifferentiableAt ℝ T z := hT_cd.differentiable (by simp) z
    have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (T z)) ∘ D.extMap) (T z) := by
      let e := chartAt Euc4 (D.extMap (T z))
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ D.extMap) (T z) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z) D.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.extMap (T z)) ∘ D.extMap) ∘ T) z)
    rw [fderiv_comp z hD_diff hT_diff]
    exact (by rw [hmapH_eq p]; exact hD_bij (mapH p) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap (T z)) ∘ D.extMap) (T z))).comp
      (thinNormalMap4D_bijective_fderiv hρ0 hρ1 hr₀_pos hr₀_lt1 z)
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r₀
    · have hsw_eq : thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖ • p.2.1 = ρ • p.2.1 := by
        have ht := thinNormalMap4D_eq_scaleV4D_of_le (ρ := ρ) hr₀_lt1
          (z := handleToEuc4 p) (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)
        have h1 := congrArg (fun z => (euc4ToEuc2Prod z).2) ht
        simpa only [thinNormalMap4D, scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
      apply hηin_sub _ hb
      refine Metric.mem_thickening_iff.mpr ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hle, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      change dist (thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖ • p.2.1) 0 < η_in
      rw [hsw_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      have hρ_le : ρ ≤ η_in / 2 := min_le_right _ _
      nlinarith only [hρ_le, hρ0, mem_closedBall_zero_iff.mp p.2.2, hηin_pos]
    · push Not at hle
      exact hcol_disj (mapH p) (by change 1 - δ_col < ‖(p.1 : Euc2)‖; dsimp only [r₀] at hle; linarith only [hle, hδc_pos]) hp_lt1 hb
  · rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
  · funext u
    change D.extMap (thinNormalMap4D ρ r₀ (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (u, 0))
    rw [thinNormalMap4D_core]
  · intro x
    change D.framing (mapH (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.core x
    have : mapH (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      refine Prod.ext rfl (Subtype.ext ?_); simp [mapH]
    rw [this]; rfl

private def v2AsmDiscCast
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (h : b₁ = b₂) (D : CInfFramedDisc b₁) :
    CInfFramedDisc b₂ := h ▸ D

private lemma v2AsmDiscCast_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (h : b₁ = b₂) (D : CInfFramedDisc b₁) :
    (v2AsmDiscCast h D).framing = D.framing := by subst h; rfl

private lemma v2AsmDiscCast_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (h : b₁ = b₂) (D : CInfFramedDisc b₁) :
    (v2AsmDiscCast h D).core = D.core := by subst h; rfl

private lemma v2AsmDiscCast_cm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (h : b₁ = b₂) (D : CInfFramedDisc b₁) :
    discCoreMap4D (v2AsmDiscCast h D) = discCoreMap4D D := by subst h; rfl

set_option maxHeartbeats 800000 in
/-- **Triple-Free Preparation of Movable Caps Against Fixed External Caps
(`v2Asm_prep_caps_against_fixed`)**:
Perturbs `C : ∀ i : Fin n, SmoothCap4D (b_i i)` inside prescribed open rooms `V i` while leaving
**every** fixed external cap `E_fix q` (`q : Fin Q`) **100% UNTOUCHED**, so that:
- Every `C' i` has open interior inside `V i`,
- Every `C' i` is self-transverse (finite self-DPs in `OpenD2`), triple-free,
- Distinct `(C' i, C' j)` are manifold-transverse (finite mutual DPs in `OpenD2 × OpenD2`),
- Every `(C' i, E_fix q)` is manifold-transverse (finite intersections in `OpenD2 × OpenD2`),
- No self-DP of `C' i` meets `C' j` (`j ≠ i`) or `E_fix q`,
- No mutual DP of `(C' i, C' j)` (`i ≠ j`) meets `E_fix q` or `C' k` (`k ≠ i, j`),
- No self-DP of `E_fix q` meets `C' i`! -/
theorem v2Asm_prep_caps_against_fixed
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {n : ℕ} {b_i : ∀ i : Fin n, FramedDiskBoundary M K}
    (C : ∀ i : Fin n, SmoothCap4D (b_i i))
    (V : Fin n → Set M) (hV_open : ∀ i, IsOpen (V i))
    (hV_sub : ∀ i, (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i)
    (hV_K : ∀ i, Disjoint (V i) K)
    (hV_bdy : ∀ i j, Disjoint (V i) (Set.range (b_i j).map))
    (hb_pw : Pairwise fun i j : Fin n => Disjoint (Set.range (b_i i).map) (Set.range (b_i j).map))
    {Q : ℕ} {bE : ∀ q : Fin Q, FramedDiskBoundary M K}
    (E_fix : ∀ q : Fin Q, SmoothCap4D (bE q))
    (hE_self : ∀ q (x y : ClosedD2), x ≠ y → (E_fix q).disc.core x = (E_fix q).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (E_fix q).disc) (discCoreMap4D (E_fix q).disc) x.1 y.1 ≠ 0)
    (hE_core_bdy : ∀ q i, Disjoint (Set.range (E_fix q).disc.core) (Set.range (b_i i).map))
    (hbE_bdy : ∀ q i, Disjoint (Set.range (bE q).map) (Set.range (b_i i).map))
    (hV_bE : ∀ i q, Disjoint (V i) (Set.range (bE q).map)) :
    ∃ C' : ∀ i : Fin n, SmoothCap4D (b_i i),
      (∀ i, (C' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i) ∧
      (∀ i (x y : ClosedD2), x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (C' i).disc) x.1 y.1) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C' i).disc.core p.1 = (C' i).disc.core p.2}.Finite) ∧
      (∀ i j, i ≠ j → ∀ x y : ClosedD2,
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (C' j).disc) x.1 y.1) ∧
      (∀ i j, i ≠ j → {p : ClosedD2 × ClosedD2 | (C' i).disc.core p.1 = (C' j).disc.core p.2}.Finite) ∧
      (∀ i q (x y : ClosedD2),
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (E_fix q).disc) x.1 y.1) ∧
      (∀ i q, {p : ClosedD2 × ClosedD2 | (C' i).disc.core p.1 = (E_fix q).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (C' i).disc.core x = (C' i).disc.core y → (C' i).disc.core x ≠ (C' i).disc.core z) ∧
      (∀ i j, i ≠ j → ∀ x y z : ClosedD2, x ≠ y →
        (C' i).disc.core x = (C' i).disc.core y → (C' i).disc.core x ≠ (C' j).disc.core z) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x y z : ClosedD2,
        (C' i).disc.core x = (C' j).disc.core y → (C' i).disc.core x ≠ (C' k).disc.core z) ∧
      (∀ i q (x y z : ClosedD2), x ≠ y →
        (C' i).disc.core x = (C' i).disc.core y → (C' i).disc.core x ≠ (E_fix q).disc.core z) ∧
      (∀ i j, i ≠ j → ∀ q (x y z : ClosedD2),
        (C' i).disc.core x = (C' j).disc.core y → (C' i).disc.core x ≠ (E_fix q).disc.core z) ∧
      (∀ i q (x y z : ClosedD2), y ≠ z →
        (E_fix q).disc.core y = (E_fix q).disc.core z → (C' i).disc.core x ≠ (E_fix q).disc.core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 1: Thin dummy copies of `E_fix q` disjoint from `⋃ i, range (b_i i).map` (unchanged `.core`!).
  let B_all : Set M := ⋃ i : Fin n, Set.range (b_i i).map
  have hBall_cl : IsClosed B_all := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (b_i i).isEmbedding.continuous).isClosed
  have hEdum_ex : ∀ q : Fin Q, ∃ E' : SmoothCap4D (bE q),
      Disjoint (Set.range E'.disc.framing) B_all ∧
      discCoreMap4D E'.disc = discCoreMap4D (E_fix q).disc ∧
      (∀ x : ClosedD2, E'.disc.core x = (E_fix q).disc.core x) := fun q => by
    obtain ⟨E', hE'_sub, -, -, hcm, hc, -⟩ :=
      (E_fix q).exists_thinning_into_open hBall_cl.isOpen_compl (by
        rintro y (hy | hy) hB
        · rcases mem_iUnion.mp hB with ⟨i, hi⟩; exact Set.disjoint_left.mp (hE_core_bdy q i) hy hi
        · rcases mem_iUnion.mp hB with ⟨i, hi⟩; exact Set.disjoint_left.mp (hbE_bdy q i) hy hi)
    exact ⟨E', disjoint_compl_left.mono_left hE'_sub, hcm, hc⟩
  choose E_dum hEdum_disj hEdum_cm hEdum_core using hEdum_ex
  have hdp_open : ∀ {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (x y : ClosedD2),
      x ≠ y → D.disc.core x = D.disc.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    intro b D x y hne hEq
    constructor
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_
      let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      by_cases hy1 : ‖(y : Euc2)‖ = 1
      · let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
        have hbEq : b.map px = b.map py := by
          rw [← D.disc.agrees_boundary px, ← D.disc.agrees_boundary py]; exact hEq
        exact hne (congrArg (fun p : attachingRegion => p.1.1) (b.isEmbedding.injective hbEq))
      · have hylt : ‖(y : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) hy1
        exact Set.disjoint_left.mp D.open_disj_bdy
          ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hylt, hEq.symm.trans (D.disc.agrees_boundary px)⟩
          ⟨px, rfl⟩
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      by_cases hx1 : ‖(x : Euc2)‖ = 1
      · let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
        have hbEq : b.map px = b.map py := by
          rw [← D.disc.agrees_boundary px, ← D.disc.agrees_boundary py]; exact hEq
        exact hne (congrArg (fun p : attachingRegion => p.1.1) (b.isEmbedding.injective hbEq))
      · have hxlt : ‖(x : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) hx1
        exact Set.disjoint_left.mp D.open_disj_bdy
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hxlt, hEq.trans (D.disc.agrees_boundary py)⟩
          ⟨py, rfl⟩
  have hE_sfin : ∀ q : Fin Q,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E_fix q).disc.core p.1 = (E_fix q).disc.core p.2}.Finite := fun q =>
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
      (E_fix q).disc (E_fix q).bij_fderiv (hdp_open (E_fix q)) (hE_self q)).1
  -- Step 2: Initial self-transverse perturbation of `C` inside `V i`.
  obtain ⟨C0, -, -, -, hC0_V, hC0_self, -, -, -, -, -, -⟩ :=
    v2Asm_family_transverse_caps C V hV_open hV_sub hV_K hV_bdy hb_pw
      (L_e := 0) (E_ext := Fin.elim0) (KE_ext := Fin.elim0) (UE_ext := Fin.elim0)
      (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
      (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
      (P_avoid := ∅) finite_empty (fun _ => empty_disjoint _)
  have hrange_sub_Vb : ∀ {i : Fin n} (D : SmoothCap4D (b_i i)),
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i →
      Set.range D.disc.framing ⊆ V i ∪ Set.range (b_i i).map := by
    rintro i D hDV _ ⟨p, rfl⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · exact Or.inl (hDV ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩)
    · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      exact Or.inr ⟨q, (D.disc.agrees_boundary q).symm⟩
  -- Step 3: Inductively prepare `C0 0, ..., C0 (n-1)` against `E_dum ⊕ C'_{<k}`!
  have hind : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ Ck : ∀ i : Fin k, SmoothCap4D (b_i ⟨i.1, lt_of_lt_of_le i.2 hk⟩),
        (∀ i : Fin k, (Ck i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          V ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∧
        (∀ i : Fin k, ∀ x y : ClosedD2, x ≠ y → (Ck i).disc.core x = (Ck i).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (Ck i).disc) (discCoreMap4D (Ck i).disc) x.1 y.1 ≠ 0) ∧
        (∀ i : Fin k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Ck i).disc.core p.1 = (Ck i).disc.core p.2}.Finite) ∧
        (∀ i j : Fin k, i ≠ j → ∀ x y : ClosedD2, (Ck i).disc.core x = (Ck j).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (Ck i).disc) (discCoreMap4D (Ck j).disc) x.1 y.1 ≠ 0) ∧
        (∀ i j : Fin k, i ≠ j → {p : ClosedD2 × ClosedD2 | (Ck i).disc.core p.1 = (Ck j).disc.core p.2}.Finite) ∧
        (∀ i : Fin k, ∀ q : Fin Q, ∀ x y : ClosedD2, (Ck i).disc.core x = (E_fix q).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (Ck i).disc) (discCoreMap4D (E_fix q).disc) x.1 y.1 ≠ 0) ∧
        (∀ i : Fin k, ∀ q : Fin Q, {p : ClosedD2 × ClosedD2 | (Ck i).disc.core p.1 = (E_fix q).disc.core p.2}.Finite) ∧
        (∀ i : Fin k, ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          (Ck i).disc.core x = (Ck i).disc.core y → (Ck i).disc.core x ≠ (Ck i).disc.core z) ∧
        (∀ i j : Fin k, i ≠ j → ∀ x y z : ClosedD2, x ≠ y →
          (Ck i).disc.core x = (Ck i).disc.core y → (Ck i).disc.core x ≠ (Ck j).disc.core z) ∧
        (∀ i j l : Fin k, i ≠ j → i ≠ l → j ≠ l → ∀ x y z : ClosedD2,
          (Ck i).disc.core x = (Ck j).disc.core y → (Ck i).disc.core x ≠ (Ck l).disc.core z) ∧
        (∀ i : Fin k, ∀ q : Fin Q, ∀ x y z : ClosedD2, x ≠ y →
          (Ck i).disc.core x = (Ck i).disc.core y → (Ck i).disc.core x ≠ (E_fix q).disc.core z) ∧
        (∀ i j : Fin k, i ≠ j → ∀ q : Fin Q, ∀ x y z : ClosedD2,
          (Ck i).disc.core x = (Ck j).disc.core y → (Ck i).disc.core x ≠ (E_fix q).disc.core z) ∧
        (∀ i : Fin k, ∀ q : Fin Q, ∀ x y z : ClosedD2, y ≠ z →
          (E_fix q).disc.core y = (E_fix q).disc.core z → (Ck i).disc.core x ≠ (E_fix q).disc.core y) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hkn
      have hkle : k ≤ n := Nat.le_of_succ_le hkn
      obtain ⟨Ck, hCk_V, hCk_self, hCk_sfin, hCk_pair, hCk_pfin, hCk_E, hCk_Efin,
        hCk_no3, hCk_noSC, hCk_noMC, hCk_noSE, hCk_noME, hCk_noES⟩ := ih hkle
      let i₀ : Fin n := ⟨k, hkn⟩
      let d0 : SmoothCap4D (b_i i₀) := C0 i₀
      have hd0_self : ∀ x y : ClosedD2, x ≠ y → d0.disc.core x = d0.disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D d0.disc) (discCoreMap4D d0.disc) x.1 y.1 ≠ 0 := by
        intro x y hxy hEq
        have hEq' : discCoreMap4D d0.disc x.1 = discCoreMap4D d0.disc y.1 :=
          (d0.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
            (hEq.trans (d0.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mpr
          (hC0_self i₀ x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)))
      let mE : ℕ := Q + k
      let bAll : Fin mE → FramedDiskBoundary M K :=
        Fin.addCases bE (fun j : Fin k => b_i ⟨j.1, lt_of_lt_of_le j.2 hkle⟩)
      have hbAll_l : ∀ q : Fin Q, bE q = bAll (Fin.castAdd k q) := fun q => by
        dsimp only [bAll]; rw [Fin.addCases_left]
      have hbAll_r : ∀ j : Fin k, b_i ⟨j.1, lt_of_lt_of_le j.2 hkle⟩ = bAll (Fin.natAdd Q j) :=
        fun j => by dsimp only [bAll]; rw [Fin.addCases_right]
      let EAll : ∀ m : Fin mE, CInfFramedDisc (bAll m) :=
        Fin.addCases (motive := fun m => CInfFramedDisc (bAll m))
          (fun q : Fin Q => v2AsmDiscCast (hbAll_l q) (E_dum q).disc)
          (fun j : Fin k => v2AsmDiscCast (hbAll_r j) (Ck j).disc)
      have hEAll_q_eq : ∀ q : Fin Q, EAll (Fin.castAdd k q) = v2AsmDiscCast (hbAll_l q) (E_dum q).disc := fun q =>
        Fin.addCases_left (motive := fun m => CInfFramedDisc (bAll m)) q
      have hEAll_j_eq : ∀ j : Fin k, EAll (Fin.natAdd Q j) = v2AsmDiscCast (hbAll_r j) (Ck j).disc := fun j =>
        Fin.addCases_right (motive := fun m => CInfFramedDisc (bAll m)) j
      have hEAll_bdy : ∀ m : Fin mE, Disjoint (Set.range (EAll m).framing) (Set.range (b_i i₀).map) :=
        Fin.addCases
          (fun q => by
            rw [hEAll_q_eq q, v2AsmDiscCast_framing]
            exact (hEdum_disj q).mono_right (subset_iUnion (fun i => Set.range (b_i i).map) i₀))
          (fun j => by
            rw [hEAll_j_eq j, v2AsmDiscCast_framing]
            have hji : (⟨j.1, lt_of_lt_of_le j.2 hkle⟩ : Fin n) ≠ i₀ := fun he => by
              have := congrArg Fin.val he; dsimp only [i₀] at this; omega
            exact Disjoint.mono_left (hrange_sub_Vb (Ck j) (hCk_V j))
              (Disjoint.union_left (hV_bdy _ i₀) (hb_pw hji)))
      have hd0_bdyE : ∀ m : Fin mE, Disjoint (Set.range d0.disc.framing) (Set.range (bAll m).map) :=
        Fin.addCases
          (fun q => by
            rw [← hbAll_l q]
            exact Disjoint.mono_left (hrange_sub_Vb d0 (hC0_V i₀))
              (Disjoint.union_left (hV_bE i₀ q) (hbE_bdy q i₀).symm))
          (fun j => by
            rw [← hbAll_r j]
            have hij : i₀ ≠ ⟨j.1, lt_of_lt_of_le j.2 hkle⟩ := fun he => by
              have := congrArg Fin.val he; dsimp only [i₀] at this; omega
            exact Disjoint.mono_left (hrange_sub_Vb d0 (hC0_V i₀))
              (Disjoint.union_left (hV_bdy i₀ _) (hb_pw hij)))
      let Z_es : Set M := ⋃ q : Fin Q, (fun p : ClosedD2 × ClosedD2 => (E_fix q).disc.core p.1) ''
        {p | p.1 ≠ p.2 ∧ (E_fix q).disc.core p.1 = (E_fix q).disc.core p.2}
      let Z_cs : Set M := ⋃ i : Fin k, (fun p : ClosedD2 × ClosedD2 => (Ck i).disc.core p.1) ''
        {p | p.1 ≠ p.2 ∧ (Ck i).disc.core p.1 = (Ck i).disc.core p.2}
      let Z_cm : Set M := ⋃ i : Fin k, ⋃ j : {j : Fin k // j ≠ i},
        (fun p : ClosedD2 × ClosedD2 => (Ck i).disc.core p.1) ''
          {p | (Ck i).disc.core p.1 = (Ck j.1).disc.core p.2}
      let Z_ce : Set M := ⋃ i : Fin k, ⋃ q : Fin Q,
        (fun p : ClosedD2 × ClosedD2 => (Ck i).disc.core p.1) ''
          {p | (Ck i).disc.core p.1 = (E_fix q).disc.core p.2}
      let Z : Set M := Z_es ∪ Z_cs ∪ Z_cm ∪ Z_ce
      have hZes : Z_es.Finite := Set.finite_iUnion fun q => (hE_sfin q).image _
      have hZcs : Z_cs.Finite := Set.finite_iUnion fun i => (hCk_sfin i).image _
      have hZcm : Z_cm.Finite := Set.finite_iUnion fun i =>
        Set.finite_iUnion fun j : {j : Fin k // j ≠ i} => (hCk_pfin i j.1 j.2.symm).image _
      have hZce : Z_ce.Finite := Set.finite_iUnion fun i =>
        Set.finite_iUnion fun q => (hCk_Efin i q).image _
      have hZ_fin : Z.Finite := ((hZes.union hZcs).union hZcm).union hZce
      have hZ_bdy : Disjoint Z (Set.range (b_i i₀).map) := by
        refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
        · exact disjoint_iUnion_left.mpr fun q => (hE_core_bdy q i₀).mono_left (by rintro _ ⟨p, _, rfl⟩; exact ⟨p.1, rfl⟩)
        · exact disjoint_iUnion_left.mpr fun i => by
            have hji : (⟨i.1, lt_of_lt_of_le i.2 hkle⟩ : Fin n) ≠ i₀ := fun he => by
              have := congrArg Fin.val he; dsimp only [i₀] at this; omega
            exact (Disjoint.mono_left ((Ck i).disc.range_core_subset.trans (hrange_sub_Vb (Ck i) (hCk_V i)))
              (Disjoint.union_left (hV_bdy _ i₀) (hb_pw hji))).mono_left (by rintro _ ⟨p, _, rfl⟩; exact ⟨p.1, rfl⟩)
        · exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun j => by
            have hji : (⟨i.1, lt_of_lt_of_le i.2 hkle⟩ : Fin n) ≠ i₀ := fun he => by
              have := congrArg Fin.val he; dsimp only [i₀] at this; omega
            exact (Disjoint.mono_left ((Ck i).disc.range_core_subset.trans (hrange_sub_Vb (Ck i) (hCk_V i)))
              (Disjoint.union_left (hV_bdy _ i₀) (hb_pw hji))).mono_left (by rintro _ ⟨p, _, rfl⟩; exact ⟨p.1, rfl⟩)
        · exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun q =>
            (hE_core_bdy q i₀).mono_left (by rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [hp]; exact ⟨p.2, rfl⟩)
      have hd0_int : Disjoint (d0.disc.framing '' handleInterior) (Set.range (b_i i₀).map) :=
        d0.open_disj_bdy.mono_left (image_mono (by exact fun _ hp => hp.1))
      obtain ⟨D₂, hD₂_sub, hD₂_int, hD₂_bij, hD₂_open, hD₂_Z, ⟨e₂, he₂⟩, -, hD₂_pair⟩ :=
        disc_make_transverse_to_discs_and_avoid orient orient.chartSign_locallyConstant
          (Fin.elim0 : Fin 0 → CInfFramedSphere M K) EAll hZ_fin hZ_bdy
          (fun l => Fin.elim0 l) hEAll_bdy d0.disc d0.bij_fderiv hd0_int hd0_bdyE
          (hdp_open d0) hd0_self (fun l => Fin.elim0 l)
      have hD₂_self : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := by
        intro x y hne hEq
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he₂ (e₂.symm q)
        rw [Equiv.apply_symm_apply] at h
        change manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 = _ at h
        rw [h]; exact hd0_self _ _ (e₂.symm q).2.1 (e₂.symm q).2.2
      obtain ⟨D₃, hD₃_sub, hD₃_int, hD₃_bij, hD₃_open, hD₃_Z, ⟨e₃, he₃⟩, -, hD₃_pairEq, hD₃_no3, -, hD₃_noE⟩ :=
        disc_eliminate_bad_self_dp orient orient.chartSign_locallyConstant
          (Fin.elim0 : Fin 0 → CInfFramedSphere M K) EAll hZ_fin
          (fun l => Fin.elim0 l) hEAll_bdy D₂ hD₂_bij (hd0_int.mono_left hD₂_int)
          (fun m => (hd0_bdyE m).mono_left hD₂_sub) hD₂_open hD₂_Z hD₂_self
          (fun l => Fin.elim0 l) hD₂_pair
      -- Upgrade `D₃` to `SmoothCap4D (b_i i₀)` with unchanged `.core` and `discCoreMap4D`!
      have hD₃_openCore : ∀ x : ClosedD2, ‖(x : Euc2)‖ < 1 → D₃.core x ∉ Set.range (b_i i₀).map := fun x hx =>
        Set.disjoint_left.mp (hd0_int.mono_left (hD₃_int.trans hD₂_int))
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨mem_ball_zero_iff.mpr hx, mem_ball_zero_iff.mpr (by norm_num)⟩, rfl⟩
      obtain ⟨Cnew, hCnew_sub, hCnew_cm, hCnew_core⟩ := v2Asm_smoothCap_of_disc_openCore D₃ hD₃_bij hD₃_openCore
      have hCnew_V : Cnew.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i₀ := by
        rintro y ⟨p, hp, rfl⟩
        have hmem : Cnew.disc.framing p ∈ V i₀ ∪ Set.range (b_i i₀).map :=
          hrange_sub_Vb d0 (hC0_V i₀) (hD₂_sub (hD₃_sub (hCnew_sub ⟨p, rfl⟩)))
        exact hmem.resolve_right fun hb => Set.disjoint_left.mp Cnew.open_disj_bdy ⟨p, hp, rfl⟩ hb
      have hCnew_self : ∀ x y : ClosedD2, x ≠ y → Cnew.disc.core x = Cnew.disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D Cnew.disc) x.1 y.1 ≠ 0 := by
        intro x y hne hEq
        rw [hCnew_core, hCnew_core] at hEq; rw [hCnew_cm]
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he₃ (e₃.symm q); rw [Equiv.apply_symm_apply] at h
        change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 = _ at h
        rw [h]; exact hD₂_self _ _ (e₃.symm q).2.1 (e₃.symm q).2.2
      have hCnew_sfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Cnew.disc.core p.1 = Cnew.disc.core p.2}.Finite :=
        (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
          Cnew.disc Cnew.bij_fderiv (hdp_open Cnew) hCnew_self).1
      have hCnew_pair_m : ∀ (m : Fin mE) (x y : ClosedD2), D₃.core x = (EAll m).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (EAll m)) x.1 y.1 ≠ 0 := by
        intro m x y hEq
        obtain ⟨e, he⟩ := hD₃_pairEq m
        let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (EAll m).core p.2} := ⟨(x, y), hEq⟩
        have h := he (e.symm q); rw [Equiv.apply_symm_apply] at h
        change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (EAll m)) x.1 y.1 = _ at h
        rw [h]; exact hD₂_pair m _ _ (e.symm q).2
      have hEAll_q_core : ∀ (q : Fin Q) (y : ClosedD2),
          (EAll (Fin.castAdd k q)).core y = (E_fix q).disc.core y := fun q y => by
        rw [hEAll_q_eq q, v2AsmDiscCast_core]; exact hEdum_core q y
      have hEAll_q_cm : ∀ (q : Fin Q),
          discCoreMap4D (EAll (Fin.castAdd k q)) = discCoreMap4D (E_fix q).disc := fun q => by
        rw [hEAll_q_eq q, v2AsmDiscCast_cm]; exact hEdum_cm q
      have hEAll_j_core : ∀ (j : Fin k) (y : ClosedD2),
          (EAll (Fin.natAdd Q j)).core y = (Ck j).disc.core y := fun j y => by
        rw [hEAll_j_eq j, v2AsmDiscCast_core]
      have hEAll_j_cm : ∀ (j : Fin k),
          discCoreMap4D (EAll (Fin.natAdd Q j)) = discCoreMap4D (Ck j).disc := fun j => by
        rw [hEAll_j_eq j, v2AsmDiscCast_cm]
      have hCnew_E : ∀ (q : Fin Q) (x y : ClosedD2), Cnew.disc.core x = (E_fix q).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D (E_fix q).disc) x.1 y.1 ≠ 0 := by
        intro q x y hEq
        rw [hCnew_core, ← hEAll_q_core q y] at hEq
        rw [hCnew_cm, ← hEAll_q_cm q]
        exact hCnew_pair_m (Fin.castAdd k q) x y hEq
      have hCnew_j : ∀ (j : Fin k) (x y : ClosedD2), Cnew.disc.core x = (Ck j).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D Cnew.disc) (discCoreMap4D (Ck j).disc) x.1 y.1 ≠ 0 := by
        intro j x y hEq
        rw [hCnew_core, ← hEAll_j_core j y] at hEq
        rw [hCnew_cm, ← hEAll_j_cm j]
        exact hCnew_pair_m (Fin.natAdd Q j) x y hEq
      have hpair_open : ∀ {b₁ b₂ : FramedDiskBoundary M K} (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂),
          Disjoint (Set.range D₁.framing) (Set.range b₂.map) →
          Disjoint (Set.range D₂.framing) (Set.range b₁.map) →
          ∀ x y : ClosedD2, D₁.core x = D₂.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
        intro b₁ b₂ D₁ D₂ h12 h21 x y hEq
        refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_,
          lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_⟩
        · let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
          exact Set.disjoint_left.mp h21 (D₂.range_core_subset ⟨y, rfl⟩) ⟨px, (D₁.agrees_boundary px).symm.trans hEq⟩
        · let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
          exact Set.disjoint_left.mp h12 (D₁.range_core_subset ⟨x, rfl⟩) ⟨py, (D₂.agrees_boundary py).symm.trans hEq.symm⟩
      have hCnew_Efin : ∀ q : Fin Q,
          {p : ClosedD2 × ClosedD2 | Cnew.disc.core p.1 = (E_fix q).disc.core p.2}.Finite := fun q => by
        have hEq_set : {p : ClosedD2 × ClosedD2 | Cnew.disc.core p.1 = (E_fix q).disc.core p.2} =
            {p : ClosedD2 × ClosedD2 | Cnew.disc.core p.1 = (E_dum q).disc.core p.2} := by
          ext p; simp only [mem_ofPred_eq, hEdum_core]
        rw [hEq_set]
        exact (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
          Cnew.disc Cnew.bij_fderiv (E_dum q).disc
          (hpair_open Cnew.disc (E_dum q).disc
            ((by have h := hd0_bdyE (Fin.castAdd k q); rwa [← hbAll_l q] at h :
              Disjoint (Set.range d0.disc.framing) (Set.range (bE q).map)).mono_left
              (hCnew_sub.trans (hD₃_sub.trans hD₂_sub)))
            ((hEdum_disj q).mono_right (subset_iUnion (fun i => Set.range (b_i i).map) i₀)))
          (fun x y hEq => by rw [hEdum_cm q]; exact hCnew_E q x y (hEq.trans (hEdum_core q y)))).1
      have hCnew_jfin : ∀ j : Fin k,
          {p : ClosedD2 × ClosedD2 | Cnew.disc.core p.1 = (Ck j).disc.core p.2}.Finite := fun j => by
        have hji : (⟨j.1, lt_of_lt_of_le j.2 hkle⟩ : Fin n) ≠ i₀ := fun he => by
          have := congrArg Fin.val he; dsimp only [i₀] at this; omega
        exact (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
          Cnew.disc Cnew.bij_fderiv (Ck j).disc
          (hpair_open Cnew.disc (Ck j).disc
            (Disjoint.mono_left (hrange_sub_Vb Cnew hCnew_V) (Disjoint.union_left (hV_bdy i₀ _) (hb_pw hji.symm)))
            (Disjoint.mono_left (hrange_sub_Vb (Ck j) (hCk_V j)) (Disjoint.union_left (hV_bdy _ i₀) (hb_pw hji))))
          (hCnew_j j)).1
      let Cnext : ∀ i : Fin (k + 1), SmoothCap4D (b_i ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) := fun i =>
        if h : i.1 < k then Ck ⟨i.1, h⟩
        else (by have he : (⟨i.1, lt_of_lt_of_le i.2 hkn⟩ : Fin n) = i₀ := Fin.ext (by dsimp [i₀]; omega)
                 exact he ▸ Cnew)
      have hCn_old : ∀ (i : Fin (k + 1)) (h : i.1 < k), Cnext i = Ck ⟨i.1, h⟩ := fun i h => dite_eq_left h
      have hCn_last : Cnext (Fin.last k) = Cnew := by
        dsimp only [Cnext, Fin.last]; rw [dite_eq_right (lt_irrefl k)]
      have hCnew_notZ : ∀ x : ClosedD2, Cnew.disc.core x ∉ Z := fun x hx =>
        Set.disjoint_left.mp hD₃_Z ⟨x, (hCnew_core x).symm⟩ hx
      refine ⟨Cnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; by_cases h : i.1 < k
        · rw [hCn_old i h]; exact hCk_V ⟨i.1, h⟩
        · have hi : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hi; rw [hCn_last]; exact hCnew_V
      · intro i; by_cases h : i.1 < k
        · rw [hCn_old i h]; exact hCk_self ⟨i.1, h⟩
        · have hi : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hi; rw [hCn_last]; exact hCnew_self
      · intro i; by_cases h : i.1 < k
        · rw [hCn_old i h]; exact hCk_sfin ⟨i.1, h⟩
        · have hi : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hi; rw [hCn_last]; exact hCnew_sfin
      · intro i j hij x y hEq
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · rw [hCn_old i hi, hCn_old j hj] at hEq ⊢
          exact hCk_pair ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) x y hEq
        · have hjl : j = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hjl; rw [hCn_old i hi, hCn_last] at hEq ⊢
          have hEq' : discCoreMap4D Cnew.disc y.1 = discCoreMap4D (Ck ⟨i.1, hi⟩).disc x.1 :=
            (Cnew.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
              (hEq.symm.trans ((Ck ⟨i.1, hi⟩).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
          rw [manifoldTransverseSign4D_swap orient hEq']; exact hCnew_j ⟨i.1, hi⟩ y x hEq.symm
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; rw [hCn_last, hCn_old j hj] at hEq ⊢
          exact hCnew_j ⟨j.1, hj⟩ x y hEq
        · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
      · intro i j hij
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [hCn_old i hi, hCn_old j hj]
          exact hCk_pfin ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · have hjl : j = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hjl; simp only [hCn_old i hi, hCn_last]
          exact ((hCnew_jfin ⟨i.1, hi⟩).image Prod.swap).subset fun p hp => ⟨p.swap, hp.symm, rfl⟩
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; simp only [hCn_last, hCn_old j hj]; exact hCnew_jfin ⟨j.1, hj⟩
        · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
      · intro i q; by_cases hi : i.1 < k
        · rw [hCn_old i hi]; exact hCk_E ⟨i.1, hi⟩ q
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; rw [hCn_last]; exact hCnew_E q
      · intro i q; by_cases hi : i.1 < k
        · simp only [hCn_old i hi]; exact hCk_Efin ⟨i.1, hi⟩ q
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; simp only [hCn_last]; exact hCnew_Efin q
      · intro i x y z hxy hxz hyz hEq
        by_cases hi : i.1 < k
        · rw [hCn_old i hi] at hEq ⊢; exact hCk_no3 ⟨i.1, hi⟩ x y z hxy hxz hyz hEq
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; rw [hCn_last] at hEq ⊢; simp only [hCnew_core] at hEq ⊢
          exact hD₃_no3 x y z hxy hxz hyz hEq
      · intro i j hij x y z hxy hEq hbad
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [hCn_old i hi, hCn_old j hj] at hEq hbad
          exact hCk_noSC ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) x y z hxy hEq hbad
        · have hjl : j = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hjl; simp only [hCn_old i hi, hCn_last] at hEq hbad
          exact hCnew_notZ z (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i.1, hi⟩, (x, y), ⟨hxy, hEq⟩, hbad⟩))))
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; simp only [hCn_last, hCn_old j hj] at hEq hbad
          rw [hCnew_core, hCnew_core] at hEq; rw [hCnew_core, ← hEAll_j_core ⟨j.1, hj⟩ z] at hbad
          exact hD₃_noE (Fin.natAdd Q ⟨j.1, hj⟩) x y z hxy hEq hbad
        · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
      · intro i j l hij hil hjl x y z hEq hbad
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> by_cases hl : l.1 < k
        · simp only [hCn_old i hi, hCn_old j hj, hCn_old l hl] at hEq hbad
          exact hCk_noMC ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩
            (fun h => hij (Fin.ext (Fin.mk.inj h)))
            (fun h => hil (Fin.ext (Fin.mk.inj h)))
            (fun h => hjl (Fin.ext (Fin.mk.inj h))) x y z hEq hbad
        · have hll : l = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hll; simp only [hCn_old i hi, hCn_old j hj, hCn_last] at hEq hbad
          have hne' : (⟨j.1, hj⟩ : Fin k) ≠ ⟨i.1, hi⟩ := fun h => hij (Fin.ext (by exact (congrArg Fin.val h).symm))
          exact hCnew_notZ z (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i.1, hi⟩, mem_iUnion.mpr ⟨⟨⟨j.1, hj⟩, hne'⟩, (x, y), hEq, hbad⟩⟩)))
        · have hjl' : j = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hjl'; simp only [hCn_old i hi, hCn_last, hCn_old l hl] at hEq hbad
          have hne' : (⟨l.1, hl⟩ : Fin k) ≠ ⟨i.1, hi⟩ := fun h => hil (Fin.ext (by exact (congrArg Fin.val h).symm))
          exact hCnew_notZ y (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i.1, hi⟩, mem_iUnion.mpr ⟨⟨⟨l.1, hl⟩, hne'⟩, (x, z), hbad, hEq⟩⟩)))
        · exact absurd (Fin.ext (by omega : j.1 = l.1)) hjl
        · have hil' : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil'; simp only [hCn_last, hCn_old j hj, hCn_old l hl] at hEq hbad
          have hne' : (⟨l.1, hl⟩ : Fin k) ≠ ⟨j.1, hj⟩ := fun h => hjl (Fin.ext (by exact (congrArg Fin.val h).symm))
          exact hCnew_notZ x (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j.1, hj⟩, mem_iUnion.mpr ⟨⟨⟨l.1, hl⟩, hne'⟩, (y, z), hEq.symm.trans hbad, hEq.symm⟩⟩)))
        · exact absurd (Fin.ext (by omega : i.1 = l.1)) hil
        · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
        · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
      · intro i q x y z hxy hEq hbad
        by_cases hi : i.1 < k
        · rw [hCn_old i hi] at hEq hbad; exact hCk_noSE ⟨i.1, hi⟩ q x y z hxy hEq hbad
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; rw [hCn_last] at hEq hbad
          rw [hCnew_core, hCnew_core] at hEq
          rw [hCnew_core, ← hEAll_q_core q z] at hbad
          exact hD₃_noE (Fin.castAdd k q) x y z hxy hEq hbad
      · intro i j hij q x y z hEq hbad
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [hCn_old i hi, hCn_old j hj] at hEq hbad
          exact hCk_noME ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) q x y z hEq hbad
        · have hjl : j = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hjl; simp only [hCn_old i hi, hCn_last] at hEq hbad
          exact hCnew_notZ y (Or.inr (mem_iUnion.mpr ⟨⟨i.1, hi⟩, mem_iUnion.mpr ⟨q, (x, z), hbad, hEq⟩⟩))
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; simp only [hCn_last, hCn_old j hj] at hEq hbad
          exact hCnew_notZ x (Or.inr (mem_iUnion.mpr ⟨⟨j.1, hj⟩, mem_iUnion.mpr ⟨q, (y, z), hEq.symm.trans hbad, hEq.symm⟩⟩))
        · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
      · intro i q x y z hyz hEq hbad
        by_cases hi : i.1 < k
        · rw [hCn_old i hi] at hbad; exact hCk_noES ⟨i.1, hi⟩ q x y z hyz hEq hbad
        · have hil : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          subst hil; rw [hCn_last] at hbad
          exact hCnew_notZ x (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨q, (y, z), ⟨hyz, hEq⟩, hbad.symm⟩))))
  obtain ⟨Cn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hind n le_rfl
  have to_tr : ∀ {b₁ b₂ : FramedDiskBoundary M K} (D₁ : SmoothCap4D b₁) (D₂ : SmoothCap4D b₂)
      (x y : ClosedD2),
      (D₁.disc.core x = D₂.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₁.disc) (discCoreMap4D D₂.disc) x.1 y.1 ≠ 0) →
      IsManifoldTransverseAt 4 (discCoreMap4D D₁.disc) (discCoreMap4D D₂.disc) x.1 y.1 := by
    intro b₁ b₂ D₁ D₂ x y hs hEq
    have hcore : D₁.disc.core x = D₂.disc.core y :=
      (D₁.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
        (hEq.trans (D₂.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)))
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp (hs hcore) hEq
  exact ⟨Cn, h1, fun i x y hxy => to_tr (Cn i) (Cn i) x y (h2 i x y hxy), h3,
    fun i j hij x y => to_tr (Cn i) (Cn j) x y (h4 i j hij x y), h5,
    fun i q x y => to_tr (Cn i) (E_fix q) x y (h6 i q x y), h7,
    h8, h9, h10, h11, h12, h13⟩

end TripleFreePrep

/-! ## Part 3 — Collar-Matched Push-Off Open Torus Embedding -/

section CollarMatchedTorusEmb

/-- **Collar-Matched Open Torus Embedding (`v2Asm_torus_pushOff_openEmb_with_collar`)**:
Given a surface stage `S`, standardized handle caps `(C_A j, C_B j)` with collar radii
`r_col_A j, r_col_B j ∈ [3/4, 1)` and slopes `Λ_A j, Λ_B j ∈ (0, 1/2]`, and an open neighborhood
`V_amb ⊇ ⋃ j, S.torusMap j '' modelPuncturedTorus4D`, constructs shrunk pairwise-disjoint open
embeddings `(W j, S.torusMap j, inv j)` inside `V_amb`, updated collar radii
`r'_A j ∈ [r_col_A j, 1)`, `r'_B j ∈ [r_col_B j, 1)`, and uniform shell thickness `ρ₀ ∈ (0, 1/16]`
such that ALL torus-shell hypotheses of `v2Asm_flatFiber_pushOff_diffeo` hold simultaneously for
every handle `j` and BOTH sides `A` and `B`! -/
theorem v2Asm_torus_pushOff_openEmb_with_collar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCA_disj : ∀ j, Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB_disj : ∀ j, Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (r_A Λ_A r_B Λ_B : Fin S.toThickened.genus → ℝ)
    (hrA_lo : ∀ j, 3 / 4 ≤ r_A j) (hrA_lt : ∀ j, r_A j < 1)
    (hΛA0 : ∀ j, 0 < Λ_A j) (hΛA1 : ∀ j, Λ_A j ≤ 1 / 2)
    (hrB_lo : ∀ j, 3 / 4 ≤ r_B j) (hrB_lt : ∀ j, r_B j < 1)
    (hΛB0 : ∀ j, 0 < Λ_B j) (hΛB1 : ∀ j, Λ_B j ≤ 1 / 2)
    (hCA_col : ∀ j (p : StandardHandle), r_A j ≤ ‖(p.1 : Euc2)‖ →
      (C_A j).disc.framing p = S.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))))
    (hCB_col : ∀ j (p : StandardHandle), r_B j ≤ ‖(p.1 : Euc2)‖ →
      (C_B j).disc.framing p = S.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb) :
    ∃ (W : Fin S.toThickened.genus → Set Euc4) (inv : Fin S.toThickened.genus → M → Euc4)
      (r'_A r'_B : Fin S.toThickened.genus → ℝ) (ρ₀ : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
      (∀ j, r_A j ≤ r'_A j ∧ r'_A j < 1 ∧ r_B j ≤ r'_B j ∧ r'_B j < 1) ∧
      (∀ j, ρ₀ ≤ (1 / 2) * Λ_A j * (1 - r'_A j) ∧ ρ₀ ≤ (1 / 2) * Λ_B j * (1 - r'_B j)) ∧
      (∀ j, IsOpen (W j) ∧ modelPuncturedTorus4D ⊆ W j ∧
        W j ⊆ S.torusOpenDom j ∧ W j ⊆ torusThickOpenDom ∧
        IsOpen (S.torusMap j '' W j) ∧ S.torusMap j '' W j ⊆ V_amb ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv j) (S.torusMap j '' W j) ∧
        (∀ z ∈ W j, inv j (S.torusMap j z) = z) ∧
        (∀ y ∈ S.torusMap j '' W j, S.torusMap j (inv j y) = y) ∧
        (∀ w ∈ W j, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
          S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))) ∧
      Pairwise (fun j₁ j₂ => Disjoint (S.torusMap j₁ '' W j₁) (S.torusMap j₂ '' W j₂)) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
        |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W j) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
        |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W j) ∧
      (∀ j (u w : Euc2), r'_A j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
        extBasisModel4D false (collarLinMap (Λ_A j) (euc2ProdToEuc4 (u, w))) ∈ W j) ∧
      (∀ j (u w : Euc2), r'_B j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
        extBasisModel4D true (collarLinMap (Λ_B j) (euc2ProdToEuc4 (u, w))) ∈ W j) ∧
      (∀ j l, Disjoint ((C_A l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r'_A l})
        (S.torusMap j '' {w : Euc4 | w ∈ W j ∧ ‖torusThickInvV w‖ < 1 + ρ₀})) ∧
      (∀ j l, Disjoint ((C_B l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r'_B l})
        (S.torusMap j '' {w : Euc4 | w ∈ W j ∧ ‖torusThickInvV w‖ < 1 + ρ₀})) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have htor_sub_th : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ S.toThickened.thickening :=
    fun j => by rintro _ ⟨w, hw, rfl⟩; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩)
  -- Step 1: Exclude inner cores `{‖p.1‖ ≤ r_A l}` and `{‖p.1‖ ≤ r_B l}` from `V_amb`.
  let K_in : Set M :=
    (⋃ l : Fin g, (C_A l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_A l}) ∪
    (⋃ l : Fin g, (C_B l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_B l})
  have hKin_cl : IsClosed K_in :=
    (isClosed_iUnion_of_finite fun l =>
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        (C_A l).disc.framing.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun l =>
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        (C_B l).disc.framing.continuous).isClosed)
  have htor_Kin : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb ∩ K_inᶜ := fun j y hy => by
    refine ⟨hVamb_tor j hy, ?_⟩
    rintro (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨l, p, hp, rfl⟩
      exact Set.disjoint_left.mp (hCA_disj l)
        ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp (hrA_lt l)), rfl⟩ (htor_sub_th j hy)
    · rcases mem_iUnion.mp hB with ⟨l, p, hp, rfl⟩
      exact Set.disjoint_left.mp (hCB_disj l)
        ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp (hrB_lt l)), rfl⟩ (htor_sub_th j hy)
  obtain ⟨W0, inv0, ρ_big, hρb_pos, hρb_16, hW0, hW0_pw, hcov0_th, hcov0_ph⟩ :=
    v2Asm_torus_pushOff_openEmb S (V_amb ∩ K_inᶜ) (hVamb_open.inter hKin_cl.isOpen_compl) htor_Kin
  -- Step 2: Exclude intermediate band `K_mid := ⋃ l, C_A l '' {r_A l ≤ ‖p.1‖ ≤ 1 - ρ_big / Λ_A l} ∪ ...`
  let K_mid : Set M :=
    (⋃ l : Fin g, (C_A l).disc.framing ''
      {p : StandardHandle | r_A l ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ 1 - ρ_big / Λ_A l}) ∪
    (⋃ l : Fin g, (C_B l).disc.framing ''
      {p : StandardHandle | r_B l ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ 1 - ρ_big / Λ_B l})
  have hKmid_cl : IsClosed K_mid :=
    (isClosed_iUnion_of_finite fun l =>
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact.image
          (C_A l).disc.framing.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun l =>
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact.image
          (C_B l).disc.framing.continuous).isClosed)
  have htor_Kmid : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ K_midᶜ := fun j y hy hM => by
    rcases hM with hA | hB
    · rcases mem_iUnion.mp hA with ⟨l, p, ⟨_, hp⟩, rfl⟩
      have hdiv : 0 < ρ_big / Λ_A l := div_pos hρb_pos (hΛA0 l)
      exact Set.disjoint_left.mp (hCA_disj l)
        ⟨p, mem_ball_zero_iff.mpr (by linarith only [hp, hdiv]), rfl⟩ (htor_sub_th j hy)
    · rcases mem_iUnion.mp hB with ⟨l, p, ⟨_, hp⟩, rfl⟩
      have hdiv : 0 < ρ_big / Λ_B l := div_pos hρb_pos (hΛB0 l)
      exact Set.disjoint_left.mp (hCB_disj l)
        ⟨p, mem_ball_zero_iff.mpr (by linarith only [hp, hdiv]), rfl⟩ (htor_sub_th j hy)
  let W : Fin g → Set Euc4 := fun j => W0 j ∩ S.torusMap j ⁻¹' K_midᶜ
  have hW_open : ∀ j, IsOpen (W j) := fun j =>
    ((S.contMDiffOn_torusMap j).continuousOn.mono (hW0 j).2.2.1).isOpen_inter_preimage
      (hW0 j).1 hKmid_cl.isOpen_compl
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hδ_ex : ∀ j : Fin g, ∃ δ > 0, Metric.thickening δ modelPuncturedTorus4D ⊆ W j := fun j =>
    htor_cpt.exists_thickening_subset_open (hW_open j) fun z hz =>
      ⟨(hW0 j).2.1 hz, htor_Kmid j ⟨z, hz, rfl⟩⟩
  choose δ_W hδW_pos hδW_sub using hδ_ex
  have hne_g : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
  let ρ_cov : ℝ := min ρ_big ((Finset.univ.image δ_W).min' (hne_g.image _))
  have hρc_pos : 0 < ρ_cov := lt_min hρb_pos (by
    rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδW_pos j)
  have hρc_le_b : ρ_cov ≤ ρ_big := min_le_left _ _
  have hthick_W : ∀ (j : Fin g) (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + ρ_cov → torusThickMap θ φ v ∈ W j := fun j θ φ v hθ hφ hp hv => by
    let v1 : Euc2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv1 : ‖v1‖ ≤ 1 := by
      dsimp only [v1]; split_ifs with h
      · exact h
      · push Not at h; have hp0 : 0 < ‖v‖ := lt_trans zero_lt_one h
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp0, inv_mul_cancel₀ hp0.ne']
    have hvd : ‖v - v1‖ ≤ ρ_cov := by
      dsimp only [v1]; split_ifs with h
      · rw [sub_self, norm_zero]; exact hρc_pos.le
      · push Not at h; have hp0 : 0 < ‖v‖ := lt_trans zero_lt_one h
        have hs : v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) := by
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp0.ne', one_smul]
        rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [h]),
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp0, inv_mul_cancel₀ hp0.ne', mul_one]
        linarith only [hv]
    apply hδW_sub j
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ φ v1,
      ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v1, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hp, trivial⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v1‖ ^ 2 := by
      unfold torusThickMap
      have h1 : (1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v1 0) • θ = ((1 / 4 : ℝ) * (v 0 - v1 0)) • θ := by
        rw [← sub_smul]; congr 1; ring
      have h2 : (1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v1 1) • φ = ((1 / 4 : ℝ) * (v 1 - v1 1)) • φ := by
        rw [← sub_smul]; congr 1; ring
      have hn : ‖euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ, (1 + (1 / 4 : ℝ) * v 1) • φ) -
          euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v1 0) • θ, (1 + (1 / 4 : ℝ) * v1 1) • φ)‖ ^ 2 =
          ‖(1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v1 0) • θ‖ ^ 2 +
          ‖(1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v1 1) • φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4]; ring
      rw [hn, h1, h2, norm_smul, norm_smul, hθ, hφ, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply]; ring
    have hδle : ρ_cov ≤ δ_W j :=
      (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hlt_sq : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ ^ 2 < δ_W j ^ 2 := by
      rw [hsq]; nlinarith only [hvd, hρc_pos, hδle, norm_nonneg (v - v1)]
    nlinarith only [hlt_sq, norm_nonneg (torusThickMap θ φ v - torusThickMap θ φ v1), hδW_pos j]
  have hcov_th_c : ∀ (j : Fin g) (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_cov → torusThickMap θ φ v ∈ W j := fun j θ φ v hθ hφ hθ0 ha hv => by
    apply hthick_W j θ φ v hθ hφ _ hv
    have h0 := v2Asm_theta0_le_neg_half hθ hθ0 ha
    have hsq : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [h0, sq_nonneg (θ 1)]
    nlinarith only [hsq, sq_nonneg ‖φ - torusBaseE0‖]
  have hcov_ph_c : ∀ (j : Fin g) (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_cov → torusThickMap θ φ v ∈ W j := fun j θ φ v hθ hφ hφ0 ha hv => by
    apply hthick_W j θ φ v hθ hφ _ hv
    have h0 := v2Asm_theta0_le_neg_half hφ hφ0 ha
    have hsq : (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [h0, sq_nonneg (φ 1)]
    nlinarith only [hsq, sq_nonneg ‖θ - torusBaseE0‖]
  let r'_A : Fin g → ℝ := fun j => max (r_A j) (1 - ρ_cov / (2 * Λ_A j))
  let r'_B : Fin g → ℝ := fun j => max (r_B j) (1 - ρ_cov / (2 * Λ_B j))
  have hr' : ∀ j, r_A j ≤ r'_A j ∧ r'_A j < 1 ∧ r_B j ≤ r'_B j ∧ r'_B j < 1 := fun j =>
    ⟨le_max_left _ _, max_lt (hrA_lt j) (by have := div_pos hρc_pos (mul_pos two_pos (hΛA0 j)); linarith only [this]),
     le_max_left _ _, max_lt (hrB_lt j) (by have := div_pos hρc_pos (mul_pos two_pos (hΛB0 j)); linarith only [this])⟩
  let bnd : Fin g → ℝ := fun j => min ((1 / 2) * Λ_A j * (1 - r'_A j)) ((1 / 2) * Λ_B j * (1 - r'_B j))
  let ρ₀ : ℝ := min (ρ_cov / 4) ((Finset.univ.image bnd).min' (hne_g.image _))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by
    rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    exact lt_min (mul_pos (mul_pos (by norm_num) (hΛA0 j)) (by linarith only [(hr' j).2.1]))
      (mul_pos (mul_pos (by norm_num) (hΛB0 j)) (by linarith only [(hr' j).2.2.2])))
  have hρ₀_le_c : ρ₀ ≤ ρ_cov := (min_le_left _ _).trans (by linarith only [hρc_pos])
  have hρ₀_col : ∀ j, ρ₀ ≤ (1 / 2) * Λ_A j * (1 - r'_A j) ∧ ρ₀ ≤ (1 / 2) * Λ_B j * (1 - r'_B j) := fun j => by
    have hm : ρ₀ ≤ bnd j :=
      (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    exact ⟨hm.trans (min_le_left _ _), hm.trans (min_le_right _ _)⟩
  refine ⟨W, inv0, r'_A, r'_B, ρ₀, hρ₀_pos, hρ₀_le_c.trans (hρc_le_b.trans hρb_16), hr', hρ₀_col,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hFW_eq : S.torusMap j '' W j = (S.torusMap j '' W0 j) ∩ K_midᶜ := by
      ext y; constructor
      · rintro ⟨z, ⟨hz0, hzm⟩, rfl⟩; exact ⟨⟨z, hz0, rfl⟩, hzm⟩
      · rintro ⟨⟨z, hz0, rfl⟩, hzm⟩; exact ⟨z, ⟨hz0, hzm⟩, rfl⟩
    exact ⟨hW_open j, fun z hz => ⟨(hW0 j).2.1 hz, htor_Kmid j ⟨z, hz, rfl⟩⟩,
      inter_subset_left.trans (hW0 j).2.2.1, inter_subset_left.trans (hW0 j).2.2.2.1,
      hFW_eq ▸ (hW0 j).2.2.2.2.1.inter hKmid_cl.isOpen_compl,
      (image_mono inter_subset_left).trans ((hW0 j).2.2.2.2.2.1.trans inter_subset_left),
      (hW0 j).2.2.2.2.2.2.1.mono (image_mono inter_subset_left),
      fun z hz => (hW0 j).2.2.2.2.2.2.2.1 z hz.1,
      fun y hy => (hW0 j).2.2.2.2.2.2.2.2.1 y (image_mono inter_subset_left hy),
      fun w hw => (hW0 j).2.2.2.2.2.2.2.2.2 w hw.1⟩
  · intro j₁ j₂ hne
    exact (hW0_pw hne).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  · intro j θ φ v hθ hφ hθ0 ha hv
    exact hcov_th_c j θ φ v hθ hφ hθ0 ha (by linarith only [hv, hρ₀_le_c])
  · intro j θ φ v hθ hφ hφ0 ha hv
    exact hcov_ph_c j θ φ v hθ hφ hφ0 ha (by linarith only [hv, hρ₀_le_c])
  · intro j u w hu_lo hu_hi hw
    have h1 : 1 - ρ_cov / (2 * Λ_A j) ≤ ‖u‖ := (le_max_right _ _).trans hu_lo
    have h2 : Λ_A j * (1 - ‖u‖) ≤ ρ_cov := by
      have : 1 - ‖u‖ ≤ ρ_cov / (2 * Λ_A j) := by linarith only [h1]
      have h3 := (le_div_iff₀ (mul_pos two_pos (hΛA0 j))).mp this
      linarith only [h3, hρc_pos]
    exact v2Asm_extBasis_mem_Wbig (hcov_th_c j) (hcov_ph_c j) false (hΛA0 j) (hΛA1 j)
      (le_trans (hrA_lo j) (le_trans (hr' j).1 hu_lo)) hu_hi hw h2
  · intro j u w hu_lo hu_hi hw
    have h1 : 1 - ρ_cov / (2 * Λ_B j) ≤ ‖u‖ := (le_max_right _ _).trans hu_lo
    have h2 : Λ_B j * (1 - ‖u‖) ≤ ρ_cov := by
      have : 1 - ‖u‖ ≤ ρ_cov / (2 * Λ_B j) := by linarith only [h1]
      have h3 := (le_div_iff₀ (mul_pos two_pos (hΛB0 j))).mp this
      linarith only [h3, hρc_pos]
    exact v2Asm_extBasis_mem_Wbig (hcov_th_c j) (hcov_ph_c j) true (hΛB0 j) (hΛB1 j)
      (le_trans (hrB_lo j) (le_trans (hr' j).2.2.1 hu_lo)) hu_hi hw h2
  · intro j l; rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨w, ⟨⟨hw0, hwm⟩, hwn⟩, hEq⟩
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ r_A l
    · exact ((hW0 j).2.2.2.2.2.1 ⟨w, hw0, hEq⟩).2 (Or.inl (mem_iUnion.mpr ⟨l, p, h1, rfl⟩))
    · push Not at h1
      by_cases h2 : ‖(p.1 : Euc2)‖ ≤ 1 - ρ_big / Λ_A l
      · exact hwm (hEq.symm ▸ Or.inl (mem_iUnion.mpr ⟨l, p, ⟨h1.le, h2⟩, rfl⟩))
      · push Not at h2
        rw [hCA_col l p h1.le] at hEq
        have hΛ_le : Λ_A l * (1 - ‖(p.1 : Euc2)‖) ≤ ρ_big := by
          have : 1 - ‖(p.1 : Euc2)‖ ≤ ρ_big / Λ_A l := by linarith only [h2]
          have h3 := (le_div_iff₀ (hΛA0 l)).mp this; linarith only [h3]
        set z := extBasisModel4D false (collarLinMap (Λ_A l) (handleToEuc4 p))
        have hzW0 : z ∈ W0 l := v2Asm_extBasis_mem_Wbig (hcov0_th l) (hcov0_ph l) false (hΛA0 l) (hΛA1 l)
          (le_trans (hrA_lo l) h1.le) (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2) hΛ_le
        by_cases hjl : j = l
        · subst hjl
          have hwz : w = z := by
            have := congrArg (inv0 j) hEq
            rwa [(hW0 j).2.2.2.2.2.2.2.1 w hw0, (hW0 j).2.2.2.2.2.2.2.1 z hzW0] at this
          have hb := v2Asm_extBasis_collar_bounds false (hΛA0 j) (hΛA1 j)
            (le_trans (hrA_lo j) h1.le) (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
          have hvn : ‖torusThickInvV z‖ = 1 + Λ_A j * (1 - ‖(p.1 : Euc2)‖) := hb.2.2.2.2.1
          rw [hwz, hvn] at hwn
          have hp_le : ‖(p.1 : Euc2)‖ ≤ r'_A j := hp
          have hge : Λ_A j * (1 - r'_A j) ≤ Λ_A j * (1 - ‖(p.1 : Euc2)‖) :=
            mul_le_mul_of_nonneg_left (by linarith only [hp_le]) (hΛA0 j).le
          linarith only [hwn, hge, (hρ₀_col j).1, hρ₀_pos]
        · exact Set.disjoint_left.mp (hW0_pw hjl) ⟨w, hw0, hEq⟩ ⟨z, hzW0, rfl⟩
  · intro j l; rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨w, ⟨⟨hw0, hwm⟩, hwn⟩, hEq⟩
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ r_B l
    · exact ((hW0 j).2.2.2.2.2.1 ⟨w, hw0, hEq⟩).2 (Or.inr (mem_iUnion.mpr ⟨l, p, h1, rfl⟩))
    · push Not at h1
      by_cases h2 : ‖(p.1 : Euc2)‖ ≤ 1 - ρ_big / Λ_B l
      · exact hwm (hEq.symm ▸ Or.inr (mem_iUnion.mpr ⟨l, p, ⟨h1.le, h2⟩, rfl⟩))
      · push Not at h2
        rw [hCB_col l p h1.le] at hEq
        have hΛ_le : Λ_B l * (1 - ‖(p.1 : Euc2)‖) ≤ ρ_big := by
          have : 1 - ‖(p.1 : Euc2)‖ ≤ ρ_big / Λ_B l := by linarith only [h2]
          have h3 := (le_div_iff₀ (hΛB0 l)).mp this; linarith only [h3]
        set z := extBasisModel4D true (collarLinMap (Λ_B l) (handleToEuc4 p))
        have hzW0 : z ∈ W0 l := v2Asm_extBasis_mem_Wbig (hcov0_th l) (hcov0_ph l) true (hΛB0 l) (hΛB1 l)
          (le_trans (hrB_lo l) h1.le) (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2) hΛ_le
        by_cases hjl : j = l
        · subst hjl
          have hwz : w = z := by
            have := congrArg (inv0 j) hEq
            rwa [(hW0 j).2.2.2.2.2.2.2.1 w hw0, (hW0 j).2.2.2.2.2.2.2.1 z hzW0] at this
          have hb := v2Asm_extBasis_collar_bounds true (hΛB0 j) (hΛB1 j)
            (le_trans (hrB_lo j) h1.le) (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
          have hvn : ‖torusThickInvV z‖ = 1 + Λ_B j * (1 - ‖(p.1 : Euc2)‖) := hb.2.2.2.2.1
          rw [hwz, hvn] at hwn
          have hp_le : ‖(p.1 : Euc2)‖ ≤ r'_B j := hp
          have hge : Λ_B j * (1 - r'_B j) ≤ Λ_B j * (1 - ‖(p.1 : Euc2)‖) :=
            mul_le_mul_of_nonneg_left (by linarith only [hp_le]) (hΛB0 j).le
          linarith only [hwn, hge, (hρ₀_col j).2, hρ₀_pos]
        · exact Set.disjoint_left.mp (hW0_pw hjl) ⟨w, hw0, hEq⟩ ⟨z, hzW0, rfl⟩

end CollarMatchedTorusEmb

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.v2AsmConcatArc_props
#print axioms Poincare4DModern.Core.v2Asm_thinNormal_into_open_along_arc
#print axioms Poincare4DModern.Core.v2Asm_thinNormal_range_into_open
#print axioms Poincare4DModern.Core.v2Asm_smoothCap_of_disc_openCore
#print axioms Poincare4DModern.Core.v2Asm_prep_caps_against_fixed
#print axioms Poincare4DModern.Core.v2Asm_torus_pushOff_openEmb_with_collar
