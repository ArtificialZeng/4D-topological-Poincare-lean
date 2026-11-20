import H1HandleReduceR21
import HLFMain

/-!
# Global strata-preserving collar buffer homotopy for a compact neat frontier (`I4CCollarHomotopy`)

Given any `X : Set (W U)` with `N : NeatFrontier U X` and `IsCompact (frontier X)`,
uses the proved compact level collar supplier `hcCompactLevelCollarsTarget_holds` to
construct an open collar neighborhood `U_buf` of `closure Xᶜ` and a global continuous
strata-preserving homotopy `H : C(unitInterval × W U, W U)` that:
- starts at `id` and fixes `closure Xᶜ` pointwise;
- preserves `X`, `U_buf`, and both boundary strata `V`, `V'`;
- retracts `U_buf` into `closure Xᶜ` (and `X ∩ U_buf` into `frontier X`) at `t = 1`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Continuous piecewise-linear shift equal to `-r` on `[0, δ/2]`, `r - δ` on `[δ/2, δ]`,
and `0` outside `(0, δ)`. -/
def collarShift (δ r : ℝ) : ℝ :=
  min 0 (max (-r) (r - δ))

lemma collarShift_continuous (δ : ℝ) : Continuous (collarShift δ) := by
  unfold collarShift
  fun_prop

lemma collarShift_nonpos (δ r : ℝ) : collarShift δ r ≤ 0 :=
  min_le_left _ _

lemma collarShift_eq_zero_of_nonpos {δ r : ℝ} (hr : r ≤ 0) : collarShift δ r = 0 := by
  unfold collarShift
  exact min_eq_left (le_trans (neg_nonneg.mpr hr) (le_max_left _ _))

lemma collarShift_eq_zero_of_ge {δ r : ℝ} (hr : δ ≤ r) : collarShift δ r = 0 := by
  unfold collarShift
  exact min_eq_left (le_trans (sub_nonneg.mpr hr) (le_max_right _ _))

lemma collarShift_eq_neg_of_mem {δ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ δ / 2) :
    collarShift δ r = -r := by
  unfold collarShift
  have h1 : r - δ ≤ -r := by linarith
  have h2 : -r ≤ 0 := by linarith
  rw [max_eq_left h1, min_eq_right h2]

lemma collarShift_ge_neg_half {δ r : ℝ} (hδ : 0 < δ) : -(δ / 2) ≤ collarShift δ r := by
  unfold collarShift
  refine le_min (by linarith) ?_
  by_cases h : r ≤ δ / 2
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans (by linarith) (le_max_right _ _)

lemma add_mul_collarShift_nonneg {δ r t : ℝ} (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ r + t * collarShift δ r := by
  have h1 : -r ≤ collarShift δ r := by
    unfold collarShift
    exact le_min (by linarith) (le_max_left _ _)
  have h2 : t * (-r) ≤ t * collarShift δ r := mul_le_mul_of_nonneg_left h1 ht0
  have h3 : -r ≤ t * (-r) := by nlinarith
  linarith

/-- Bundled collar buffer neighborhood and global strata-preserving retraction homotopy
around a compact neat frontier. -/
structure FrontierCollarBuffer (X : Set (W U)) where
  U_buf : Set (W U)
  isOpen_buf : IsOpen U_buf
  compl_subset_buf : closure Xᶜ ⊆ U_buf
  H : C(unitInterval × W U, W U)
  H_zero : ∀ w, H (0, w) = w
  H_fix_compl : ∀ t w, w ∈ closure Xᶜ → H (t, w) = w
  H_preserves_tail : ∀ t w, w ∈ X → H (t, w) ∈ X
  H_preserves_buf : ∀ t w, w ∈ U_buf → H (t, w) ∈ U_buf
  H_one_buf : ∀ w, w ∈ U_buf → H (1, w) ∈ closure Xᶜ
  H_one_tail_buf : ∀ w, w ∈ X ∩ U_buf → H (1, w) ∈ frontier X
  H_strata : ∀ t w (e : Side), H (t, w) ∈ sideSet U e ↔ w ∈ sideSet U e

/-- Unconditional construction of `FrontierCollarBuffer` for any compact neat frontier. -/
theorem exists_frontierCollarBuffer (X : Set (W U)) (N : NeatFrontier U X)
    (hfr : IsCompact (frontier X)) : Nonempty (FrontierCollarBuffer X) := by
  classical
  have hfr_eq : frontier X = {w | N.ρ w = N.c} := neat_frontier_eq N
  have hcl_eq : closure Xᶜ = {w | N.ρ w ≤ N.c} := neat_closure_compl_eq N
  obtain ⟨R₀, hR₀_open, hfr_R₀, η, hη, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N (frontier X) hfr (by rw [hfr_eq])
  have : LocallyCompactSpace (W U) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  obtain ⟨G, hG_open, hfr_G, hclG_R₀, hclG_comp⟩ :=
    exists_open_between_and_isCompact_closure hfr hR₀_open hfr_R₀
  have hdom_open : IsOpen (R₀ ×ˢ Ioo (-η) η) := hR₀_open.prod isOpen_Ioo
  have hcont_fflow : ContinuousOn C.fflow (R₀ ×ˢ Ioo (-η) η) := C.fflow_smooth.continuousOn
  let U_pre : Set (W U × ℝ) := (R₀ ×ˢ Ioo (-η) η) ∩ C.fflow ⁻¹' G
  have hUpre_open : IsOpen U_pre := hcont_fflow.isOpen_inter_preimage hdom_open hG_open
  have htube_sub : frontier X ×ˢ ({0} : Set ℝ) ⊆ U_pre := by
    rintro ⟨w, s⟩ ⟨hw, rfl⟩
    refine ⟨⟨hfr_R₀ hw, neg_lt_zero.mpr hη, hη⟩, ?_⟩
    change C.fflow (w, 0) ∈ G
    rw [C.fflow_zero w (hfr_R₀ hw)]
    exact hfr_G hw
  obtain ⟨R₁', J, hR₁'_open, hJ_open, hfr_R₁', h0_J, hRJ_sub⟩ :=
    generalized_tube_lemma hfr isCompact_singleton hUpre_open htube_sub
  let R₁ : Set (W U) := R₁' ∩ G
  have hR₁_open : IsOpen R₁ := hR₁'_open.inter hG_open
  have hfr_R₁ : frontier X ⊆ R₁ := fun w hw => ⟨hfr_R₁' hw, hfr_G hw⟩
  obtain ⟨δ₀, hδ₀_pos, hball_J⟩ := Metric.isOpen_iff.mp (hJ_open.inter isOpen_Ioo) 0
    ⟨h0_J rfl, neg_lt_zero.mpr hη, hη⟩
  have hband_level : closure G ∩ {w | N.ρ w = N.c} ⊆ R₁ := fun w hw => hfr_R₁ (hfr_eq.symm ▸ hw.2)
  obtain ⟨ε, hε_pos, hband⟩ :=
    hc_compact_level_band hclG_comp hR₁_open N.smooth.continuous hband_level
  let δ : ℝ := min (δ₀ / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hε_pos)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  let Scol : Set (W U) := closure G ∩ {w | N.c ≤ N.ρ w ∧ N.ρ w ≤ N.c + δ}
  have hScol_closed : IsClosed Scol :=
    isClosed_closure.inter
      ((isClosed_le continuous_const N.smooth.continuous).inter
        (isClosed_le N.smooth.continuous continuous_const))
  have hScol_R₁ : Scol ⊆ R₁ := by
    rintro w ⟨hwG, h1, h2⟩
    apply hband w hwG
    rw [abs_lt]
    constructor <;> linarith
  have hScol_G : Scol ⊆ G := fun w hw => (hScol_R₁ hw).2
  have hScol_R₀ : Scol ⊆ R₀ := fun w hw => hclG_R₀ (subset_closure (hScol_G hw))
  have hs_mem_J : ∀ (t : unitInterval) (w : W U),
      (t : ℝ) * collarShift δ (N.ρ w - N.c) ∈ J ∩ Ioo (-η) η := by
    intro t w
    apply hball_J
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hge : -(δ / 2) ≤ collarShift δ (N.ρ w - N.c) := collarShift_ge_neg_half hδ_pos
    have hle : collarShift δ (N.ρ w - N.c) ≤ 0 := collarShift_nonpos δ _
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    constructor <;> nlinarith
  have hfflow_mem_G : ∀ (t : unitInterval) (w : W U), w ∈ Scol →
      C.fflow (w, (t : ℝ) * collarShift δ (N.ρ w - N.c)) ∈ G := by
    intro t w hw
    exact (hRJ_sub ⟨(hScol_R₁ hw).1, (hs_mem_J t w).1⟩).2
  have hbdry_zero : ∀ w ∈ Scol, w ∉ interior Scol → collarShift δ (N.ρ w - N.c) = 0 := by
    intro w hw hni
    rcases eq_or_lt_of_le hw.2.1 with h1 | h1
    · exact collarShift_eq_zero_of_nonpos (by linarith)
    · rcases eq_or_lt_of_le hw.2.2 with h2 | h2
      · exact collarShift_eq_zero_of_ge (by linarith)
      · exfalso
        apply hni
        let O_w : Set (W U) := G ∩ ({w' | N.c < N.ρ w'} ∩ {w' | N.ρ w' < N.c + δ})
        have hOw_open : IsOpen O_w :=
          hG_open.inter ((isOpen_lt continuous_const N.smooth.continuous).inter
            (isOpen_lt N.smooth.continuous continuous_const))
        have hOw_sub : O_w ⊆ Scol := fun w' hw' =>
          ⟨subset_closure hw'.1, le_of_lt hw'.2.1, le_of_lt hw'.2.2⟩
        exact interior_maximal hOw_sub hOw_open ⟨hScol_G hw, h1, h2⟩
  let Hfun : unitInterval × W U → W U := fun q =>
    if q.2 ∈ Scol then C.fflow (q.2, (q.1 : ℝ) * collarShift δ (N.ρ q.2 - N.c)) else q.2
  have hH_cont : Continuous Hfun := by
    let F₁ : Set (unitInterval × W U) := univ ×ˢ Scol
    let F₂ : Set (unitInterval × W U) := univ ×ˢ (interior Scol)ᶜ
    have hF₁ : IsClosed F₁ := isClosed_univ.prod hScol_closed
    have hF₂ : IsClosed F₂ := isClosed_univ.prod isOpen_interior.isClosed_compl
    have hcov : F₁ ∪ F₂ = univ := by
      ext ⟨t, w⟩
      simp only [F₁, F₂, mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
      by_cases h : w ∈ interior Scol
      · exact Or.inl (interior_subset h)
      · exact Or.inr h
    have hc₁ : ContinuousOn Hfun F₁ := by
      let g : unitInterval × W U → W U × ℝ :=
        fun q => (q.2, (q.1 : ℝ) * collarShift δ (N.ρ q.2 - N.c))
      have hg_cont : Continuous g :=
        continuous_snd.prodMk
          ((continuous_subtype_val.comp continuous_fst).mul
            ((collarShift_continuous δ).comp
              ((N.smooth.continuous.comp continuous_snd).sub continuous_const)))
      have hg_maps : MapsTo g F₁ (R₀ ×ˢ Ioo (-η) η) := fun q hq =>
        ⟨hScol_R₀ hq.2, (hs_mem_J q.1 q.2).2⟩
      exact (hcont_fflow.comp hg_cont.continuousOn hg_maps).congr (fun q hq => by
        simp [Hfun, hq.2, g])
    have hc₂ : ContinuousOn Hfun F₂ := by
      refine continuous_snd.continuousOn.congr fun q hq => ?_
      dsimp [Hfun]
      split_ifs with hs
      · rw [hbdry_zero q.2 hs hq.2, mul_zero, C.fflow_zero q.2 (hScol_R₀ hs)]
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hc₁.union_of_isClosed hc₂ hF₁ hF₂
  let U_buf : Set (W U) := {w | N.ρ w < N.c} ∪ (G ∩ {w | N.ρ w < N.c + δ / 2})
  have hUbuf_open : IsOpen U_buf :=
    (isOpen_lt N.smooth.continuous continuous_const).union
      (hG_open.inter (isOpen_lt N.smooth.continuous continuous_const))
  refine ⟨{
    U_buf := U_buf
    isOpen_buf := hUbuf_open
    compl_subset_buf := ?_
    H := ⟨Hfun, hH_cont⟩
    H_zero := ?_
    H_fix_compl := ?_
    H_preserves_tail := ?_
    H_preserves_buf := ?_
    H_one_buf := ?_
    H_one_tail_buf := ?_
    H_strata := ?_ }⟩
  · intro w hw
    rw [hcl_eq] at hw
    change N.ρ w ≤ N.c at hw
    rcases lt_or_eq_of_le hw with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨hfr_G (hfr_eq.symm ▸ heq), by change N.ρ w < N.c + δ / 2; linarith⟩
  · intro w
    dsimp [Hfun]
    split_ifs with hs
    · simp [C.fflow_zero w (hScol_R₀ hs)]
    · rfl
  · intro t w hw
    rw [hcl_eq] at hw
    change N.ρ w ≤ N.c at hw
    dsimp [Hfun]
    split_ifs with hs
    · rw [collarShift_eq_zero_of_nonpos (by linarith), mul_zero, C.fflow_zero w (hScol_R₀ hs)]
    · rfl
  · intro t w hw
    rw [N.eq] at hw ⊢
    change N.c ≤ N.ρ w at hw
    dsimp [Hfun]
    split_ifs with hs
    · change N.c ≤ N.ρ (C.fflow (w, (t : ℝ) * collarShift δ (N.ρ w - N.c)))
      rw [C.fflow_level w (hScol_R₀ hs) _ (hs_mem_J t w).2]
      have hnn := add_mul_collarShift_nonneg (δ := δ) (sub_nonneg.mpr hw) t.property.1 t.property.2
      linarith
    · exact hw
  · intro t w hw
    dsimp [Hfun]
    split_ifs with hs
    · refine Or.inr ⟨hfflow_mem_G t w hs, ?_⟩
      change N.ρ (C.fflow (w, (t : ℝ) * collarShift δ (N.ρ w - N.c))) < N.c + δ / 2
      rw [C.fflow_level w (hScol_R₀ hs) _ (hs_mem_J t w).2]
      have hnp : (t : ℝ) * collarShift δ (N.ρ w - N.c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos t.property.1 (collarShift_nonpos δ _)
      rcases hw with hlt | ⟨-, hlt⟩
      · change N.ρ w < N.c at hlt
        exfalso; exact not_lt_of_ge hs.2.1 hlt
      · change N.ρ w < N.c + δ / 2 at hlt
        linarith
    · exact hw
  · intro w hw
    rw [hcl_eq]
    dsimp [Hfun]
    rcases hw with hlt | ⟨hwG, hlt⟩
    · change N.ρ w < N.c at hlt
      have hns : w ∉ Scol := fun hs => not_lt_of_ge hs.2.1 hlt
      rw [ite_eq_right hns]
      exact le_of_lt hlt
    · change N.ρ w < N.c + δ / 2 at hlt
      by_cases hle : N.ρ w ≤ N.c
      · split_ifs with hs
        · rw [collarShift_eq_zero_of_nonpos (by linarith), mul_zero, C.fflow_zero w (hScol_R₀ hs)]
          exact hle
        · exact hle
      · have hgt : N.c < N.ρ w := lt_of_not_ge hle
        have hs : w ∈ Scol := ⟨subset_closure hwG, le_of_lt hgt, by linarith⟩
        rw [ite_eq_left hs]
        change N.ρ (C.fflow (w, ((1 : unitInterval) : ℝ) * collarShift δ (N.ρ w - N.c))) ≤ N.c
        have h1coe : ((1 : unitInterval) : ℝ) = 1 := rfl
        rw [C.fflow_level w (hScol_R₀ hs) _ (hs_mem_J 1 w).2, h1coe, one_mul,
          collarShift_eq_neg_of_mem (by linarith) (by linarith)]
        linarith
  · intro w ⟨hwX, hwbuf⟩
    rw [N.eq] at hwX
    change N.c ≤ N.ρ w at hwX
    rw [hfr_eq]
    dsimp [Hfun]
    rcases hwbuf with hlt | ⟨hwG, hlt⟩
    · change N.ρ w < N.c at hlt
      exfalso; exact not_lt_of_ge hwX hlt
    · change N.ρ w < N.c + δ / 2 at hlt
      have hs : w ∈ Scol := ⟨subset_closure hwG, hwX, by linarith⟩
      rw [ite_eq_left hs]
      change N.ρ (C.fflow (w, ((1 : unitInterval) : ℝ) * collarShift δ (N.ρ w - N.c))) = N.c
      have h1coe : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [C.fflow_level w (hScol_R₀ hs) _ (hs_mem_J 1 w).2, h1coe, one_mul,
        collarShift_eq_neg_of_mem (by linarith) (by linarith)]
      linarith
  · intro t w e
    dsimp [Hfun]
    split_ifs with hs
    · exact C.fflow_strata w (hScol_R₀ hs) _ (hs_mem_J t w).2 e
    · rfl

end Poincare4D.H1.Handle.I4C
