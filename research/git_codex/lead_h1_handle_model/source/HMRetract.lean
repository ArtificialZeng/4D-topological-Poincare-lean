import H1HandleTargetR2

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.HM

theorem beta_nonneg (s : ℝ) : 0 ≤ beta s := Real.smoothTransition.nonneg _
theorem beta_le_one (s : ℝ) : beta s ≤ 1 := Real.smoothTransition.le_one _
theorem beta_antitone : Antitone beta := by
  intro s t h
  apply Real.smoothTransition.monotone
  linarith

theorem beta_eq_one {s : ℝ} (hs : s ≤ 1) : beta s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem core_subset_trace (p : Placement) (k : ℕ) : modelCore p k ⊆ modelTrace p k := by
  rintro ⟨x,z⟩ ⟨hd,hz,hx⟩
  change z = 0 at hz
  subst z
  have ha : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hb := beta_eq_one ha
  refine ⟨⟨hd, ?_⟩, ?_, ?_⟩
  · simpa using (show ‖x‖ ≤ 40 ∧ (0 : ℝ) ≤ 40 by constructor <;> linarith)
  · simp only [mu1, mu0, norm_zero, zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero, hb]
    nlinarith [sq_nonneg ‖x‖]
  · simpa [mu0] using (show ‖x‖ ^ 2 - 1 ≤ 0 by linarith)

theorem cocore_subset_trace (p : Placement) (k : ℕ) : modelCocore p k ⊆ modelTrace p k := by
  rintro ⟨x,z⟩ ⟨hd,hx,hm⟩
  change x = 0 at hx
  subst x
  have hb := beta_le_one (2 * ‖z‖ ^ 2)
  have hz : ‖z‖ ≤ 1 := by
    simp only [mu1, mu0, norm_zero, zero_pow (by omega : 2 ≠ 0), zero_sub,
      zero_add] at hm
    nlinarith [norm_nonneg z]
  refine ⟨⟨hd, ?_⟩, hm, ?_⟩
  · simpa using (show (0 : ℝ) ≤ 40 ∧ ‖z‖ ≤ 40 by constructor <;> linarith)
  · simp only [mu0, norm_zero, zero_pow (by omega : 2 ≠ 0), zero_sub]
    nlinarith [sq_nonneg ‖z‖]

def coreRadius {k : ℕ} (w : MS k) : ℝ := Real.sqrt (‖w.1‖ ^ 2 - 1)
def coreFactor {k : ℕ} (w : MS k) : ℝ := coreRadius w / ‖w.2‖
def coreEndZ {k : ℕ} (w : MS k) : Disk (5-k) := coreFactor w • w.2

theorem radius_le {p : Placement} {k : ℕ} (w : modelTrace p k) :
    coreRadius (w : MS k) ≤ ‖(w : MS k).2‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  have h := w.property.2.2
  change ‖(w : MS k).1‖ ^ 2 - ‖(w : MS k).2‖ ^ 2 - 1 ≤ 0 at h
  linarith

theorem factor_bounds {p : Placement} {k : ℕ} (w : modelTrace p k) :
    0 ≤ coreFactor (w : MS k) ∧ coreFactor (w : MS k) ≤ 1 := by
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  by_cases hz : (w : MS k).2 = 0
  · simp [coreFactor, hz]
  · exact (div_le_one (norm_pos_iff.mpr hz)).mpr (radius_le w)

theorem factor_mul_norm {p : Placement} {k : ℕ} (w : modelTrace p k) :
    coreFactor (w : MS k) * ‖(w : MS k).2‖ = coreRadius (w : MS k) := by
  by_cases hz : (w : MS k).2 = 0
  · have hr := radius_le w
    have he : coreRadius (w : MS k) = 0 := by
      have hr0 : coreRadius (w : MS k) ≤ 0 := by simpa [hz] using hr
      exact le_antisymm hr0 (Real.sqrt_nonneg _)
    simp [coreFactor, hz, he]
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)

theorem norm_coreEndZ {p : Placement} {k : ℕ} (w : modelTrace p k) :
    ‖coreEndZ (w : MS k)‖ = coreRadius (w : MS k) := by
  rw [coreEndZ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (factor_bounds w).1]
  exact factor_mul_norm w

theorem continuous_coreEndZ (p : Placement) (k : ℕ) :
    Continuous (fun w : modelTrace p k => coreEndZ (w : MS k)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hz : (w : MS k).2 = 0
  · have he : coreEndZ (w : MS k) = 0 := by simp [coreEndZ, hz]
    rw [ContinuousAt, he]
    apply squeeze_zero_norm (fun v => (norm_coreEndZ v).le.trans (radius_le v))
    have hc : Continuous (fun v : modelTrace p k => ‖(v : MS k).2‖) := by fun_prop
    simpa [hz] using hc.continuousAt.tendsto (x := w)
  · have hc : ContinuousAt (fun v : modelTrace p k =>
        coreRadius (v : MS k) / ‖(v : MS k).2‖) w := by
      apply ContinuousAt.div
      · dsimp [coreRadius]
        fun_prop
      · fun_prop
      · exact norm_ne_zero_iff.mpr hz
    have hzcont : ContinuousAt (fun v : modelTrace p k => (v : MS k).2) w := by fun_prop
    exact hc.smul hzcont

def coreH {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) : MS k :=
  ((w : MS k).1, (1-(t : ℝ)) • (w : MS k).2 + (t : ℝ) • coreEndZ (w : MS k))

theorem coreH_eq {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    coreH t w = ((w : MS k).1, (1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k)) • (w : MS k).2) := by
  simp only [coreH, coreEndZ]
  rw [← mul_smul, ← add_smul]

theorem coreH_bounds {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    coreRadius (w : MS k) ≤ ‖(coreH t w).2‖ ∧
      ‖(coreH t w).2‖ ≤ ‖(w : MS k).2‖ := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hf := factor_bounds w
  have hn := norm_nonneg (w : MS k).2
  have hs : 0 ≤ 1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k) := by nlinarith
  have hl : coreFactor (w : MS k) ≤ 1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k) := by nlinarith
  have hu : 1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k) ≤ 1 := by nlinarith
  rw [coreH_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  constructor
  · rw [← factor_mul_norm w]
    exact mul_le_mul_of_nonneg_right hl hn
  · nlinarith

theorem fc_smul {k : ℕ} (a : ℝ) (v : Disk k) : fc (a • v) = a * fc v := by
  by_cases hk : 0 < k <;> simp [fc, hk]

theorem coreH_domain {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    coreH t w ∈ modelDomain p k := by
  have hd := w.property.1.1
  have hs : 0 ≤ 1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k) := by
    have ht0 := t.property.1
    have ht1 := t.property.2
    have := factor_bounds w
    nlinarith
  rw [coreH_eq]
  cases p with
  | interior => trivial
  | half s =>
    change 0 ≤ fc ((1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k)) • (w : MS k).2)
    rw [fc_smul]
    exact mul_nonneg hs hd
  | mixed s => exact hd

theorem coreH_trace {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    coreH t w ∈ modelTrace p k := by
  have hb := coreH_bounds t w
  have hn := norm_nonneg (w : MS k).2
  have hn' := norm_nonneg (coreH t w).2
  have hsq : ‖(coreH t w).2‖ ^ 2 ≤ ‖(w : MS k).2‖ ^ 2 := by nlinarith
  have hf : (coreH t w).1 = (w : MS k).1 := rfl
  have hbeta := beta_antitone (show ‖(coreH t w).1‖ ^ 2 + 2*‖(coreH t w).2‖ ^ 2 ≤
      ‖(w : MS k).1‖ ^ 2 + 2*‖(w : MS k).2‖ ^ 2 by rw [hf]; linarith)
  rw [hf] at hbeta
  refine ⟨⟨coreH_domain t w, w.property.1.2.1, hb.2.trans w.property.1.2.2⟩, ?_, ?_⟩
  · have hm := w.property.2.1
    dsimp [mu1, mu0] at hm ⊢
    rw [hf]
    linarith
  · have hr : ‖(w : MS k).1‖ ^ 2 - 1 ≤ coreRadius (w : MS k) ^ 2 := by
      dsimp [coreRadius]
      rw [Real.sq_sqrt']
      exact le_max_left _ _
    dsimp [mu0]
    rw [hf]
    have := Real.sqrt_nonneg (‖(w : MS k).1‖ ^ 2 - 1)
    change 0 ≤ coreRadius (w : MS k) at this
    nlinarith [hb.1]


theorem coreH_end {p : Placement} {k : ℕ} (w : modelTrace p k) :
    coreH 1 w ∈ (modelTrace p k ∩ {w | mu0 w = 0}) ∪ modelCore p k := by
  by_cases hx : ‖(w : MS k).1‖ ≤ 1
  · apply Or.inr
    refine ⟨coreH_domain 1 w, ?_, hx⟩
    have hs : ‖(w : MS k).1‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg (w : MS k).1]
    simp [coreH, coreEndZ, coreFactor, coreRadius, Real.sqrt_eq_zero_of_nonpos hs]
  · apply Or.inl
    refine ⟨coreH_trace 1 w, ?_⟩
    have hs : 0 ≤ ‖(w : MS k).1‖ ^ 2 - 1 := by
      have := norm_nonneg (w : MS k).1
      nlinarith
    have he : (coreH (1 : unitInterval) w).2 = coreEndZ (w : MS k) := by simp [coreH]
    change ‖(w : MS k).1‖ ^ 2 - ‖(coreH 1 w).2‖ ^ 2 - 1 = 0
    rw [he, norm_coreEndZ, coreRadius, Real.sq_sqrt hs]
    ring

theorem coreEndZ_fixed {p : Placement} {k : ℕ} (w : modelTrace p k)
    (hw : (w : MS k) ∈ (modelTrace p k ∩ {w | mu0 w = 0}) ∪ modelCore p k) :
    coreEndZ (w : MS k) = (w : MS k).2 := by
  rcases hw with hw | hw
  · have hm := hw.2
    change ‖(w : MS k).1‖ ^ 2 - ‖(w : MS k).2‖ ^ 2 - 1 = 0 at hm
    have hr : coreRadius (w : MS k) = ‖(w : MS k).2‖ := by
      dsimp [coreRadius]
      rw [show ‖(w : MS k).1‖ ^ 2 - 1 = ‖(w : MS k).2‖ ^ 2 by linarith]
      exact Real.sqrt_sq (norm_nonneg _)
    by_cases hz : (w : MS k).2 = 0
    · simp [coreEndZ, hz]
    · simp [coreEndZ, coreFactor, hr, norm_ne_zero_iff.mpr hz]
  · have hz := hw.2.1
    simp [coreEndZ, hz]

theorem coreH_fixed {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k)
    (hw : (w : MS k) ∈ (modelTrace p k ∩ {w | mu0 w = 0}) ∪ modelCore p k) :
    coreH t w = (w : MS k) := by
  rw [coreH, coreEndZ_fixed w hw, ← add_smul]
  simp

theorem coreH_face {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k)
    (hw : (w : MS k) ∈ modelFace p k) : coreH t w ∈ modelFace p k := by
  rw [coreH_eq]
  cases p with
  | interior => exact hw.elim
  | half s =>
    change fc ((1-(t : ℝ)+(t : ℝ)*coreFactor (w : MS k)) • (w : MS k).2) = 0
    rw [fc_smul, show fc (w : MS k).2 = 0 from hw, mul_zero]
  | mixed s => exact hw

/-- The entire first (old-frontier/core) half of frozen HA2a, for every dimension and placement. -/
theorem modelRetract_core (p : Placement) (k : ℕ) :
    ModelRetract (modelFace p k) (modelTrace p k)
      ((modelTrace p k ∩ {w | mu0 w = 0}) ∪ modelCore p k) := by
  refine ⟨union_subset (inter_subset_left) (core_subset_trace p k), ?_⟩
  let H : C(unitInterval × modelTrace p k, MS k) :=
    ⟨fun v => coreH v.1 v.2, by
      apply Continuous.prodMk
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((continuous_coreEndZ p k).comp continuous_snd))⟩
  refine ⟨H, ?_, (fun t w => coreH_trace t w), coreH_end,
    (fun t w hw => coreH_fixed t w hw), (fun t w hw => coreH_face t w hw)⟩
  intro w
  change coreH 0 w = (w : MS k)
  simp [coreH]

end Poincare4D.H1.Handle.HM
