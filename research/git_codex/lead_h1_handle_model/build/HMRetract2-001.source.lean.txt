import HMRoot

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.HM

def cocoreRadius {k : ℕ} (w : MS k) : ℝ := Real.sqrt (radialRoot (‖w.2‖^2))
def cocoreFactor {k : ℕ} (w : MS k) : ℝ := cocoreRadius w / ‖w.1‖
def cocoreEndX {k : ℕ} (w : MS k) : Disk k := cocoreFactor w • w.1

theorem cocore_radius_le {p : Placement} {k : ℕ} (w : modelTrace p k) :
    cocoreRadius (w : MS k) ≤ ‖(w : MS k).1‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  apply (radialRoot_le_iff _ _).mpr
  exact w.property.2.1

theorem cocore_factor_bounds {p : Placement} {k : ℕ} (w : modelTrace p k) :
    0 ≤ cocoreFactor (w : MS k) ∧ cocoreFactor (w : MS k) ≤ 1 := by
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  by_cases hx : (w : MS k).1 = 0
  · simp [cocoreFactor, hx]
  · exact (div_le_one (norm_pos_iff.mpr hx)).mpr (cocore_radius_le w)

theorem cocore_factor_mul_norm {p : Placement} {k : ℕ} (w : modelTrace p k) :
    cocoreFactor (w : MS k) * ‖(w : MS k).1‖ = cocoreRadius (w : MS k) := by
  by_cases hx : (w : MS k).1 = 0
  · have hr := cocore_radius_le w
    have hr0 : cocoreRadius (w : MS k) ≤ 0 := by simpa [hx] using hr
    have he : cocoreRadius (w : MS k) = 0 := le_antisymm hr0 (Real.sqrt_nonneg _)
    simp [cocoreFactor, hx, he]
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)

theorem norm_cocoreEndX {p : Placement} {k : ℕ} (w : modelTrace p k) :
    ‖cocoreEndX (w : MS k)‖ = cocoreRadius (w : MS k) := by
  rw [cocoreEndX, norm_smul, Real.norm_eq_abs, abs_of_nonneg (cocore_factor_bounds w).1]
  exact cocore_factor_mul_norm w

theorem continuous_cocoreEndX (p : Placement) (k : ℕ) :
    Continuous (fun w : modelTrace p k => cocoreEndX (w : MS k)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hx : (w : MS k).1 = 0
  · have he : cocoreEndX (w : MS k) = 0 := by simp [cocoreEndX, hx]
    rw [ContinuousAt, he]
    apply squeeze_zero_norm (fun v => (norm_cocoreEndX v).le.trans (cocore_radius_le v))
    have hc : Continuous (fun v : modelTrace p k => ‖(v : MS k).1‖) := by fun_prop
    simpa [hx] using hc.continuousAt.tendsto (x := w)
  · have hc : ContinuousAt (fun v : modelTrace p k =>
        cocoreRadius (v : MS k) / ‖(v : MS k).1‖) w := by
      apply ContinuousAt.div
      · exact (radialRoot_continuous.comp (by fun_prop)).sqrt.continuousAt
      · fun_prop
      · exact norm_ne_zero_iff.mpr hx
    have hxcont : ContinuousAt (fun v : modelTrace p k => (v : MS k).1) w := by fun_prop
    exact hc.smul hxcont

def cocoreH {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) : MS k :=
  ((1-(t : ℝ)) • (w : MS k).1 + (t : ℝ) • cocoreEndX (w : MS k), (w : MS k).2)

theorem cocoreH_eq {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    cocoreH t w = ((1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k)) • (w : MS k).1, (w : MS k).2) := by
  simp only [cocoreH, cocoreEndX]
  rw [← mul_smul, ← add_smul]

theorem cocoreH_bounds {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    cocoreRadius (w : MS k) ≤ ‖(cocoreH t w).1‖ ∧
      ‖(cocoreH t w).1‖ ≤ ‖(w : MS k).1‖ := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hf := cocore_factor_bounds w
  have hn := norm_nonneg (w : MS k).1
  have hs : 0 ≤ 1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k) := by nlinarith
  have hl : cocoreFactor (w : MS k) ≤ 1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k) := by nlinarith
  have hu : 1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k) ≤ 1 := by nlinarith
  rw [cocoreH_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  constructor
  · rw [← cocore_factor_mul_norm w]
    exact mul_le_mul_of_nonneg_right hl hn
  · nlinarith

theorem cocoreH_domain {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    cocoreH t w ∈ modelDomain p k := by
  have hd := w.property.1.1
  have hs : 0 ≤ 1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k) := by
    have ht0 := t.property.1
    have ht1 := t.property.2
    have := cocore_factor_bounds w
    nlinarith
  rw [cocoreH_eq]
  cases p with
  | interior => trivial
  | half s => exact hd
  | mixed s =>
    change 0 ≤ fc ((1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k)) • (w : MS k).1)
    rw [fc_smul]
    exact mul_nonneg hs hd

theorem cocoreH_trace {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k) :
    cocoreH t w ∈ modelTrace p k := by
  have hb := cocoreH_bounds t w
  have hn := norm_nonneg (w : MS k).1
  have hn' := norm_nonneg (cocoreH t w).1
  have hsq : ‖(cocoreH t w).1‖ ^ 2 ≤ ‖(w : MS k).1‖ ^ 2 := by nlinarith
  have hz : (cocoreH t w).2 = (w : MS k).2 := rfl
  refine ⟨⟨cocoreH_domain t w, hb.2.trans w.property.1.2.1, w.property.1.2.2⟩, ?_, ?_⟩
  · change 0 ≤ radialMu (‖(cocoreH t w).1‖^2) (‖(w : MS k).2‖^2)
    apply (radialRoot_le_iff _ _).mp
    have hr : radialRoot (‖(w : MS k).2‖^2) ≤ cocoreRadius (w : MS k)^2 := by
      dsimp [cocoreRadius]
      rw [Real.sq_sqrt']
      exact le_max_left _ _
    have hr0 : 0 ≤ cocoreRadius (w : MS k) := Real.sqrt_nonneg _
    nlinarith [hb.1]
  · have hm := w.property.2.2
    dsimp [mu0] at hm ⊢
    rw [hz]
    linarith

theorem cocoreH_end {p : Placement} {k : ℕ} (w : modelTrace p k) :
    cocoreH 1 w ∈ (modelTrace p k ∩ {w | mu1 w = 0}) ∪ modelCocore p k := by
  by_cases hr : radialRoot (‖(w : MS k).2‖^2) ≤ 0
  · apply Or.inr
    refine ⟨cocoreH_domain 1 w, ?_, (cocoreH_trace 1 w).2.1⟩
    simp [cocoreH, cocoreEndX, cocoreFactor, cocoreRadius, Real.sqrt_eq_zero_of_nonpos hr]
  · apply Or.inl
    refine ⟨cocoreH_trace 1 w, ?_⟩
    have hs : 0 ≤ radialRoot (‖(w : MS k).2‖^2) := le_of_lt (lt_of_not_ge hr)
    have he : (cocoreH (1 : unitInterval) w).1 = cocoreEndX (w : MS k) := by simp [cocoreH]
    change radialMu (‖(cocoreH 1 w).1‖^2) (‖(w : MS k).2‖^2) = 0
    rw [he, norm_cocoreEndX, cocoreRadius, Real.sq_sqrt hs, radialRoot_eq]

theorem cocoreEndX_fixed {p : Placement} {k : ℕ} (w : modelTrace p k)
    (hw : (w : MS k) ∈ (modelTrace p k ∩ {w | mu1 w = 0}) ∪ modelCocore p k) :
    cocoreEndX (w : MS k) = (w : MS k).1 := by
  rcases hw with hw | hw
  · have hm : radialMu (‖(w : MS k).1‖^2) (‖(w : MS k).2‖^2) = 0 := hw.2
    have hr : cocoreRadius (w : MS k) = ‖(w : MS k).1‖ := by
      dsimp [cocoreRadius]
      rw [(radialRoot_eq_iff _ _).mpr hm]
      exact Real.sqrt_sq (norm_nonneg _)
    by_cases hx : (w : MS k).1 = 0
    · simp [cocoreEndX, hx]
    · simp [cocoreEndX, cocoreFactor, hr, norm_ne_zero_iff.mpr hx]
  · have hx := hw.2.1
    simp [cocoreEndX, hx]

theorem cocoreH_fixed {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k)
    (hw : (w : MS k) ∈ (modelTrace p k ∩ {w | mu1 w = 0}) ∪ modelCocore p k) :
    cocoreH t w = (w : MS k) := by
  rw [cocoreH, cocoreEndX_fixed w hw, ← add_smul]
  simp

theorem cocoreH_face {p : Placement} {k : ℕ} (t : unitInterval) (w : modelTrace p k)
    (hw : (w : MS k) ∈ modelFace p k) : cocoreH t w ∈ modelFace p k := by
  rw [cocoreH_eq]
  cases p with
  | interior => exact hw.elim
  | half s => exact hw
  | mixed s =>
    change fc ((1-(t : ℝ)+(t : ℝ)*cocoreFactor (w : MS k)) • (w : MS k).1) = 0
    rw [fc_smul, show fc (w : MS k).1 = 0 from hw, mul_zero]

theorem modelRetract_cocore (p : Placement) (k : ℕ) :
    ModelRetract (modelFace p k) (modelTrace p k)
      ((modelTrace p k ∩ {w | mu1 w = 0}) ∪ modelCocore p k) := by
  refine ⟨union_subset (inter_subset_left) (cocore_subset_trace p k), ?_⟩
  let H : C(unitInterval × modelTrace p k, MS k) :=
    ⟨fun v => cocoreH v.1 v.2, by
      apply Continuous.prodMk
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((continuous_cocoreEndX p k).comp continuous_snd))
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩
  refine ⟨H, ?_, (fun t w => cocoreH_trace t w), cocoreH_end,
    (fun t w hw => cocoreH_fixed t w hw), (fun t w hw => cocoreH_face t w hw)⟩
  intro w
  change cocoreH 0 w = (w : MS k)
  simp [cocoreH]

/-- Exact frozen HA2a, with no new hypotheses. -/
theorem modelRetractTarget_holds : modelRetractTarget := by
  intro p k _ _
  exact ⟨modelRetract_core p k, modelRetract_cocore p k⟩

end Poincare4D.H1.Handle.HM
