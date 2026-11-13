import HNFCMap

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.H1.Handle.HNFC

def height {n : ℕ} (z : Disk n) : ℝ := Real.sqrt (1 + ‖z‖^2)

theorem height_pos {n : ℕ} (z : Disk n) : 0 < height z := by
  apply Real.sqrt_pos.mpr
  positivity

theorem height_sq {n : ℕ} (z : Disk n) : height z ^ 2 = 1 + ‖z‖^2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_height {n : ℕ} (z : Disk n) : 1 ≤ height z := by
  have := height_sq z
  have := (height_pos z).le
  nlinarith [sq_nonneg ‖z‖]

@[simp] theorem height_zero {n : ℕ} : height (0 : Disk n) = 1 := by simp [height]

theorem height_smooth (n : ℕ) : ContDiff ℝ ∞ (height (n := n)) := by
  exact (contDiff_const.add ((contDiff_id (E := Disk n)).norm_sq ℝ)).sqrt (fun _ => by positivity)

def transverse (b : ℝ) : ℝ := b / (41 * (1+b))

theorem transverse_pos {b : ℝ} (hb : 0 < b) : 0 < transverse b := by
  unfold transverse
  positivity

theorem transverse_bound {b : ℝ} (hb : 0 < b) : transverse b * 40 < b := by
  unfold transverse
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 41*(1+b))]
  nlinarith

theorem transverse_lt_one {b : ℝ} (hb : 0 < b) : transverse b < 1 := by
  unfold transverse
  rw [div_lt_iff₀ (by positivity : 0 < 41*(1+b))]
  linarith

def forward (k : ℕ) (a : ℝ) (ha : 0 < a) (b : ℝ) (w : MS k) : MS k :=
  (radial (compress a ha) ((height w.2)⁻¹ • w.1), transverse b • w.2)

def backward (k : ℕ) (a b : ℝ) (w : MS k) : MS k :=
  (height ((transverse b)⁻¹ • w.2) • radial (expand a) w.1, (transverse b)⁻¹ • w.2)

theorem backward_forward (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : MS k) :
    backward k a b (forward k a ha b w) = w := by
  have hβ := (transverse_pos hb).ne'
  have hH := (height_pos w.2).ne'
  simp only [forward, backward, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  rw [radial_comp (compress_zero ha) (fun _ ht => compress_pos ha ht) (expand_compress ha)]
  simp [smul_smul, hH]

theorem forward_backward (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : MS k) :
    forward k a ha b (backward k a b w) = w := by
  have hβ := (transverse_pos hb).ne'
  have hH := (height_pos ((transverse b)⁻¹ • w.2)).ne'
  simp only [forward, backward, smul_smul, inv_mul_cancel₀ hH, one_smul]
  rw [radial_comp (expand_zero a) (fun _ ht => expand_pos ha ht) (compress_expand ha)]
  simp [smul_smul, hβ]

theorem forward_smooth (k : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ ∞ (forward k a ha b) := by
  have hh : ContDiff ℝ ∞ (fun w : MS k => (height w.2)⁻¹ • w.1) :=
    (((height_smooth (5-k)).comp contDiff_snd).inv (fun w => (height_pos w.2).ne')).smul contDiff_fst
  exact ((radial_smooth (compress_smooth ha) (fun _ ht => compress_eq ha ht)).comp hh).prodMk
    ((contDiff_const (c := transverse b)).smul contDiff_snd)

theorem backward_smooth (k : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (backward k a b) := by
  have hz : ContDiff ℝ ∞ (fun w : MS k => (transverse b)⁻¹ • w.2) :=
    (contDiff_const (c := (transverse b)⁻¹)).smul contDiff_snd
  exact (((height_smooth (5-k)).comp hz).smul
    ((radial_smooth (expand_smooth a) (fun _ ht => expand_eq ht)).comp contDiff_fst)).prodMk hz

def coordinatesHomeomorph (k : ℕ) (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) : MS k ≃ₜ MS k where
  toFun := forward k a ha b
  invFun := backward k a b
  left_inv := backward_forward k ha hb
  right_inv := forward_backward k ha hb
  continuous_toFun := (forward_smooth k ha b).continuous
  continuous_invFun := (backward_smooth k a b).continuous

theorem normalized_norm {k : ℕ} (w : MS k) :
    ‖(height w.2)⁻¹ • w.1‖ = ‖w.1‖ / height w.2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (height_pos w.2))]
  ring

theorem norm_forward_fst {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (w : MS k) :
    ‖(forward k a ha b w).1‖ = compress a ha (‖w.1‖ / height w.2) := by
  exact (norm_radial (compress_zero ha) (fun _ ht => compress_pos ha ht) _).trans
    (congrArg (compress a ha) (normalized_norm w))

theorem norm_forward_snd {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : MS k) :
    ‖(forward k a ha b w).2‖ = transverse b * ‖w.2‖ := by
  simp [forward, norm_smul, Real.norm_eq_abs, abs_of_pos (transverse_pos hb)]

theorem forward_small_fst {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) {w : MS k}
    (hw : ‖w.1‖ ≤ 40) : ‖(forward k a ha b w).1‖ < 1+a := by
  rw [norm_forward_fst]
  apply compress_bound ha
  rw [div_le_iff₀ (height_pos w.2)]
  nlinarith [one_le_height w.2]

theorem forward_small_snd {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : MS k}
    (hw : ‖w.2‖ ≤ 40) : ‖(forward k a ha b w).2‖ < b := by
  rw [norm_forward_snd ha hb]
  exact (mul_le_mul_of_nonneg_left hw (transverse_pos hb).le).trans_lt (transverse_bound hb)

theorem forward_sign {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (w : MS k) :
    1 ≤ ‖(forward k a ha b w).1‖^2 ↔ 0 ≤ mu0 w := by
  have hp := norm_nonneg (forward k a ha b w).1
  have hsq : 1 ≤ ‖(forward k a ha b w).1‖^2 ↔ 1 ≤ ‖(forward k a ha b w).1‖ := by
    constructor <;> intro h <;> nlinarith
  rw [hsq, norm_forward_fst ha, compress_threshold ha, le_div_iff₀ (height_pos w.2)]
  have hH := height_pos w.2
  have h := height_sq w.2
  dsimp [mu0]
  constructor <;> intro h' <;> nlinarith [norm_nonneg w.1]

end Poincare4D.H1.Handle.HNFC
