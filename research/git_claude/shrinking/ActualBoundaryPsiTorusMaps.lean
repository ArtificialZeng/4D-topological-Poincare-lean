import ActualBoundaryPsiTorusChartSurf

/-!
# E2.6a: the torus model surface, the quarter rotation and the vertical shears

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, steps 3 and 5.

* `torSurf_eq`: the torus model `torSurf = π '' Lpage ∪ π '' Lband` is the complement of the open corner disk
  `cornerDisk = π '' ball 0 (1/40)`.
* `qrotTor b`: the quarter rotation `z ↦ ±i z` about the corner, a torus homeomorphism preserving `cornerDisk` and
  `torSurf`.
* `vShearTor`: the vertical shear `z ↦ z + i h(Re z)` with `h (x + 1) = h x + k` (`k ∈ ℤ`), a torus homeomorphism;
  `vShearIso`: two such shears with the same `k` are joined by the linear isotopy of profiles.

Not claimed: `Z`, the source monodromy, the relation `Z ≃ T_ref`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology Filter

/-! ### The torus model surface is the complement of the corner disk -/

/-- The open corner disk of the torus. -/
def cornerDisk : Set Tor := π '' ball (0 : ℂ) (1 / 40)

theorem lat_far_of_Lpage {z : ℂ} (hz : z ∈ Lpage) (m n : ℤ) (hmn : (m, n) ≠ (0, 0)) :
    1 / 40 ≤ ‖z - ((m : ℂ) + n * I)‖ := by
  obtain ⟨h1, h2, -⟩ := hz
  have ha := abs_le.mp h1
  have hb := abs_le.mp h2
  apply le_norm_of_sq (by norm_num)
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  by_cases hm : m = 0
  · have hn : n ≠ 0 := by rintro rfl; exact hmn (by rw [hm])
    subst hm
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : 1 ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have h3 : (1 / 2 : ℝ) ≤ |z.im - n| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) z.im
      rw [abs_sub_comm] at this; linarith [abs_le.mpr hb]
    have := sq_abs (z.im - n)
    nlinarith [sq_nonneg (z.re - ((0 : ℤ) : ℝ))]
  · have : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : 1 ≤ |m| := Int.one_le_abs hm
      exact_mod_cast this
    have h3 : (3 / 4 : ℝ) ≤ |z.re - m| := by
      have := abs_sub_abs_le_abs_sub (m : ℝ) z.re
      rw [abs_sub_comm] at this; linarith [abs_le.mpr ha]
    have := sq_abs (z.re - m)
    nlinarith [sq_nonneg (z.im - n)]

theorem lat_far_of_Lband {z : ℂ} (hz : z ∈ Lband) (m n : ℤ) : 1 / 40 ≤ ‖z - ((m : ℂ) + n * I)‖ := by
  obtain ⟨h1, h2⟩ := hz
  have hre : 1 / 4 ≤ |z.re - m| := by
    by_cases hm : (m : ℝ) ≤ 0
    · rw [abs_of_nonneg (by linarith)]; linarith
    · have hm1 : (1 : ℝ) ≤ m := by
        have : (0 : ℤ) < m := by exact_mod_cast (not_le.mp hm)
        exact_mod_cast this
      rw [abs_of_neg (by linarith)]; linarith
  have := Complex.abs_re_le_norm (z - ((m : ℂ) + n * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero] at this
  simp only [add_zero] at this
  linarith

/-- **The torus model surface is the torus minus the open corner disk.** -/
theorem torSurf_eq : torSurf = cornerDiskᶜ := by
  ext t
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) ⟨w, hw, hwz⟩
    · obtain ⟨m, n, hmn⟩ := π_eq_π_iff.mp hwz
      rw [mem_ball_zero_iff] at hw
      by_cases h0 : (m, n) = (0, 0)
      · simp only [Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have : z = w := by rw [hmn]; simp
        rw [← this] at hw
        have h5 := hz.2.2
        have := nsq z
        nlinarith [norm_nonneg z]
      · have hf := lat_far_of_Lpage hz (-m) (-n) (by intro h; apply h0; simp only [Prod.mk.injEq] at h ⊢; omega)
        have : z - (((-m : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * I) = w := by rw [hmn]; push_cast; ring
        rw [this] at hf; linarith
    · obtain ⟨m, n, hmn⟩ := π_eq_π_iff.mp hwz
      rw [mem_ball_zero_iff] at hw
      have hf := lat_far_of_Lband hz (-m) (-n)
      have : z - (((-m : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * I) = w := by rw [hmn]; push_cast; ring
      rw [this] at hf; linarith
  · intro ht
    obtain ⟨z, rfl⟩ := π_surjective t
    set x := toIcoMod one_pos (-(1 / 4)) z.re with hx
    set y := toIcoMod one_pos (-(1 / 2)) z.im with hy
    have hxm := toIcoMod_mem_Ico one_pos (-(1 / 4)) z.re
    have hym := toIcoMod_mem_Ico one_pos (-(1 / 2)) z.im
    have hπ : π ((x : ℂ) + (y : ℂ) * I) = π z := by
      rw [π_eq_π_iff]
      refine ⟨-toIcoDiv one_pos (-(1 / 4)) z.re, -toIcoDiv one_pos (-(1 / 2)) z.im, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, add_zero, Complex.intCast_re, Complex.intCast_im, mul_one]
        rw [hx, toIcoMod]; push_cast; simp [sub_eq_add_neg]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_add, Complex.intCast_re, Complex.intCast_im, add_zero]
        rw [hy, toIcoMod]; push_cast; simp [sub_eq_add_neg]
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    have hfar : 1 / 1600 ≤ x ^ 2 + y ^ 2 := by
      by_contra hc
      apply ht
      refine ⟨(x : ℂ) + (y : ℂ) * I, ?_, hπ⟩
      rw [mem_ball_zero_iff]
      have := nsq ((x : ℂ) + (y : ℂ) * I)
      rw [hre, him] at this
      nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * I)]
    rw [← hπ]
    by_cases h4 : x ≤ 1 / 4
    · left
      refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [hre, abs_le]; constructor <;> linarith [hxm.1]
      · rw [him, abs_le]; constructor <;> linarith [hym.1, hym.2]
      · rw [hre, him]; exact hfar
    · right
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [hre]; linarith
      · rw [hre]; linarith [hxm.2]

/-! ### The quarter rotation -/

/-- The quarter rotation about the corner: `z ↦ i z` (`b = false`) or `z ↦ -i z` (`b = true`). -/
def qrot (b : Bool) (z : ℂ) : ℂ := (if b then -I else I) * z

theorem qrot_qrot_not (b : Bool) (z : ℂ) : qrot (!b) (qrot b z) = z := by
  cases b <;> simp [qrot, ← mul_assoc]

theorem compat_qrot (b : Bool) : Compat (qrot b) := by
  intro z m n
  cases b
  · refine ⟨-n, m, ?_⟩
    simp only [qrot, Bool.false_eq_true, ↓reduceIte]
    push_cast
    linear_combination (n : ℂ) * Complex.I_sq
  · refine ⟨n, -m, ?_⟩
    simp only [qrot, ↓reduceIte]
    push_cast
    linear_combination (-(n : ℂ)) * Complex.I_sq

theorem continuous_qrot (b : Bool) : Continuous (qrot b) := by unfold qrot; fun_prop

/-- The quarter rotation as a plane homeomorphism. -/
def qrotHomeo (b : Bool) : ℂ ≃ₜ ℂ where
  toFun := qrot b
  invFun := qrot (!b)
  left_inv := qrot_qrot_not b
  right_inv z := by have := qrot_qrot_not (!b) z; rwa [Bool.not_not] at this
  continuous_toFun := continuous_qrot b
  continuous_invFun := continuous_qrot (!b)

/-- **The quarter rotation of the torus.** -/
def qrotTor (b : Bool) : Tor ≃ₜ Tor := descendHomeo (qrotHomeo b) (compat_qrot b) (compat_qrot (!b))

theorem qrotTor_π (b : Bool) (z : ℂ) : qrotTor b (π z) = π (qrot b z) :=
  descendHomeo_π (qrotHomeo b) (compat_qrot b) (compat_qrot (!b)) z

theorem norm_qrot (b : Bool) (z : ℂ) : ‖qrot b z‖ = ‖z‖ := by
  cases b <;> simp [qrot]

theorem qrotTor_cornerDisk (b : Bool) : qrotTor b '' cornerDisk = cornerDisk := by
  ext t
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨qrot b z, by rw [mem_ball_zero_iff, norm_qrot]; exact mem_ball_zero_iff.mp hz, (qrotTor_π b z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨π (qrot (!b) z), ⟨qrot (!b) z, by rw [mem_ball_zero_iff, norm_qrot]; exact mem_ball_zero_iff.mp hz, rfl⟩, ?_⟩
    rw [qrotTor_π]
    have := qrot_qrot_not (!b) z
    rw [Bool.not_not] at this
    rw [this]

theorem qrotTor_torSurf (b : Bool) : qrotTor b '' torSurf = torSurf := by
  rw [torSurf_eq, Set.image_compl_eq (qrotTor b).bijective, qrotTor_cornerDisk]

/-! ### Vertical shears -/

theorem shear_int {h : ℝ → ℝ} {k : ℤ} (hh : ∀ x, h (x + 1) = h x + k) (x : ℝ) (m : ℤ) :
    h (x + m) = h x + m * k := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hh (x + n)
    push_cast at ih ⊢
    rw [show x + (n + 1) = x + n + 1 by ring, this, ih]; ring
  | pred n ih =>
    have := hh (x + (-(n : ℝ) - 1))
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring, ih] at this
    linarith

theorem compat_vShear {h : ℝ → ℝ} {k : ℤ} (hh : ∀ x, h (x + 1) = h x + k) : Compat (vShear h) := by
  intro z m n
  refine ⟨m, n + m * k, ?_⟩
  unfold vShear
  have hre : (z + ((m : ℂ) + n * I)).re = z.re + m := by simp
  rw [hre, shear_int hh]
  push_cast; ring

/-- A vertical shear as a plane homeomorphism. -/
def vShearHomeo (h : ℝ → ℝ) (hc : Continuous h) : ℂ ≃ₜ ℂ where
  toFun := vShear h
  invFun := vShear (fun x => -h x)
  left_inv z := by unfold vShear; simp
  right_inv z := by unfold vShear; simp
  continuous_toFun := by unfold vShear; fun_prop
  continuous_invFun := by unfold vShear; fun_prop

/-- **A vertical shear of the torus** (`h (x + 1) = h x + k`). -/
def vShearTor (h : ℝ → ℝ) (hc : Continuous h) {k : ℤ} (hh : ∀ x, h (x + 1) = h x + k) : Tor ≃ₜ Tor :=
  descendHomeo (vShearHomeo h hc) (compat_vShear hh)
    (compat_vShear (h := fun x => -h x) (k := -k) (fun x => by rw [hh]; push_cast; ring))

theorem vShearTor_π (h : ℝ → ℝ) (hc : Continuous h) {k : ℤ} (hh : ∀ x, h (x + 1) = h x + k) (z : ℂ) :
    vShearTor h hc hh (π z) = π (vShear h z) :=
  descendHomeo_π _ _ _ z

/-- **Two vertical shears with the same net turn count are isotopic**, by the linear isotopy of profiles. -/
def vShearIso (h₀ h₁ : ℝ → ℝ) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁) : PlaneIso where
  H t := vShearHomeo (fun x => (1 - t) * h₀ x + t * h₁ x) (by fun_prop)
  cont := by
    show Continuous fun q : ℝ × ℂ => q.2 + (((1 - q.1) * h₀ q.2.re + q.1 * h₁ q.2.re : ℝ) : ℂ) * I
    fun_prop
  cont_symm := by
    show Continuous fun q : ℝ × ℂ => q.2 + ((-((1 - q.1) * h₀ q.2.re + q.1 * h₁ q.2.re) : ℝ) : ℂ) * I
    fun_prop

theorem compat_vShearIso {h₀ h₁ : ℝ → ℝ} (hc₀ : Continuous h₀) (hc₁ : Continuous h₁) {k : ℤ}
    (hh₀ : ∀ x, h₀ (x + 1) = h₀ x + k) (hh₁ : ∀ x, h₁ (x + 1) = h₁ x + k) (t : ℝ) :
    Compat ((vShearIso h₀ h₁ hc₀ hc₁).H t) := by
  have : ∀ x, ((1 - t) * h₀ (x + 1) + t * h₁ (x + 1)) = ((1 - t) * h₀ x + t * h₁ x) + k := by
    intro x; rw [hh₀, hh₁]; ring
  exact compat_vShear (h := fun x => (1 - t) * h₀ x + t * h₁ x) this

theorem compat_vShearIso_symm {h₀ h₁ : ℝ → ℝ} (hc₀ : Continuous h₀) (hc₁ : Continuous h₁) {k : ℤ}
    (hh₀ : ∀ x, h₀ (x + 1) = h₀ x + k) (hh₁ : ∀ x, h₁ (x + 1) = h₁ x + k) (t : ℝ) :
    Compat ((vShearIso h₀ h₁ hc₀ hc₁).H t).symm := by
  have : ∀ x, -((1 - t) * h₀ (x + 1) + t * h₁ (x + 1)) = -((1 - t) * h₀ x + t * h₁ x) + (-k : ℤ) := by
    intro x; rw [hh₀, hh₁]; push_cast; ring
  exact compat_vShear (h := fun x => -((1 - t) * h₀ x + t * h₁ x)) this

end Poincare4D.ActualBoundaryPsi.TorusCore
