import SSRimCharts

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.SSRimCompat
open SmoothStageLead SSRimCharts
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open InteriorHalfSpace (E4)

section generic
variable {X : Type*} [TopologicalSpace X]

theorem transition_contDiffOn (e f : OpenPartialHomeomorph X H4)
    (F : E4 → E4) (hF : ContDiff ℝ ∞ F)
    (h : ∀ x ∈ e.source, x ∈ f.source → (f x).val = F (e x).val) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4)) := by
  refine hF.contDiffOn.congr ?_
  rintro y ⟨hy, ⟨a, rfl⟩⟩
  change (𝓡∂ 4).symm ((𝓡∂ 4) a) ∈ (e.symm ≫ₕ f).source at hy
  rw [(𝓡∂ 4).left_inv] at hy
  have ha : a ∈ (e.symm ≫ₕ f).source := hy
  have hx : e.symm a ∈ e.source := e.symm.map_source ha.1
  have he := h (e.symm a) hx ha.2
  change (f (e.symm ((𝓡∂ 4).symm ((𝓡∂ 4) a)))).val = F a.val
  rw [(𝓡∂ 4).left_inv]
  simpa only [e.right_inv ha.1] using he

theorem compat_of_extensions (e f : OpenPartialHomeomorph X H4)
    (F G : E4 → E4) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hf : ∀ x ∈ e.source, x ∈ f.source → (f x).val = F (e x).val)
    (hg : ∀ x ∈ f.source, x ∈ e.source → (e x).val = G (f x).val) : Compat e f := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨transition_contDiffOn e f F hF hf, ?_⟩
  have hh := transition_contDiffOn f e G hG hg
  have he : (e.symm ≫ₕ f).symm = f.symm ≫ₕ e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [← OpenPartialHomeomorph.symm_source, he]
  exact hh

theorem compat_of_translation (e f : OpenPartialHomeomorph X H4) (v : E4)
    (h : ∀ x ∈ e.source, x ∈ f.source → (f x).val = (e x).val + v) : Compat e f := by
  apply compat_of_extensions e f (fun y => y + v) (fun y => y - v) (by fun_prop) (by fun_prop) h
  intro x hx hy
  rw [h x hy hx, add_sub_cancel_right]


theorem transition_contDiffOn_at (e f : OpenPartialHomeomorph X H4)
    (F : E4 → E4)
    (hF : ∀ x ∈ e.source, x ∈ f.source → ContDiffAt ℝ ∞ F (e x).val)
    (h : ∀ x ∈ e.source, x ∈ f.source → (f x).val = F (e x).val) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4)) := by
  have hs : ContDiffOn ℝ ∞ F
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4)) := by
    rintro y ⟨hy, ⟨a, rfl⟩⟩
    change (𝓡∂ 4).symm ((𝓡∂ 4) a) ∈ (e.symm ≫ₕ f).source at hy
    rw [(𝓡∂ 4).left_inv] at hy
    have hp := hF (e.symm a) (e.symm.map_source hy.1) hy.2
    rw [e.right_inv hy.1] at hp
    exact hp.contDiffWithinAt
  refine hs.congr ?_
  rintro y ⟨hy, ⟨a, rfl⟩⟩
  change (𝓡∂ 4).symm ((𝓡∂ 4) a) ∈ (e.symm ≫ₕ f).source at hy
  rw [(𝓡∂ 4).left_inv] at hy
  change (f (e.symm ((𝓡∂ 4).symm ((𝓡∂ 4) a)))).val = F a.val
  rw [(𝓡∂ 4).left_inv]
  simpa only [e.right_inv hy.1] using h (e.symm a) (e.symm.map_source hy.1) hy.2

theorem compat_of_extensions_at (e f : OpenPartialHomeomorph X H4)
    (F G : E4 → E4)
    (hF : ∀ x ∈ e.source, x ∈ f.source → ContDiffAt ℝ ∞ F (e x).val)
    (hG : ∀ x ∈ f.source, x ∈ e.source → ContDiffAt ℝ ∞ G (f x).val)
    (hf : ∀ x ∈ e.source, x ∈ f.source → (f x).val = F (e x).val)
    (hg : ∀ x ∈ f.source, x ∈ e.source → (e x).val = G (f x).val) : Compat e f := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨transition_contDiffOn_at e f F hF hf, ?_⟩
  have hh := transition_contDiffOn_at f e G hG hg
  have he : (e.symm ≫ₕ f).symm = f.symm ≫ₕ e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [← OpenPartialHomeomorph.symm_source, he]
  exact hh

end generic

theorem phase_integer_unique {τ υ p q p' q' : ℝ}
    (hp : |p - τ| < 1 / 4) (hq : |q - υ| < 1 / 4)
    (hp' : |p' - τ| < 1 / 4) (hq' : |q' - υ| < 1 / 4)
    {n k : ℤ} (hn : q = p + n) (hk : q' = p' + k) : n = k := by
  have a := abs_lt.mp hp
  have b := abs_lt.mp hq
  have c := abs_lt.mp hp'
  have d := abs_lt.mp hq'
  have h1 : (n : ℝ) < (k : ℝ) + 1 := by linarith
  have h2 : (k : ℝ) < (n : ℝ) + 1 := by linarith
  have i1 : n < k + 1 := by exact_mod_cast h1
  have i2 : k < n + 1 := by exact_mod_cast h2
  omega


theorem argNear_pos_mul (θ : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    argNear θ ((r : ℂ) * z) = argNear θ z := by
  unfold argNear
  rw [mul_assoc, Complex.arg_real_mul _ hr]

theorem argNear_circle (θ φ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    argNear φ (Circle.exp (argNear θ z) : ℂ) = argNear φ z := by
  have hh := argNear_pos_mul φ (norm_pos_iff.mpr hz) (Circle.exp (argNear θ z) : ℂ)
  change argNear φ (polar ‖z‖ (argNear θ z)) = _ at hh
  rw [polar_reconstruct] at hh
  exact hh.symm

theorem slitPlane_of_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : (r : ℂ) * z ∈ Complex.slitPlane) : z ∈ Complex.slitPlane := by
  have hh := Complex.mem_slitPlane_iff_arg.mp hz
  apply Complex.mem_slitPlane_iff_arg.mpr
  rw [Complex.arg_real_mul _ hr] at hh
  exact ⟨hh.1, fun he => hh.2 (by rw [he, mul_zero])⟩

theorem circle_argNear_mem (θ φ : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hφ : z * (Circle.exp (-φ) : ℂ) ∈ Complex.slitPlane) :
    (Circle.exp (argNear θ z) : ℂ) * (Circle.exp (-φ) : ℂ) ∈ Complex.slitPlane := by
  apply slitPlane_of_pos_mul (norm_pos_iff.mpr hz)
  rw [← mul_assoc]
  change polar ‖z‖ (argNear θ z) * (Circle.exp (-φ) : ℂ) ∈ Complex.slitPlane
  rw [polar_reconstruct]
  exact hφ

theorem contDiffAt_argNear (θ : ℝ) {z : ℂ}
    (hz : z * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (argNear θ) z := by
  have hc : ContDiffAt ℝ ∞ (fun z : ℂ => z * (Circle.exp (-θ) : ℂ)) z := by fun_prop
  have hlog : ContDiffAt ℝ ∞ Complex.log (z * (Circle.exp (-θ) : ℂ)) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have hl : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (z * (Circle.exp (-θ) : ℂ))) z :=
    hlog.comp z (f := fun z : ℂ => z * (Circle.exp (-θ) : ℂ)) hc
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z * (Circle.exp (-θ) : ℂ))).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hl
  have hh : ContDiffAt ℝ ∞ (fun z : ℂ => θ + (Complex.log (z * (Circle.exp (-θ) : ℂ))).im) z :=
    contDiffAt_const.add hi
  change ContDiffAt ℝ ∞ (fun z : ℂ => θ + Complex.arg (z * (Circle.exp (-θ) : ℂ))) z
  simpa only [Complex.log_im] using hh

def angleShift (n : ℤ) (φ : ℝ) (y : E4) : E4 :=
  !₂[y 0, y 1 + n, y 2, argNear φ (Circle.exp (y 3) : ℂ)]

theorem angleShift_contDiffAt (n : ℤ) (φ : ℝ) {y : E4}
    (hy : (Circle.exp (y 3) : ℂ) * (Circle.exp (-φ) : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (angleShift n φ) y := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun y : E4 => y 0) y
    fun_prop
  · change ContDiffAt ℝ ∞ (fun y : E4 => y 1 + (n : ℝ)) y
    fun_prop
  · change ContDiffAt ℝ ∞ (fun y : E4 => y 2) y
    fun_prop
  · change ContDiffAt ℝ ∞ (fun y : E4 => argNear φ (Circle.exp (y 3) : ℂ)) y
    apply (contDiffAt_argNear φ hy).comp y (f := fun y : E4 => (Circle.exp (y 3) : ℂ))
    change ContDiffAt ℝ ∞ (fun y : E4 => Complex.exp ((y 3 : ℂ) * Complex.I)) y
    have he : ContDiffAt ℝ ∞ (fun y : E4 => (y 3 : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (by fun_prop : ContDiffAt ℝ ∞ (fun y : E4 => y 3) y)
    exact (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).contDiffAt.comp y (he.mul contDiffAt_const)

variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

/-- Rim charts with a common angular window differ only by an integer phase translation. -/
theorem rim_compat_same_angle (C : SeamCollar B s) (τ υ θ : ℝ) :
    Compat (rimChart C τ θ) (rimChart C υ θ) := by
  classical
  by_cases ho : ∃ (p : rimSrc C τ θ) (q : rimSrc C υ θ), C.Γ p = C.Γ q
  · obtain ⟨p, q, hpq⟩ := ho
    obtain ⟨_, _, n, hn⟩ := C.inj p p.property.1.1 q q.property.1.1 hpq
    apply compat_of_translation (rimChart C τ θ) (rimChart C υ θ) !₂[0, (n : ℝ), 0, 0]
    intro x hx hy
    rw [rimChart_source] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hy
    obtain ⟨hz, hi, k, hk⟩ := C.inj a ha.1.1 b hb.1.1 hab.symm
    have he : n = k := phase_integer_unique p.property.1.2 q.property.1.2 ha.1.2 hb.1.2 hn hk
    subst k
    have hf : forwardNormal s.delta b = forwardNormal s.delta a := by
      simp only [forwardNormal, hz, hi]
    have hev : (rimChart C υ θ (C.Γ a)).val =
        !₂[(SSLeafPow.pow23 (forwardNormal s.delta b)).re, b.1.re,
          (SSLeafPow.pow23 (forwardNormal s.delta b)).im, argNear θ b.2] := by
      rw [← hab]
      exact rimChart_apply_val C υ θ hb
    rw [hev, rimChart_apply_val C τ θ ha]
    ext i
    fin_cases i <;> simp [hf, hz, hk]
  · apply compat_of_disjoint
    rw [disjoint_left]
    intro x hx hy
    rw [rimChart_source] at hx hy
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqx⟩ := hy
    exact ho ⟨⟨p, hp⟩, ⟨q, hq⟩, hpx.trans hqx.symm⟩


theorem rim_overlap_eq (C : SeamCollar B s) {τ θ υ φ : ℝ}
    {a b : GlobalSelfPlumbing.Ambient} (ha : a ∈ rimSrc C τ θ) (hb : b ∈ rimSrc C υ φ)
    (hab : C.Γ a = C.Γ b) {n : ℤ} (hn : b.1.re = a.1.re + n) :
    (rimChart C υ φ (C.Γ a)).val = angleShift n φ (rimChart C τ θ (C.Γ a)).val := by
  obtain ⟨hz, hi, _, _⟩ := C.inj a ha.1.1 b hb.1.1 hab
  have hf : forwardNormal s.delta b = forwardNormal s.delta a := by simp only [forwardNormal, hz, hi]
  have hev : (rimChart C υ φ (C.Γ a)).val =
      !₂[(SSLeafPow.pow23 (forwardNormal s.delta b)).re, b.1.re,
        (SSLeafPow.pow23 (forwardNormal s.delta b)).im, argNear φ b.2] := by
    rw [hab]
    exact rimChart_apply_val C υ φ hb
  rw [hev, rimChart_apply_val C τ θ ha]
  ext i
  fin_cases i
  · simp [angleShift, hf]
  · simp [angleShift, hn]
  · simp [angleShift, hf]
  · change argNear φ b.2 = argNear φ (Circle.exp (argNear θ a.2) : ℂ)
    rw [hz]
    exact (argNear_circle θ φ (rimSrc_normal_ne_zero C ha)).symm

theorem rim_angleShift_smooth (C : SeamCollar B s) (τ θ υ φ : ℝ) (n : ℤ)
    (x : Stage T m) (hx : x ∈ (rimChart C τ θ).source) (hy : x ∈ (rimChart C υ φ).source) :
    ContDiffAt ℝ ∞ (angleShift n φ) (rimChart C τ θ x).val := by
  rw [rimChart_source] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hba⟩ := hy
  obtain ⟨hz, _, _⟩ := C.inj a ha.1.1 b hb.1.1 hba.symm
  apply angleShift_contDiffAt
  rw [rimChart_apply_val C τ θ ha]
  change (Circle.exp (argNear θ a.2) : ℂ) * (Circle.exp (-φ) : ℂ) ∈ Complex.slitPlane
  apply circle_argNear_mem θ φ (rimSrc_normal_ne_zero C ha)
  simpa only [hz] using hb.2.2

/-- All rim charts are smoothly compatible, including distinct angular windows. -/
theorem rim_compat (C : SeamCollar B s) (τ θ υ φ : ℝ) :
    Compat (rimChart C τ θ) (rimChart C υ φ) := by
  classical
  by_cases ho : ∃ (p : rimSrc C τ θ) (q : rimSrc C υ φ), C.Γ p = C.Γ q
  · obtain ⟨p, q, hpq⟩ := ho
    obtain ⟨_, _, n, hn⟩ := C.inj p p.property.1.1 q q.property.1.1 hpq
    have hphase : ∀ {a b : GlobalSelfPlumbing.Ambient}, a ∈ rimSrc C τ θ → b ∈ rimSrc C υ φ →
        C.Γ a = C.Γ b → b.1.re = a.1.re + n := by
      intro a b ha hb hab
      obtain ⟨_, _, k, hk⟩ := C.inj a ha.1.1 b hb.1.1 hab
      have he : n = k := phase_integer_unique p.property.1.2 q.property.1.2 ha.1.2 hb.1.2 hn hk
      simpa only [← he] using hk
    apply compat_of_extensions_at (rimChart C τ θ) (rimChart C υ φ) (angleShift n φ) (angleShift (-n) θ)
      (rim_angleShift_smooth C τ θ υ φ n) (rim_angleShift_smooth C υ φ τ θ (-n))
    · intro x hx hy
      rw [rimChart_source] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      exact rim_overlap_eq C ha hb hba.symm (hphase ha hb hba.symm)
    · intro x hx hy
      rw [rimChart_source] at hx hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      have hh := hphase ha hb hab
      exact rim_overlap_eq C hb ha hab.symm (by push_cast; linarith)
  · apply compat_of_disjoint
    rw [disjoint_left]
    intro x hx hy
    rw [rimChart_source] at hx hy
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqx⟩ := hy
    exact ho ⟨⟨p, hp⟩, ⟨q, hq⟩, hpx.trans hqx.symm⟩

end Poincare4D.SSRimCompat
