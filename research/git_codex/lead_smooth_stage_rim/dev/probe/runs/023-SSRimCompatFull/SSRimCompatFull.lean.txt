import SSRimCharts
import Mathlib.Analysis.InnerProductSpace.Calculus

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

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.SSRimCompat
open SmoothStageLead SSRimCharts
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)

theorem sector_mem_slitPlane {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hne : u ≠ 0) :
    u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, hne⟩
  intro he
  have hh := SSLeafPow.sector_arg hu
  rw [he, abs_of_pos Real.pi_pos] at hh
  linarith [Real.pi_pos]

theorem pow23_contDiffAt {u : ℂ} (hu : u ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ SSLeafPow.pow23 u := by
  have hh : ContDiffOn ℝ ∞ SSLeafPow.pow23 Complex.slitPlane :=
    SSLeafPow.contDiffOn_pow23.mono (fun _ hz => ⟨hz, Complex.slitPlane_ne_zero hz⟩)
  exact hh.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hu)

theorem pow32_contDiffAt {u : ℂ} (hu : u ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ SSLeafPow.pow32 u := by
  have hh : ContDiffOn ℝ ∞ SSLeafPow.pow32 Complex.slitPlane :=
    SSLeafPow.contDiffOn_pow32.mono (fun _ hz => ⟨hz, Complex.slitPlane_ne_zero hz⟩)
  exact hh.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hu)

theorem forwardNormal_ne_zero {δ : ℝ} {q : Ambient} (hq : ‖q.2‖ < δ) : forwardNormal δ q ≠ 0 := by
  unfold forwardNormal rotateNormal
  apply mul_ne_zero
  · apply neg_ne_zero.mpr
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero, Complex.zero_re] at hr
    linarith
  · simp [Circle.coe_exp, Complex.exp_ne_zero]

def forwardValueExt (δ θ : ℝ) (q : Ambient) : E4 :=
  !₂[(SSLeafPow.pow23 (forwardNormal δ q)).re, q.1.re,
    (SSLeafPow.pow23 (forwardNormal δ q)).im, argNear θ q.2]

theorem forwardValueExt_contDiffAt {δ θ : ℝ} {q : Ambient}
    (hz : q.2 ≠ 0) (ha : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane)
    (hu : forwardNormal δ q ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (forwardValueExt δ θ) q := by
  have hn : ContDiffAt ℝ ∞ (fun q : Ambient => ‖q.2‖) q := contDiffAt_snd.norm ℂ hz
  have hi : ContDiffAt ℝ ∞ (fun q : Ambient => q.1.im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ (fun q : Ambient => ((‖q.2‖ - δ : ℝ) : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q (hn.sub contDiffAt_const)
  have hc : ContDiffAt ℝ ∞ (fun q : Ambient => (q.1.im : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q hi
  have hu' : ContDiffAt ℝ ∞ (forwardNormal δ) q := (hr.add (hc.mul contDiffAt_const)).neg.mul contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (fun q : Ambient => SSLeafPow.pow23 (forwardNormal δ q)) q :=
    (pow23_contDiffAt hu).comp q hu'
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp q hp
  · change ContDiffAt ℝ ∞ (fun q : Ambient => q.1.re) q
    exact Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  · exact Complex.imCLM.contDiff.contDiffAt.comp q hp
  · change ContDiffAt ℝ ∞ (fun q : Ambient => argNear θ q.2) q
    exact (contDiffAt_argNear θ ha).comp q contDiffAt_snd

def inverseNormalExt (y : E4) : ℂ :=
  -SSLeafPow.pow32 ((y 0 : ℂ) + (y 2 : ℂ) * Complex.I) * (Circle.exp (Real.pi / 4) : ℂ)

def inverseModelExt (δ : ℝ) (y : E4) : Ambient :=
  ((y 1 : ℂ) + ((inverseNormalExt y).im : ℂ) * Complex.I,
    ((δ + (inverseNormalExt y).re : ℝ) : ℂ) * (Circle.exp (y 3) : ℂ))

theorem inverseModelExt_contDiffAt {δ : ℝ} {y : E4}
    (hw : (y 0 : ℂ) + (y 2 : ℂ) * Complex.I ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (inverseModelExt δ) y := by
  have he (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : E4 => (y i : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (by fun_prop)
  have hpow : ContDiffAt ℝ ∞ (fun y : E4 => SSLeafPow.pow32 ((y 0 : ℂ) + (y 2 : ℂ) * Complex.I)) y :=
    (pow32_contDiffAt hw).comp y
      (f := fun y : E4 => (y 0 : ℂ) + (y 2 : ℂ) * Complex.I)
      ((he 0).add ((he 2).mul contDiffAt_const))
  have hn : ContDiffAt ℝ ∞ inverseNormalExt y := hpow.neg.mul contDiffAt_const
  have hr : ContDiffAt ℝ ∞ (fun y : E4 => (inverseNormalExt y).re) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y hn
  have hi : ContDiffAt ℝ ∞ (fun y : E4 => (inverseNormalExt y).im) y :=
    Complex.imCLM.contDiff.contDiffAt.comp y hn
  have hc : ContDiffAt ℝ ∞ (fun y : E4 => (Circle.exp (y 3) : ℂ)) y :=
    (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).contDiffAt.comp y ((he 3).mul contDiffAt_const)
  exact ((he 1).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hi).mul contDiffAt_const)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.add hr)).mul hc)


open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap modelChart_val)
open SSLeafCrossing
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

def phaseShift (n : ℤ) (q : Ambient) : Ambient := (q.1 + (n : ℂ), q.2)

theorem contDiff_phaseShift (n : ℤ) : ContDiff ℝ ∞ (phaseShift n) := by
  unfold phaseShift
  fun_prop

theorem crossing_apply_val (C : SeamCollar B s) (τ : ℝ) {q : Ambient}
    (hq : q ∈ crossingSrc C τ) :
    ((crossingPatch C τ).half (C.Γ q)).val = expMap (ambientEquiv q) := by
  change ((crossingPatch C τ).half ((crossingPatch C τ).map ⟨q, hq⟩)).val = _
  rw [AmbientPatch.half_apply, modelChart_val]

def rimFromCross (n : ℤ) (δ θ : ℝ) (y : E4) : E4 :=
  forwardValueExt δ θ (phaseShift n (ambientEquiv.symm (logMap y)))

def crossFromRim (n : ℤ) (δ : ℝ) (y : E4) : E4 :=
  expMap (ambientEquiv (phaseShift (-n) (inverseModelExt δ y)))

theorem pow23_sector_slit {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hne : u ≠ 0) :
    SSLeafPow.pow23 u ∈ Complex.slitPlane := by
  apply sector_mem_slitPlane
  · right
    have hh := Complex.abs_arg_le_pi_div_two_iff.mpr (SSLeafPow.pow23_mem hu)
    linarith [Real.pi_pos]
  · intro he
    have hh := SSLeafPow.pow32_pow23 hu
    rw [he] at hh
    have hz : SSLeafPow.pow32 0 = 0 := by norm_num [SSLeafPow.pow32]
    exact hne (hh.symm.trans hz)

/-- The rim--crossing overlap avoids both analytic singularities. -/
theorem crossing_rim_branches (C : SeamCollar B s) {τ υ θ : ℝ}
    {a b : Ambient} (ha : a ∈ crossingSrc C τ) (hb : b ∈ rimSrc C υ θ)
    (hab : C.Γ a = C.Γ b) :
    forwardNormal s.delta b ∈ Complex.slitPlane ∧
    ((rimChart C υ θ (C.Γ b)).val 0 : ℂ) +
      ((rimChart C υ θ (C.Γ b)).val 2 : ℂ) * Complex.I ∈ Complex.slitPlane := by
  obtain ⟨hz, _, _⟩ := C.inj a (crossingSrc_model C τ ha).1 b hb.1.1 hab
  have hne : forwardNormal s.delta b ≠ 0 := forwardNormal_ne_zero (by rw [hz]; exact ha.2.1)
  have hsec := forwardNormal_mem_sector C hb.1.1
  refine ⟨sector_mem_slitPlane hsec hne, ?_⟩
  rw [rimChart_apply_val C υ θ hb]
  change ((SSLeafPow.pow23 (forwardNormal s.delta b)).re : ℂ) +
    ((SSLeafPow.pow23 (forwardNormal s.delta b)).im : ℂ) * Complex.I ∈ Complex.slitPlane
  rw [Complex.re_add_im]
  exact pow23_sector_slit hsec hne

theorem crossing_rim_compat (C : SeamCollar B s) (τ υ θ : ℝ) :
    Compat (crossingPatch C τ).half (rimChart C υ θ) := by
  classical
  by_cases ho : ∃ (p : crossingSrc C τ) (q : rimSrc C υ θ), C.Γ p = C.Γ q
  · obtain ⟨p, q, hpq⟩ := ho
    obtain ⟨_, _, n, hn⟩ := C.inj p (crossingSrc_model C τ p.property).1 q q.property.1.1 hpq
    have hshift : ∀ {a b : Ambient}, a ∈ crossingSrc C τ → b ∈ rimSrc C υ θ →
        C.Γ a = C.Γ b → b = phaseShift n a := by
      intro a b ha hb hab
      obtain ⟨hz, hi, k, hk⟩ := C.inj a (crossingSrc_model C τ ha).1 b hb.1.1 hab
      have he : n = k := phase_integer_unique p.property.2.2 q.property.1.2 ha.2.2 hb.1.2 hn hk
      subst k
      apply Prod.ext
      · apply Complex.ext
        · simpa [phaseShift] using hk
        · simpa [phaseShift] using hi
      · exact hz
    apply compat_of_extensions_at (crossingPatch C τ).half (rimChart C υ θ)
      (rimFromCross n s.delta θ) (crossFromRim n s.delta)
    · intro x hx hy
      rw [crossing_source] at hx
      rw [rimChart_source] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      have hbase : phaseShift n (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ a)).val)) = b := by
        rw [crossing_apply_val C τ ha, AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply]
        exact (hshift ha hb hba.symm).symm
      have hl : ContDiffAt ℝ ∞ logMap ((crossingPatch C τ).half (C.Γ a)).val :=
        contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
          ((crossingPatch C τ).half_pos _))
      have ht := (contDiff_phaseShift n).contDiffAt.comp _ (ambientEquiv.symm.contDiff.contDiffAt.comp _ hl)
      have hf : ContDiffAt ℝ ∞ (forwardValueExt s.delta θ)
          (phaseShift n (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ a)).val))) := by
        rw [hbase]
        exact forwardValueExt_contDiffAt (rimSrc_normal_ne_zero C hb) hb.2.2
          (crossing_rim_branches C ha hb hba.symm).1
      exact hf.comp ((crossingPatch C τ).half (C.Γ a)).val
        (f := fun y : E4 => phaseShift n (ambientEquiv.symm (logMap y))) ht
    · intro x hx hy
      rw [rimChart_source] at hx
      rw [crossing_source] at hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      have hi := inverseModelExt_contDiffAt (δ := s.delta) (crossing_rim_branches C ha hb hab).2
      exact contDiff_expMap.contDiffAt.comp _
        (ambientEquiv.contDiff.contDiffAt.comp _ ((contDiff_phaseShift (-n)).contDiffAt.comp _ hi))
    · intro x hx hy
      rw [crossing_source] at hx
      rw [rimChart_source] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      change (rimChart C υ θ (C.Γ a)).val = forwardValueExt s.delta θ
        (phaseShift n (ambientEquiv.symm (logMap ((crossingPatch C τ).half (C.Γ a)).val)))
      rw [crossing_apply_val C τ ha, AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply,
        ← hshift ha hb hba.symm, ← hba, rimChart_apply_val C υ θ hb]
      rfl
    · intro x hx hy
      rw [rimChart_source] at hx
      rw [crossing_source] at hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      have hi : inverseModelExt s.delta (rimChart C υ θ (C.Γ b)).val = b := by
        rw [show rimChart C υ θ (C.Γ b) = rimValue C υ θ ⟨b, hb⟩ from rimChart_apply C υ θ ⟨b, hb⟩]
        exact inverseModel_rimValue C υ θ ⟨b, hb⟩
      change ((crossingPatch C τ).half (C.Γ b)).val = expMap (ambientEquiv
        (phaseShift (-n) (inverseModelExt s.delta (rimChart C υ θ (C.Γ b)).val)))
      rw [hi, ← hab, crossing_apply_val C τ ha, hshift ha hb hab]
      congr 2
      simp [phaseShift]
  · apply compat_of_disjoint
    rw [disjoint_left]
    intro x hx hy
    rw [crossing_source] at hx
    rw [rimChart_source] at hy
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqx⟩ := hy
    exact ho ⟨⟨p, hp⟩, ⟨q, hq⟩, hpx.trans hqx.symm⟩

end Poincare4D.SSRimCompat
