import I3CFoldDisk

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def reflectedDisk (a : E) : E → E := recenterDisk a ∘ foldDisk

theorem reflectedDisk_maps {a : E} (ha : ‖a‖ < 1/2) :
    MapsTo (reflectedDisk a) univ (closedBall 0 1) :=
  (recenterDisk_maps ha).comp foldDisk_maps

theorem reflectedDisk_disk_bijOn {a : E} (ha : ‖a‖ < 1/2) :
    BijOn (reflectedDisk a) (closedBall 0 1) (closedBall 0 1) := by
  refine ⟨(reflectedDisk_maps ha).mono_left (subset_univ _),?_,?_⟩
  · exact (recenterDisk_injOn ha).comp foldDisk_injOn (foldDisk_maps.mono_left (subset_univ _))
  · exact (recenterDisk_surjOn ha).comp foldDisk_surjOn

theorem reflectedDisk_circle (a : E) {z : E} (hz : ‖z‖ = 1) : reflectedDisk a z = z := by
  change recenterDisk a (foldDisk z) = z
  rw [foldDisk_circle hz,recenterDisk_circle a hz]

theorem reflectedDisk_norm_lt_one_iff {a : E} (ha : ‖a‖ < 1/2) {z : E} :
    ‖reflectedDisk a z‖ < 1 ↔ ‖z‖ ≠ 1 := by
  constructor
  · intro h he
    exact h.ne (by rw [reflectedDisk_circle a he,he])
  · intro h
    exact recenterDisk_inside ha (lt_of_le_of_ne (foldDisk_norm_le_one z)
      (fun h' => h ((foldDisk_norm_eq_one z).mp h')))

theorem reflectedDisk_smooth (a : E) : ContDiff ℝ ∞ (reflectedDisk a) :=
  (recenterDisk_smooth a).comp foldDisk_smooth

theorem reflectedDisk_fderiv (a z : E) :
    fderiv ℝ (reflectedDisk a) z =
      (fderiv ℝ (recenterDisk a) (foldDisk z)).comp (fderiv ℝ foldDisk z) :=
  fderiv_comp z ((recenterDisk_smooth a).differentiable (by simp) (foldDisk z))
    (foldDisk_smooth.differentiable (by simp) z)

theorem reflected_scalar_fderiv {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    {a : E} (ha : ‖a‖ < 1/2) (z : E) :
    fderiv ℝ (f ∘ reflectedDisk a) z =
      (fderivWithin ℝ f (closedBall 0 1) (reflectedDisk a z)).comp
        (fderiv ℝ (reflectedDisk a) z) := by
  have hD := (hf _ (reflectedDisk_maps ha (mem_univ z))).differentiableWithinAt (by simp)
  have hI := (reflectedDisk_smooth a).differentiable (by simp) z
  exact ((hD.hasFDerivWithinAt.comp z hI.hasFDerivAt.hasFDerivWithinAt
    (reflectedDisk_maps ha)).hasFDerivAt univ_mem).fderiv

theorem reflected_level_regular {f : E → ℝ} {c : ℝ}
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hi : ∀ x ∈ ball (0 : E) 1, f x = c → fderiv ℝ f x ≠ 0)
    (ht : ∀ x, ‖x‖ = 1 → f x = c →
      ∃ v, inner ℝ x v = 0 ∧ fderivWithin ℝ f (closedBall 0 1) x v ≠ 0)
    {a : E} (ha : ‖a‖ < 1/2) (z : E) (hz : f (reflectedDisk a z) = c) :
    fderiv ℝ (f ∘ reflectedDisk a) z ≠ 0 := by
  rw [reflected_scalar_fderiv hf ha,reflectedDisk_fderiv]
  by_cases h : ‖z‖ = 1
  · have he := reflectedDisk_circle a h
    obtain ⟨v,hv,hNz⟩ := ht z h (he ▸ hz)
    have hFold : fderiv ℝ foldDisk z v = v := by
      rw [foldDisk_fderiv,hv,h]; norm_num
    have hShift : fderiv ℝ (recenterDisk a) (foldDisk z) v = v := by
      rw [foldDisk_circle h,recenterDisk_fderiv,hv]; simp
    intro hZero
    apply hNz
    have hh := DFunLike.congr_fun hZero v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hFold,hShift,he] at hh
    exact hh
  · have hNative := mem_ball_zero_iff.mpr ((reflectedDisk_norm_lt_one_iff ha).mpr h)
    have hDeriv := hi _ hNative hz
    have hDiffSet := mem_of_superset (isOpen_ball.mem_nhds hNative) ball_subset_closedBall
    rw [fderivWithin_of_mem_nhds hDiffSet]
    have hRank : Injective ((fderiv ℝ (recenterDisk a) (foldDisk z)).comp (fderiv ℝ foldDisk z)) :=
      (recenterDisk_rank ha (foldDisk_norm_le_one z)).comp (foldDisk_rank h)
    have hSurj := LinearMap.surjective_of_injective (f := ((fderiv ℝ (recenterDisk a) (foldDisk z)).comp
      (fderiv ℝ foldDisk z)).toLinearMap) hRank
    intro hZero
    apply hDeriv
    ext v
    obtain ⟨w,hw⟩ := hSurj v
    have hh := DFunLike.congr_fun hZero w
    change (fderiv ℝ f (reflectedDisk a z)) (((fderiv ℝ (recenterDisk a) (foldDisk z)).comp
      (fderiv ℝ foldDisk z)) w) = 0 at hh
    exact hw ▸ hh

theorem reflected_level_radial_kernel {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    {a : E} (ha : ‖a‖ < 1/2) {z : E} (hz : ‖z‖ = 1) :
    fderiv ℝ (f ∘ reflectedDisk a) z z = 0 := by
  rw [reflected_scalar_fderiv hf ha,reflectedDisk_fderiv]
  simp [foldDisk_fderiv_radial_zero hz]

theorem choose_reflected_disk_center {f : E → ℝ} {c : ℝ}
    (hreg : f 0 = c → fderiv ℝ f 0 ≠ 0) :
    ∃ a, ‖a‖ < 1/2 ∧ f a ≠ c := by
  by_contra! h
  have he : f =ᶠ[𝓝 (0:E)] fun _ => c := by
    filter_upwards [ball_mem_nhds (0:E) (by norm_num : (0:ℝ) < 1/2)] with a ha
    exact h a (mem_ball_zero_iff.mp ha)
  exact hreg (h 0 (by simp)) (by rw [he.fderiv_eq]; simp)

theorem reflected_level_compact {f : E → ℝ} {c : ℝ}
    (hf : ContinuousOn f (closedBall 0 1)) {a : E} (ha : ‖a‖ < 1/2) (hOut : f a ≠ c) :
    IsCompact {z | f (reflectedDisk a z) = c} := by
  have hF : Continuous (f ∘ reflectedDisk a) := continuousOn_univ.mp
    (hf.comp (reflectedDisk_smooth a).continuous.continuousOn (reflectedDisk_maps ha))
  have hCl : IsClosed {z | f (reflectedDisk a z) = c} :=
    (isClosed_singleton (x := c)).preimage (f := f ∘ reflectedDisk a) hF
  have hT : ContinuousWithinAt (f ∘ recenterDisk a) (closedBall 0 1) 0 :=
    (hf.comp (recenterDisk_smooth a).continuous.continuousOn (recenterDisk_maps ha)) 0
      (mem_closedBall_self zero_le_one)
  have hAt : (f ∘ recenterDisk a) 0 ∈ ({c} : Set ℝ)ᶜ := by
    simpa [recenterDisk,Function.comp_apply] using hOut
  have hN : (f ∘ recenterDisk a) ⁻¹' ({c} : Set ℝ)ᶜ ∈ 𝓝[closedBall (0:E) 1] 0 :=
    hT (isClosed_singleton.isOpen_compl.mem_nhds hAt)
  obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hN
  apply (isCompact_closedBall (0:E) (2/r+1)).of_isClosed_subset hCl
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  by_contra! h
  have hz₀ : 0 < ‖z‖ := (by positivity : 0 < 2/r+1).trans h
  have hsmall : ‖foldDisk z‖ < r := (foldDisk_norm_le_inverse hz₀).trans_lt (by
    rw [div_lt_iff₀ hz₀]
    have hm := mul_lt_mul_of_pos_left h hr
    rw [mul_add,mul_div_cancel₀ _ hr.ne'] at hm
    linarith)
  exact hsub ⟨mem_ball_zero_iff.mpr hsmall,foldDisk_maps (mem_univ z)⟩ hz

end Poincare4D.H1.Handle.I3C
