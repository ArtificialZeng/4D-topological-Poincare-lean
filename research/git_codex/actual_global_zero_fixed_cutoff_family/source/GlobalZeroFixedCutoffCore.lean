import GlobalZeroFixedCutoffTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalZeroFixedCutoffFamily
open Set Function Filter Metric Topology
open scoped ContDiff

lemma cutoff_time_mem {chi : ℂ → ℝ} (hchi : ∀ z,chi z ∈ Icc (0:ℝ) 1)
    (s : ℝ) (z : ℂ) : Real.smoothTransition s * chi z ∈ Icc (0:ℝ) 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg s) (hchi z).1,
    (mul_le_of_le_one_left (hchi z).1 (Real.smoothTransition.le_one s)).trans (hchi z).2⟩

/-- GLOBAL time-zero identity supplies literal identity at every source outside
closed support, without any regularity hypothesis on Phi there. -/
lemma cutoff_outside_support (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (hStart : ∀ p,Phi (0,p) = p) (s : ℝ) (p : ℂ × ℂ) (hp : p.1 ∉ tsupport chi) :
    globalCutoffFamily Phi chi (s,p) = p := by
  unfold globalCutoffFamily
  rw [image_eq_zero_of_notMem_tsupport hp,mul_zero,hStart]

/-- A real JOINT identity neighborhood, obtained from zero-cutoff neighborhood. -/
lemma cutoff_joint_identity_germ (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (hStart : ∀ p,Phi (0,p) = p) (q : ℝ × (ℂ × ℂ)) (hq : q.2.1 ∉ tsupport chi) :
    globalCutoffFamily Phi chi =ᶠ[𝓝 q] Prod.snd := by
  have hsrc : Tendsto (fun v : ℝ × (ℂ × ℂ) => v.2.1) (𝓝 q) (𝓝 q.2.1) :=
    (continuous_snd.fst).continuousAt
  filter_upwards [hsrc.eventually (notMem_tsupport_iff_eventuallyEq.mp hq)] with v hv
  change Phi (Real.smoothTransition v.1 * chi v.2.1,v.2) = v.2
  change chi v.2.1 = 0 at hv
  rw [hv,mul_zero,hStart]

lemma cutoff_slice_identity_germ (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (hStart : ∀ p,Phi (0,p) = p) (s : ℝ) (p : ℂ × ℂ) (hp : p.1 ∉ tsupport chi) :
    (fun v => globalCutoffFamily Phi chi (s,v)) =ᶠ[𝓝 p] id := by
  have hh := cutoff_joint_identity_germ Phi chi hStart (s,p) hp
  exact hh.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt

lemma cutoff_exterior_fderiv (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (hStart : ∀ p,Phi (0,p) = p) (s : ℝ) (p : ℂ × ℂ) (hp : p.1 ∉ tsupport chi) :
    fderiv ℝ (fun v => globalCutoffFamily Phi chi (s,v)) p =
      ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  rw [(cutoff_slice_identity_germ Phi chi hStart s p hp).fderiv_eq,fderiv_id]

/-- Smooth composition INSIDE O and the actual identity germ OUTSIDE closed
support cover the whole source. Phi is never declared smooth outside O. -/
lemma cutoff_joint_smooth (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (J : Set ℝ) (O : Set ℂ) (rho : ℝ) (hJ : IsOpen J) (hIJ : Icc (0:ℝ) 1 ⊆ J)
    (hO : IsOpen O)
    (hPhi : ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    (hStart : ∀ p,Phi (0,p) = p) (hSmooth : ContDiff ℝ ∞ chi)
    (hchi : ∀ z,chi z ∈ Icc (0:ℝ) 1) (hSupport : tsupport chi ⊆ O) :
    ContDiffOn ℝ ∞ (globalCutoffFamily Phi chi) (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho)) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hz : q.2.1 ∈ O
  · have hmem : (Real.smoothTransition q.1 * chi q.2.1,q.2) ∈
        J ×ˢ (O ×ˢ ball (0:ℂ) rho) := ⟨hIJ (cutoff_time_mem hchi q.1 q.2.1),hz,hq.2.2⟩
    have hLocal := hPhi.contDiffAt ((hJ.prod (hO.prod isOpen_ball)).mem_nhds hmem)
    have hs : ContDiff ℝ ∞ (fun v : ℝ × (ℂ × ℂ) =>
        (Real.smoothTransition v.1 * chi v.2.1,v.2)) :=
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hSmooth.comp (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd
    exact hLocal.comp q hs.contDiffAt
  · exact contDiffAt_snd.congr_of_eventuallyEq
      (cutoff_joint_identity_germ Phi chi hStart q (fun hh => hz (hSupport hh)))

lemma cutoff_global_zero (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (J : Set ℝ) (O : Set ℂ) (hIJ : Icc (0:ℝ) 1 ⊆ J)
    (hZero : ∀ t ∈ J,∀ z ∈ O,Phi (t,(z,0)) = (z,0))
    (hStart : ∀ p,Phi (0,p) = p) (hchi : ∀ z,chi z ∈ Icc (0:ℝ) 1)
    (hSupport : tsupport chi ⊆ O) (s : ℝ) (z : ℂ) :
    globalCutoffFamily Phi chi (s,(z,0)) = (z,0) := by
  by_cases hz : z ∈ O
  · exact hZero _ (hIJ (cutoff_time_mem hchi s z)) z hz
  · exact cutoff_outside_support Phi chi hStart s (z,0) (fun hh => hz (hSupport hh))

lemma cutoff_global_start (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (hStart : ∀ p,Phi (0,p) = p) (p : ℂ × ℂ) :
    globalCutoffFamily Phi chi (0,p) = p := by
  unfold globalCutoffFamily
  rw [Real.smoothTransition.zero,zero_mul,hStart]

lemma cutoff_finish_on_one (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (p : ℂ × ℂ) (hp : chi p.1 = 1) :
    globalCutoffFamily Phi chi (1,p) = Phi (1,p) := by
  unfold globalCutoffFamily
  rw [Real.smoothTransition.one,hp,mul_one]

theorem globalZeroFixedCutoffFamilyTarget_holds : globalZeroFixedCutoffFamilyTarget := by
  intro Phi chi J O rho hJ hIJ hO _hRho hPhi hZero hStart hSmooth hchi hSupport
  exact {
    joint_smooth := cutoff_joint_smooth Phi chi J O rho hJ hIJ hO hPhi hStart hSmooth hchi hSupport
    zero := cutoff_global_zero Phi chi J O hIJ hZero hStart hchi hSupport
    start := cutoff_global_start Phi chi hStart
    outside_support := cutoff_outside_support Phi chi hStart
    joint_identity_germ := cutoff_joint_identity_germ Phi chi hStart
    slice_identity_germ := cutoff_slice_identity_germ Phi chi hStart
    exterior_fderiv := cutoff_exterior_fderiv Phi chi hStart
    finish_on_one := cutoff_finish_on_one Phi chi
  }

/-- Exterior O points have identity derivative by the same actual cutoff germ. -/
lemma cutoff_fderiv_outside_open (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (O : Set ℂ) (hSupport : tsupport chi ⊆ O) (hStart : ∀ p,Phi (0,p) = p)
    (s : ℝ) (p : ℂ × ℂ) (hp : p.1 ∉ O) :
    fderiv ℝ (fun v => globalCutoffFamily Phi chi (s,v)) p =
      ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
  cutoff_exterior_fderiv Phi chi hStart s p (fun hh => hp (hSupport hh))

lemma cutoff_finish_eq_K (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (K : ℂ × ℂ → ℂ × ℂ) (p : ℂ × ℂ) (hchi : chi p.1 = 1) (hK : Phi (1,p) = K p) :
    globalCutoffFamily Phi chi (1,p) = K p :=
  (cutoff_finish_on_one Phi chi p hchi).trans hK

end Poincare4D.ActualGlobalZeroFixedCutoffFamily
#print axioms Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget_holds
