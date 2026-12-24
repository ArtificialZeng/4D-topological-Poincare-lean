import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricAlexander
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalLocalExtension

noncomputable section

/-! An actual real-time Alexander family for the original supported local
extension. This consumer preserves its exact embedding parameter space and
its exhibited inclusion parameter. No displacement estimate or isotopy is
an additional input. -/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace EdwardsKirbyPeriodization

/-- The actual existing local extension, rescaled by the reference operation. -/
def originalLocalExtensionAlexander (h : originalExtensionNeighborhood) (t : ℝ) :
    AlphaFourSpace ≃ₜ AlphaFourSpace := (originalLocalExtension h).rescale t

/-- The original parameter space has the actual inclusion as a witness. -/
theorem originalLocalExtensionAlexander_parameter_nonempty :
    Nonempty originalExtensionNeighborhood :=
  ⟨⟨alphaEmbeddingInclusion, originalInclusion_mem_extensionNeighborhood⟩⟩

/-- Uniform bound 6 is forced by the already constructed cube support. -/
theorem originalLocalExtension_bound_six (h : originalExtensionNeighborhood)
    (x : AlphaFourSpace) : ‖originalLocalExtension h x - x‖ ≤ 6 :=
  (originalLocalExtension h).norm_sub_le_six_of_fixed_outside_cube_three
    (originalLocalExtension_outside h).1 x

/-- Joint continuity in the original embedding, real time, and point,
including every point at time zero. -/
theorem continuous_originalLocalExtensionAlexander : Continuous
    (fun q : originalExtensionNeighborhood × ℝ × AlphaFourSpace =>
      originalLocalExtensionAlexander q.1 q.2.1 q.2.2) :=
  Homeomorph.continuous_parametric_rescale originalLocalExtension
    continuous_originalLocalExtension originalLocalExtension_bound_six

theorem continuous_originalLocalExtensionAlexander_symm : Continuous
    (fun q : originalExtensionNeighborhood × ℝ × AlphaFourSpace =>
      (originalLocalExtensionAlexander q.1 q.2.1).symm q.2.2) :=
  Homeomorph.continuous_parametric_rescale_symm originalLocalExtension
    continuous_originalLocalExtension_symm originalLocalExtension_bound_six

@[simp] theorem originalLocalExtensionAlexander_zero (h : originalExtensionNeighborhood) :
    originalLocalExtensionAlexander h 0 = Homeomorph.refl AlphaFourSpace :=
  (originalLocalExtension h).rescale_zero

@[simp] theorem originalLocalExtensionAlexander_one (h : originalExtensionNeighborhood) :
    originalLocalExtensionAlexander h 1 = originalLocalExtension h :=
  (originalLocalExtension h).rescale_one

/-- The original inclusion parameter remains the identity at every real time. -/
@[simp] theorem originalLocalExtensionAlexander_inclusion (t : ℝ) :
    originalLocalExtensionAlexander
      ⟨alphaEmbeddingInclusion, originalInclusion_mem_extensionNeighborhood⟩ t =
        Homeomorph.refl AlphaFourSpace :=
  Homeomorph.parametric_rescale_identity_parameter originalLocalExtension _
    originalLocalExtension_inclusion t

/-- The literal reference formula is retained away from time zero. -/
theorem originalLocalExtensionAlexander_apply_of_ne_zero
    (h : originalExtensionNeighborhood) {t : ℝ} (ht : t ≠ 0) (x : AlphaFourSpace) :
    originalLocalExtensionAlexander h t x = t • originalLocalExtension h (t⁻¹ • x) :=
  (originalLocalExtension h).rescale_apply_of_ne_zero ht x

theorem originalLocalExtensionAlexander_bound (h : originalExtensionNeighborhood)
    (t : ℝ) (x : AlphaFourSpace) :
    ‖originalLocalExtensionAlexander h t x - x‖ ≤ |t| * 6 :=
  (originalLocalExtension h).norm_rescale_sub_le (originalLocalExtension_bound_six h) t x

theorem originalLocalExtensionAlexander_symm_bound (h : originalExtensionNeighborhood)
    (t : ℝ) (x : AlphaFourSpace) :
    ‖(originalLocalExtensionAlexander h t).symm x - x‖ ≤ |t| * 6 := by
  change ‖((originalLocalExtension h).rescale t).symm x - x‖ ≤ |t| * 6
  rw [Homeomorph.rescale_symm]
  exact (originalLocalExtension h).symm.norm_rescale_sub_le
    ((originalLocalExtension h).norm_symm_sub_le_of_bound
      (originalLocalExtension_bound_six h)) t x

/-- Both directions fix the complement of the original open three-cube
throughout the unit time interval. -/
theorem originalLocalExtensionAlexander_outside (h : originalExtensionNeighborhood)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    EqOn (originalLocalExtensionAlexander h t) id {x | ∀ i, |x i| < 3}ᶜ ∧
      EqOn (originalLocalExtensionAlexander h t).symm id {x | ∀ i, |x i| < 3}ᶜ := by
  have hf : EqOn (originalLocalExtension h) id (Metric.ball (0 : AlphaFourSpace) 3)ᶜ := by
    rw [Homeomorph.ball_three_eq_open_cube_four]
    exact (originalLocalExtension_outside h).1
  have he := (originalLocalExtension h).rescale_fixed_outside_ball_of_mem_Icc
    (by norm_num : (0 : ℝ) ≤ 3) hf ht
  rwa [Homeomorph.ball_three_eq_open_cube_four] at he

/-- The real-time family begins at the identity and ends at exactly the
original local extension, with the original nonempty parameter and support. -/
theorem exists_original_local_extension_alexander :
    ∃ A : originalExtensionNeighborhood → ℝ → (AlphaFourSpace ≃ₜ AlphaFourSpace),
      (∀ h t, A h t = (originalLocalExtension h).rescale t) ∧
      Continuous (fun q : originalExtensionNeighborhood × ℝ × AlphaFourSpace =>
        A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : originalExtensionNeighborhood × ℝ × AlphaFourSpace =>
        (A q.1 q.2.1).symm q.2.2) ∧
      (∀ h, A h 0 = Homeomorph.refl AlphaFourSpace) ∧
      (∀ h, A h 1 = originalLocalExtension h) ∧
      (∀ t, A ⟨alphaEmbeddingInclusion, originalInclusion_mem_extensionNeighborhood⟩ t =
        Homeomorph.refl AlphaFourSpace) ∧
      (∀ h t x, ‖A h t x - x‖ ≤ |t| * 6) ∧
      (∀ h t x, ‖(A h t).symm x - x‖ ≤ |t| * 6) ∧
      (∀ h t, t ∈ Icc (0 : ℝ) 1 →
        EqOn (A h t) id {x | ∀ i, |x i| < 3}ᶜ ∧
        EqOn (A h t).symm id {x | ∀ i, |x i| < 3}ᶜ) :=
  ⟨originalLocalExtensionAlexander, fun _ _ => rfl,
    continuous_originalLocalExtensionAlexander, continuous_originalLocalExtensionAlexander_symm,
    originalLocalExtensionAlexander_zero, originalLocalExtensionAlexander_one,
    originalLocalExtensionAlexander_inclusion, originalLocalExtensionAlexander_bound,
    originalLocalExtensionAlexander_symm_bound,
    fun h _ ht => originalLocalExtensionAlexander_outside h ht⟩

end EdwardsKirbyPeriodization
