import B2SDiskCenters
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.B2S

/-- The normal-filling existence theorem needed before radius separation.
The three cited GPL theorems do not by themselves produce this record. -/
structure EuclideanNormalDisk (D : DiskInput E4) where
  F : ℂ → E4
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F
  boundary : ∀ z : Circle, F z.val = D.F z.val
  image_in : F '' Metric.closedBall 0 1 ⊆ D.V \ D.A
  immersion : ∀ z ∈ Metric.closedBall (0:ℂ) 1,
    Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z)
  doubles : {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧
    zw.1 ≠ zw.2 ∧ F zw.1 = F zw.2}.Finite

def EuclideanNormalFillingInput : Prop :=
  ∀ D : DiskInput E4, Nonempty (EuclideanNormalDisk D)

/-- Needed planar source-flow supplier. This is an explicit hypothesis, not
imported from the four-dimensional target-isotopy library. -/
def FiniteSourceShiftInput : Prop := ∀ (n : ℕ) (p q : Fin n → ℂ),
  (∀ i, ‖p i‖ < 1) → (∀ i, ‖q i‖ < 1) →
  ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℂ, ‖b‖ < δ →
    ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (K : Set ℂ),
      IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧
      (∀ z ∉ K, ψ z = z) ∧
      (∀ z : ℂ, ‖ψ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z : Circle, ψ z.val = z.val) ∧
      (∀ i, ψ (p i) = p i-b ∧ ψ (q i) = q i-b)

structure RadiusReparam {D : DiskInput E4} (N : EuclideanNormalDisk D) where
  ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ
  disk : ∀ z : ℂ, ‖ψ z‖ ≤ 1 ↔ ‖z‖ ≤ 1
  boundary : ∀ z : Circle, ψ z.val = z.val
  separates : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → z ≠ w →
    N.F z = N.F w → ‖ψ z‖ ≠ ‖ψ w‖

theorem disk_diffeo_derivative_injective
    (ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (z : ℂ) :
    Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ z) := by
  have hf := ψ.contMDiff.mdifferentiable (by simp)
  have hg := ψ.symm.contMDiff.mdifferentiable (by simp)
  have hc := mfderiv_comp z (hg (ψ z)) (hf z)
  have he : (ψ.symm ∘ ψ : ℂ → ℂ) = id := funext ψ.symm_apply_apply
  rw [he,mfderiv_id] at hc
  intro v w hvw
  have h := congrArg (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ.symm (ψ z)) hvw
  change ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ.symm (ψ z)).comp
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ z)) v =
    ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ.symm (ψ z)).comp
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ z)) w at h
  rw [← hc] at h
  exact h

/-- Once a generic normal filling and its source reparametrization are supplied,
all the frozen Euclidean radial-disk output is constructed on the SAME filling. -/
def radialDiskOfReparam {D : DiskInput E4} (N : EuclideanNormalDisk D)
    (T : RadiusReparam N) : RadialDisk D := by
  let G : ℂ → E4 := N.F ∘ T.ψ.symm
  have hdisk (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖T.ψ.symm z‖ ≤ 1 :=
    (T.disk _).mp (by simpa using hz)
  have hsep : RadialSeparation G := by
    intro z w hz hw he hn
    by_cases heq : T.ψ.symm z = T.ψ.symm w
    · simpa using congrArg T.ψ heq
    · have hne := T.separates _ _ (hdisk z hz) (hdisk w hw) heq he
      apply False.elim
      exact hne (by simpa using hn)
  refine { G := G, smooth := ?_, boundary := ?_, image_in := ?_, immersion := ?_, rings := ?_ }
  · exact N.smooth.comp (T.ψ.symm.contMDiff)
  · intro z
    have hz : T.ψ.symm z.val = z.val := by
      have h := congrArg T.ψ.symm (T.boundary z)
      simpa using h.symm
    change N.F (T.ψ.symm z.val) = D.F z.val
    rw [hz,N.boundary]
  · rintro _ ⟨z,hz,rfl⟩
    have hz' : ‖T.ψ.symm z‖ ≤ 1 := hdisk z (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
    apply N.image_in
    refine ⟨T.ψ.symm z,?_,rfl⟩
    simpa [Metric.mem_closedBall,dist_zero_right] using hz'
  · intro z hz
    have hz' : ‖T.ψ.symm z‖ ≤ 1 := hdisk z (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
    have hm : T.ψ.symm z ∈ Metric.closedBall (0:ℂ) 1 := by
      simpa [Metric.mem_closedBall,dist_zero_right] using hz'
    have hF := N.smooth.mdifferentiable (by simp)
    have hψ := T.ψ.symm.contMDiff.mdifferentiable (by simp)
    change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) (N.F ∘ T.ψ.symm) z)
    rw [mfderiv_comp z (hF _) (hψ z)]
    exact (N.immersion _ hm).comp (disk_diffeo_derivative_injective T.ψ.symm z)
  · intro r hr hr1
    exact rings_injective_of_radial_separation hsep hr hr1
end Poincare4D.B2S
