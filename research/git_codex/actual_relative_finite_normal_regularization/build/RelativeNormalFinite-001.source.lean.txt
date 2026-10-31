import RelativeNormalSard

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRelativeFiniteNormalRegularization
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

/-- Same-dimension actual surjective derivative, promoted without altering its map. -/
theorem derivative_equivalence (A : ℂ →L[ℝ] ℂ) (hs : Surjective A) :
    ∃ E : ℂ ≃L[ℝ] ℂ, E.toContinuousLinearMap = A := by
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective A.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  ext z
  rfl

theorem derivative_det_ne_zero (A : ℂ →L[ℝ] ℂ) (hs : Surjective A) :
    A.toLinearMap.det ≠ 0 := by
  obtain ⟨E,hE⟩ := derivative_equivalence A hs
  rw [←hE]
  exact E.toLinearEquiv.isUnit_det'.ne_zero

/-- A genuine IFT neighborhood isolates EVERY actual zero. The compact zero
fiber is closed in K; compactness plus these actual isolated neighborhoods
proves finiteness, including the empty fiber. -/
theorem compact_zero_finite (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℂ) (hK : IsCompact K)
    (hreg : ∀ z∈K,f z=0 → Surjective (fderiv ℝ f z)) :
    {z | z∈K ∧ f z=0}.Finite := by
  have hc : IsCompact (K ∩ f ⁻¹' ({0} : Set ℂ)) :=
    hK.inter_right (isClosed_singleton.preimage hf.continuous)
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  obtain ⟨E,hE⟩ := derivative_equivalence (fderiv ℝ f z) (hreg z hz.1 hz.2)
  have hd : HasFDerivAt f E.toContinuousLinearMap z := by
    rw [hE]
    exact (hf.differentiable (by simp) z).hasFDerivAt
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  have hzsrc : z∈e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e.source,e.open_source,?_⟩
  ext w
  constructor
  · rintro ⟨hw,hwK,hwf⟩
    apply mem_singleton_iff.mpr
    exact e.injOn hw hzsrc (hwf.trans hz.2.symm)
  · rintro rfl
    exact ⟨hzsrc,hz⟩

theorem perturbation_protected (h0 : ℂ → ℂ) (beta : ℂ → ℝ) (v z : ℂ)
    (hz : beta z=0) : fieldPerturbation h0 beta v z=h0 z := by
  simp only [fieldPerturbation,hz,zero_smul,sub_zero]

theorem perturbation_uniform_distance (h0 : ℂ → ℂ) (beta : ℂ → ℝ)
    (hbeta : ∀ z,0≤beta z ∧ beta z≤1) (v z : ℂ) :
    dist (fieldPerturbation h0 beta v z) (h0 z) ≤ ‖v‖ := by
  have he : fieldPerturbation h0 beta v z-h0 z= -(beta z • v) := by
    dsimp only [fieldPerturbation]
    abel
  rw [dist_eq_norm,he,norm_neg,norm_smul,Real.norm_of_nonneg (hbeta z).1]
  exact (mul_le_mul_of_nonneg_right (hbeta z).2 (norm_nonneg v)).trans_eq (one_mul ‖v‖)

end Poincare4D.ActualRelativeFiniteNormalRegularization
#print axioms Poincare4D.ActualRelativeFiniteNormalRegularization.compact_zero_finite
