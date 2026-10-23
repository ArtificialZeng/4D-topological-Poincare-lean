import OriginalNativeCleanColumnsTarget
import CleanBoundaryThreeColumnsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalNativeCleanColumns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCleanBoundaryThreeColumns

/-- A nonzero member of the original intersection line generates that
same line. No explicit nonzero scalar clock factor has to be guessed. -/
theorem span_eq_of_nonzero_mem
    {V : Type} [AddCommGroup V] [Module ℝ V] {u v : V}
    (hu : u ≠ 0) (hmem : u ∈ ℝ ∙ v) : ℝ ∙ v = ℝ ∙ u := by
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hmem
  have hk0 : k ≠ 0 := by
    intro hk0
    apply hu
    rw [hk0,zero_smul] at hk
    exact hk.symm
  have hv : v = k⁻¹ • u := by
    rw [←hk,smul_smul,inv_mul_cancel₀ hk0,one_smul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    have he : w = v := Set.mem_singleton_iff.mp hw
    rw [he,hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  · apply Submodule.span_le.mpr
    intro w hw
    exact (Set.mem_singleton_iff.mp hw) ▸ hmem

/-- The common derivative column is the correct generator of the actual
native intersection; the old arc generator need not be reparameterized. -/
theorem three_columns_of_old_arc_line
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : ℂ →L[ℝ] V) (v : V)
    (hA : Injective A) (hB : Injective B) (hshared : A 1 = B 1)
    (hline : A.range ⊓ B.range = ℝ ∙ v) :
    LinearIndependent ℝ (![A 1,A Complex.I,B Complex.I] : Fin 3 → V) := by
  have hn : A 1 ≠ 0 := by
    intro hz
    have h := hA (hz.trans (map_zero A).symm)
    exact one_ne_zero h
  have hm : A 1 ∈ A.range ⊓ B.range :=
    ⟨⟨1,rfl⟩,⟨1,hshared.symm⟩⟩
  rw [hline] at hm
  exact cleanBoundaryThreeColumnsTarget_holds V A B hA hB hshared
    (hline.trans (span_eq_of_nonzero_mem hn hm))

/-- An actual two-sided real-axis germ gives equality of the first native
columns. The ambient codomain is the original four-manifold, not a global
Euclidean retraction. -/
theorem common_real_column_of_germ
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (F G : ℂ → X) (t : ℝ)
    (hF : ContMDiffAt IPlane JFour ∞ F (t:ℂ))
    (hG : ContMDiffAt IPlane JFour ∞ G (t:ℂ))
    (he : (fun q : ℝ => F (q:ℂ)) =ᶠ[𝓝 t] (fun q : ℝ => G (q:ℂ))) :
    mfderiv IPlane JFour F (t:ℂ) (1:ℂ) =
      mfderiv IPlane JFour G (t:ℂ) (1:ℂ) := by
  let i : ℝ → ℂ := fun q => (q:ℂ)
  have hi : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ i := Complex.ofRealCLM.contDiff.contMDiff
  have hdi : mfderiv 𝓘(ℝ,ℝ) IPlane i t 1 = (1:ℂ) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (Complex.ofRealCLM : ℝ → ℂ) t 1 = (1:ℂ)
    rw [Complex.ofRealCLM.hasFDerivAt.fderiv]
    simp
  have hcF := DFunLike.congr_fun
    (mfderiv_comp t (hF.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))) 1
  have hcG := DFunLike.congr_fun
    (mfderiv_comp t (hG.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))) 1
  have hd : mfderiv 𝓘(ℝ,ℝ) JFour (F ∘ i) t 1 =
      mfderiv 𝓘(ℝ,ℝ) JFour (G ∘ i) t 1 := by
    exact congrArg (fun L => L 1) (he.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := JFour))
  have h := hcF.symm.trans (hd.trans hcG)
  change mfderiv IPlane JFour F (t:ℂ) (mfderiv 𝓘(ℝ,ℝ) IPlane i t 1) =
    mfderiv IPlane JFour G (t:ℂ) (mfderiv 𝓘(ℝ,ℝ) IPlane i t 1) at h
  rw [hdi] at h
  exact h

end Poincare4D.ActualOriginalNativeCleanColumns
