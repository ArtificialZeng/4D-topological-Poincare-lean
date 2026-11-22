import H3CornerLocalInverse

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.H3.OriginalSheetPair (NativeChart ChartArc)

namespace Poincare4D.H3.OriginalCorner

variable {χ : NativeChart} {p q : Sphere2} {u v : ℂ}

theorem curve_smooth (A : ChartArc χ p q u v) : ContDiff ℝ ∞ A.curve := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hz : A.curve t ∈ χ.e.target := χ.target_eq ▸ (mem_univ _)
  have hsrc : χ.e.symm (A.curve t) ∈ χ.e.source := χ.e.toPartialEquiv.symm.mapsTo hz
  have h := ((χ.e.contMDiffOn.contMDiffAt (χ.e.open_source.mem_nhds hsrc)).comp t
    (A.native_smooth t)).contDiffAt
  have he : (fun s : ℝ => χ.e (χ.e.symm (A.curve s))) = A.curve := funext A.coordinates
  exact he ▸ h

theorem curve_regular (A : ChartArc χ p q u v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv A.curve t ≠ 0 := by
  intro h
  have hs := curve_smooth A
  have hf : fderiv ℝ A.curve t = 0 := by
    rw [((hs.differentiable (by simp) t).hasDerivAt).hasFDerivAt.fderiv]
    simp [h]
  have hM : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) A.curve t = 0 := by
    rw [mfderiv_eq_fderiv, hf]
    simp
  have hR := A.native_regular t ht
  rw [mfderiv_comp t (χ.inverse_smooth.mdifferentiable (by simp) _)
    (hs.contMDiff.mdifferentiable (by simp) _), hM, ContinuousLinearMap.comp_zero] at hR
  have hR' : Injective (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := hR
  exact zero_ne_one (@hR' 0 1 (by simp))

@[simp] theorem outwardParam_val (r : Bool) (s : unitInterval) :
    (outwardParam r s).val = outward r s.val := by cases r <;> rfl

@[simp] theorem outwardParam_zero (r : Bool) :
    outwardParam r 0 = if r then 1 else 0 := by cases r <;> simp [outwardParam]

theorem outward_smooth (r : Bool) : ContDiff ℝ ∞ (outward r) := by
  cases r
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

theorem velocity_start (γ : ℝ → ℂ) : velocity γ false = deriv γ 0 := rfl

theorem velocity_finish (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) :
    velocity γ true = -deriv γ 1 := by
  have hσ : HasDerivAt (outward true) (-1) 0 := by
    change HasDerivAt (fun x : ℝ => 1 - x) (-1) 0
    exact (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hγ' : HasDerivAt γ (deriv γ 1) (outward true 0) := by
    simpa [outward] using (hγ.differentiable (by simp) 1).hasDerivAt
  simpa [velocity] using (hγ'.scomp 0 hσ).deriv

theorem nativeRead_axis (A : ChartArc χ p q u v) (r : Bool) (s : unitInterval) :
    nativeRead χ A.curve r (s.val : ℂ) = A.arc (outwardParam r s) := by
  rw [A.param, outwardParam_val]
  simp [nativeRead, sourceMap]

theorem sourceMap_smooth (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (r : Bool) :
    ContDiff ℝ ∞ (sourceMap γ r) :=
  (hγ.comp ((outward_smooth r).comp Complex.reCLM.contDiff)).add
    (Complex.imCLM.contDiff.smul contDiff_const)

private def velocityEquiv (w : ℂ) (hw : w ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ((LinearEquiv.smulOfNeZero ℂ ℂ w hw).toContinuousLinearEquiv).restrictScalars ℝ

private theorem velocityEquiv_apply (w : ℂ) (hw : w ≠ 0) (z : ℂ) :
    velocityEquiv w hw z = z * w := by
  change w * z = z * w
  exact mul_comm _ _

private theorem sourceMap_derivative (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (r : Bool)
    (hw : velocity γ r ≠ 0) :
    HasFDerivAt (sourceMap γ r) (velocityEquiv (velocity γ r) hw).toContinuousLinearMap 0 := by
  have hs : ContDiff ℝ ∞ (γ ∘ outward r) := hγ.comp (outward_smooth r)
  have hγ' : HasDerivAt (γ ∘ outward r) (velocity γ r) (Complex.reCLM 0) := by
    simpa [velocity] using (hs.differentiable (by simp) 0).hasDerivAt
  have h := (hγ'.hasFDerivAt.comp (0 : ℂ) Complex.reCLM.hasFDerivAt).add
    ((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).smul_const (Complex.I * velocity γ r))
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro z
    change velocityEquiv (velocity γ r) hw z =
      z.re • velocity γ r + z.im • (Complex.I * velocity γ r)
    rw [velocityEquiv_apply]
    calc
      z * velocity γ r = (↑z.re + ↑z.im * Complex.I) * velocity γ r :=
        congrArg (fun a : ℂ => a * velocity γ r) (Complex.re_add_im z).symm
      _ = _ := by simp only [Complex.real_smul, add_mul, mul_assoc]

theorem nativeRead_continuous (A : ChartArc χ p q u v) (r : Bool) :
    Continuous (nativeRead χ A.curve r) :=
  χ.inverse_smooth.continuous.comp (sourceMap_smooth _ (curve_smooth A) r).continuous

theorem sourceTarget_holds : sourceTarget := by
  intro χ p q u v A r
  have hs := curve_smooth A
  have hv : velocity A.curve r ≠ 0 := by
    cases r
    · rw [velocity_start]
      exact curve_regular A ⟨le_rfl, zero_le_one⟩
    · rw [velocity_finish _ hs, neg_ne_zero]
      exact curve_regular A ⟨zero_le_one, le_rfl⟩
  let L := velocityEquiv (velocity A.curve r) hv
  have hd := sourceMap_derivative A.curve hs r hv
  obtain ⟨e, h0, _, he, _⟩ := smoothLocalInverse (sourceMap A.curve r) univ
    isOpen_univ (mem_univ 0) (sourceMap_smooth A.curve hs r).contDiffOn hd
  let E := e.trans χ.e.symm
  have hE : (0 : ℂ) ∈ E.source := by
    refine ⟨h0, ?_⟩
    change e 0 ∈ χ.e.target
    rw [χ.target_eq]
    exact mem_univ _
  refine ⟨⟨L, hd, velocityEquiv_apply _ hv, hv, E, hE, ?_, ?_⟩⟩
  · intro z
    change χ.e.symm (e z) = nativeRead χ A.curve r z
    rw [he]
    rfl
  · intro s
    change χ.e.symm (e (s.val : ℂ)) = _
    rw [he]
    exact nativeRead_axis A r s

end Poincare4D.H3.OriginalCorner
