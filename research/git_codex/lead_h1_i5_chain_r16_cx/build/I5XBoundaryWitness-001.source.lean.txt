import I5XBoundaryWitnessModel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def xcoord (i : Fin 2) : Disk 2 →L[ℝ] ℝ := EuclideanSpace.proj i
private def u₀ : Disk 2 := EuclideanSpace.single 0 1
private def u₁ : Disk 2 := EuclideanSpace.single 1 1
private def v₁ : Euclidean4 := EuclideanSpace.single 1 1
private def v₂ : Euclidean4 := EuclideanSpace.single 2 1
private def mid : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

private def footprint (z : Disk 2) : Euclidean4 :=
  (xcoord 0 z)^3 • v₁ + (xcoord 1 z) • v₂

private theorem footprint_smooth : ContDiff ℝ ∞ footprint :=
  (((xcoord 0).contDiff.pow 3).smul contDiff_const).add ((xcoord 1).contDiff.smul contDiff_const)

private theorem footprint_injective : Injective footprint := by
  intro z z' he
  have hx := congrArg (witnessCoord 1) he
  have hy := congrArg (witnessCoord 2) he
  have ha : (xcoord 0 z)^3 = (xcoord 0 z')^3 := by
    simpa [footprint, witnessCoord, v₁, v₂, PiLp.single_apply] using hx
  have hb : xcoord 1 z = xcoord 1 z' := by
    simpa [footprint, witnessCoord, v₁, v₂, PiLp.single_apply] using hy
  have hh := (Odd.strictMono_pow (R := ℝ) (show Odd 3 by decide)).injective ha
  ext i
  fin_cases i
  · exact hh
  · exact hb

private def witnessCircleMap (z : Disk 2) : W witnessU := witnessPoint (footprint z, mid)

private theorem witnessCircle_smooth : ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ witnessCircleMap :=
  witnessPoint_smooth.comp (footprint_smooth.contMDiff.prodMk contMDiff_const)

def singularBoundaryCircle : I5C.EmbeddedFrontierCircle witnessTail univ where
  map := witnessCircleMap
  smooth := witnessCircle_smooth
  injOn := by
    intro z _ z' _ he
    exact footprint_injective (congrArg (fun w : W witnessU => w.val.1) he)
  in_frontier := by
    rintro _ ⟨z, -, rfl⟩
    rw [neat_frontier_eq boundaryWitnessNeat]
    change witnessCoord 0 (footprint z) = 0
    simp [footprint, witnessCoord, v₁, v₂, PiLp.single_apply]
  in_band := subset_univ _
  in_interior := by
    rintro _ ⟨z, -, rfl⟩ (⟨p, hp⟩ | ⟨p, hp⟩)
    · have hh := congrArg (fun w : W witnessU => (w.val.2 : ℝ)) hp
      change 0 = (1 / 2 : ℝ) at hh
      norm_num at hh
    · have hh := congrArg (fun w : W witnessU => (w.val.2 : ℝ)) hp
      change 1 = (1 / 2 : ℝ) at hh
      norm_num at hh

private def circleArc (t : ℝ) : Disk 2 := Real.sin t • u₀ + Real.cos t • u₁

private theorem circleArc_smooth : ContDiff ℝ ∞ circleArc :=
  (Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

private theorem circleArc_sphere (t : ℝ) : circleArc t ∈ sphere 0 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [circleArc, u₀, u₁, PiLp.single_apply, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]

private theorem circleArc_derivative_ne :
    mfderiv 𝓘(ℝ) 𝓘(ℝ,Disk 2) circleArc 0 ≠ 0 := by
  have h : HasDerivAt circleArc u₀ 0 := by
    change HasDerivAt ((fun t : ℝ => Real.sin t • u₀) + (fun t : ℝ => Real.cos t • u₁)) u₀ 0
    simpa using ((Real.hasDerivAt_sin 0).smul_const u₀).add
      ((Real.hasDerivAt_cos 0).smul_const u₁)
  intro hzero
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv] at hzero
  let e₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)
  let e₁ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (circleArc 0)
  have he := DFunLike.congr_fun hzero (e₀.symm (1 : ℝ))
  change e₁.symm ((ContinuousLinearMap.toSpanSingleton ℝ u₀) (e₀ (e₀.symm 1))) = 0 at he
  have hbad : e₁.symm u₀ = e₁.symm 0 := by simpa using he
  have hA := e₁.symm.injective hbad
  have hh := congrArg (xcoord 0) hA
  norm_num [xcoord, u₀, PiLp.single_apply] at hh

private theorem singularBoundary_derivative :
    mfderiv 𝓘(ℝ) nativeModel (singularBoundaryCircle.map ∘ circleArc) 0 = 0 := by
  let p : ℝ → Euclidean4 := footprint ∘ circleArc
  have hp : ContDiff ℝ ∞ p := footprint_smooth.comp circleArc_smooth
  have hEq : p = fun t => (Real.sin t)^3 • v₁ + Real.cos t • v₂ := by
    funext t
    simp [p, footprint, circleArc, xcoord, u₀, u₁, PiLp.single_apply]
  have hpZero : HasDerivAt p 0 0 := by
    rw [hEq]
    change HasDerivAt ((fun t : ℝ => (Real.sin t)^3 • v₁) + (fun t : ℝ => Real.cos t • v₂)) 0 0
    simpa using (((Real.hasDerivAt_sin 0).pow 3).smul_const v₁).add
      ((Real.hasDerivAt_cos 0).smul_const v₂)
  have hpe : mfderiv 𝓘(ℝ) 𝓘(ℝ,Euclidean4) p 0 = 0 := by
    rw [mfderiv_eq_fderiv, hpZero.hasFDerivAt.fderiv]
    ext t
    simp
  let q (t : ℝ) : Euclidean4 × unitInterval := (p t, mid)
  have hq : ContMDiff 𝓘(ℝ) witnessCylinderModel ∞ q :=
    hp.contMDiff.prodMk contMDiff_const
  have hq0 : mfderiv 𝓘(ℝ) witnessCylinderModel q 0 = 0 := by
    change mfderiv 𝓘(ℝ) witnessCylinderModel (fun t => (p t, mid)) 0 = 0
    have hm : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (fun _ : ℝ => mid) 0 :=
      (show ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun _ : ℝ => mid) 0 from contMDiffAt_const).mdifferentiableAt (by simp)
    rw [mfderiv_prodMk (hp.contMDiff.mdifferentiableAt (by simp)) hm, hpe, mfderiv_const]
    ext t <;> rfl
  have hm : singularBoundaryCircle.map ∘ circleArc = witnessPoint ∘ q := rfl
  rw [hm, mfderiv_comp 0 (witnessPoint_smooth.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp)), hq0]
  exact ContinuousLinearMap.comp_zero _

private theorem singularBoundary_contracts :
    ∃ F : (singularBoundaryCircle.loop.map continuous_subtype_val).Homotopy
        (Path.refl singularBoundaryCircle.base.val), ∀ z, F z ∈ (univ : Set (W witnessU)) := by
  let C := singularBoundaryCircle
  let γ := C.loop.map continuous_subtype_val
  let p (t : unitInterval) := (γ t).val.1
  let a := C.base.val.val.1
  have hp : Continuous p := continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
  have hmid (t : unitInterval) : (γ t).val.2 = mid := rfl
  have hmid₀ : C.base.val.val.2 = mid := rfl
  let mix (r : unitInterval × unitInterval) : Euclidean4 :=
    (1 - (r.1 : ℝ)) • p r.2 + (r.1 : ℝ) • a
  have hm : Continuous mix := by
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hp.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  let F : γ.Homotopy (Path.refl C.base.val) :=
    { toFun := fun r => witnessPoint (mix r, mid)
      continuous_toFun := witnessPoint_smooth.continuous.comp (hm.prodMk continuous_const)
      map_zero_left := by
        intro t
        apply Subtype.ext
        exact Prod.ext (by simp [mix, p, witnessPoint]) (hmid t).symm
      map_one_left := by
        intro t
        apply Subtype.ext
        exact Prod.ext (by simp [mix, a, witnessPoint]) hmid₀.symm
      prop' := by
        intro r t ht
        have he : γ t = C.base.val := by
          rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl
          · exact γ.source
          · exact γ.target
        apply Subtype.ext
        apply Prod.ext
        · have hpa : p t = a := congrArg (fun w : W witnessU => w.val.1) he
          change mix (r,t) = p t
          simp only [mix, hpa]
          rw [← add_smul, sub_add_cancel, one_smul]
        · exact (hmid t).symm }
  exact ⟨F, fun _ => mem_univ _⟩

/-- The paired universal pointwise fill premise fails on the standard capped cylinder.
The boundary map is smooth and injective but stalls in its circle tangent. -/
theorem not_smoothEmbeddedDisksLeaf_on_standard_cylinder : ¬ I5C.SmoothEmbeddedDisksLeaf witnessU :=
  not_smoothEmbeddedDisksLeaf_of_singular_boundary_arc isOpen_univ boundaryWitnessNeat
    singularBoundaryCircle singularBoundary_contracts circleArc
    (circleArc_smooth.contMDiff.mdifferentiableAt (by simp)) circleArc_sphere circleArc_derivative_ne
    singularBoundary_derivative

end Poincare4D.H1.Handle.I5X
