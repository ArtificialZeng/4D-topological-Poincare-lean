import RepairedNativeTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ActualOriginalSameCapBoundaryFrame
open ActualImmersionNormalFrame
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointNormalForm
open ActualOriginalIsolatedMixedPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- A genuine equality-germ supplies the actual native matrix, not a model assignment. -/
theorem actual_native_from_germ {f f' : ℂ → X} {x : ℂ} (h : f'=ᶠ[𝓝 x] f) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f' x)=
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) :=
  h.mfderiv_eq.trans (by rfl)

/-- Actual transported second tangent map has the native E4 action, proved by
transport along its real point equality. The transport is not omitted as input. -/
theorem actual_transported_native {f : ℂ → X} {x y : ℂ} (h : f y=f x) :
    (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).toLinearMap :
      ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))=
    (mfderiv IPlane JFour f y).toLinearMap := by
  ext v
  exact transport_apply h _

/-- Complementary native tangent ranges transfer using the real point germs
and both actual equality transports. -/
theorem actual_self_transverse_transfer (f f' : ℂ → X)
    (hrel : ∀ x∈disk,∀ y∈disk,x≠y → (f' x=f' y ↔ f x=f y))
    (hgerm : ∀ x∈disk,∀ y∈disk,x≠y → f' x=f' y →
      (f'=ᶠ[𝓝 x] f) ∧ (f'=ᶠ[𝓝 y] f))
    (ht : NativeSelfTransverse f disk) : NativeSelfTransverse f' disk := by
  intro x hx y hy hne hnew
  have hold := (hrel x hx y hy hne).mp hnew
  have hg := hgerm x hx y hy hne hnew
  have hdx := actual_native_from_germ hg.1
  have hdy := actual_native_from_germ hg.2
  let A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv IPlane JFour f x).toLinearMap
  let B : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((tangentTransport hold.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).toLinearMap
  let A' : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv IPlane JFour f' x).toLinearMap
  let B' : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((tangentTransport hnew.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f' y)).toLinearMap
  have ha : A'=A := congrArg ContinuousLinearMap.toLinearMap hdx
  have hb : B'=B := (actual_transported_native hnew.symm).trans
    ((congrArg ContinuousLinearMap.toLinearMap hdy).trans (actual_transported_native hold.symm).symm)
  have ho : Disjoint A.range B.range ∧ A.range ⊔ B.range=⊤ := ht x hx y hy hne hold
  change Disjoint A'.range B'.range ∧ A'.range ⊔ B'.range=⊤
  rw [ha,hb]
  exact ho

/-- The transported native difference itself is unchanged at the real pair,
including both equality transports into each actual common image fibre. -/
theorem actual_self_difference_transfer (f f' : ℂ → X) (x y : ℂ)
    (hn : f' y=f' x) (ho : f y=f x)
    (hgx : f'=ᶠ[𝓝 x] f) (hgy : f'=ᶠ[𝓝 y] f) :
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      nativeDifference f' f' x y (f' x) rfl hn)=
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      nativeDifference f f x y (f x) rfl ho) := by
  have hx := actual_native_from_germ hgx
  have hy := actual_native_from_germ hgy
  apply ContinuousLinearMap.ext
  intro v
  change tangentTransport rfl (mfderiv IPlane JFour f' x v.1) -
    tangentTransport hn (mfderiv IPlane JFour f' y v.2)=
    tangentTransport rfl (mfderiv IPlane JFour f x v.1) -
    tangentTransport ho (mfderiv IPlane JFour f y v.2)
  rw [transport_apply,transport_apply,transport_apply,transport_apply]
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a-b)
    (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v.1) hx)
    (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v.2) hy)

/-- True complementary native ranges supply nativeDifference surjectivity. -/
theorem actual_self_difference_surjective (f : ℂ → X) (ht : NativeSelfTransverse f disk)
    (x : ℂ) (hx : x∈disk) (y : ℂ) (hy : y∈disk) (hne : x≠y) (h : f y=f x) :
    Surjective (nativeDifference f f x y (f x) rfl h) := by
  have hc := ht x hx y hy hne h.symm
  exact nativeComplementaryDifferenceTarget_holds X f f x y h ⟨hc.1,codisjoint_iff.mpr hc.2⟩
end Poincare4D.ActualRepairedCapNativeLedger
