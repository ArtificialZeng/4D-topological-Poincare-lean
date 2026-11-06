import NativeWhitneyTwistPatchDerivative
import IntegerFrequencyBoundaryMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistPatchTransition
open ActualBoundaryTwistStrip (Four)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistModel LowerTwistSource)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualIntegerFrequencyQuotient
  (multiReading multiRightInverse integerFrequencyFullQuotientTarget_holds)
open ActualIntegerFramingObstruction
  (diskTrivialization diskTrivialization_baseSet diskTrivialization_linear)
open ActualNormalQuotientBundle (NativePullback NormalTotal nativeQuotient_continuous)
open ClosedBoundaryTwistPatch (rectangle)

theorem nativeWhitneyTwistPatch_pointwise
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (δ : ℝ) (m : ℤ)
    (hBox : ActualNativeWhitneyLowerTwistIsolation.lowerTwistClosedBox r ⊆ Ψ.source)
    (G : ActualNativeWhitneyGlobalIntegerTwist.GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (B : ActualSmoothNormalTrivialization.SmoothNormalCoordinateData
      (lowerTwistActualDisk β Ψ δ m) G.smooth (planeCoordinates ⁻¹' lens)) :
    ∃ L : rectangle → ℂ ≃L[ℝ] ℂ, ∀ q w,
      (diskTrivialization B ⟨fittedPatchBase G q,
        Submodule.Quotient.mk (fittedPatchPush β Ψ δ m q.val w)⟩).2 =
        L q (multiReading m q.val w) := by
  let d := lowerTwistActualDisk β Ψ δ m
  let F := lowerTwistFitSource δ
  let P (q : rectangle) := fittedPatchPush β Ψ δ m q.val
  let z := fittedPatchBase G
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B
  let C (q : rectangle) := τ.linearEquivAt ℝ (z q) (by rw [hτ]; trivial)
  let n (q : rectangle) : Four →L[ℝ] ℂ :=
    ((C q).toLinearMap.comp
      (((mfderiv IPlane JFour d (F q.val)).range.mkQ).comp (P q).toLinearMap)).toContinuousLinearMap
  have hn (q : rectangle) (w : Four) :
      n q w = (τ (⟨z q,Submodule.Quotient.mk (P q w)⟩ :
        NormalTotal d (planeCoordinates ⁻¹' lens))).2 :=
    Trivialization.linearEquivAt_apply (R:=ℝ) τ (z q) (by rw [hτ]; trivial) _
  have hnSurj (q : rectangle) : Surjective (n q) :=
    (C q).surjective.comp ((Submodule.mkQ_surjective _).comp (fittedPatchPush_bijective G hBox q).2)
  have hModel := integerFrequencyFullQuotientTarget_holds.1 m
  have hnKer (q : rectangle) : (n q).ker = (multiReading m q.val).ker := by
    rw [(hModel.1 q.val q.property).2.2.1]
    ext w
    let M := (mfderiv IPlane JFour d (F q.val)).range
    let classValue := M.mkQ (P q w)
    change C q classValue = 0 ↔ w ∈ (fderiv ℝ (multiPatch m) q.val).range
    have ha : C q classValue = 0 ↔ classValue = 0 := by
      constructor
      · intro hz
        exact (C q).injective (hz.trans ((C q).map_zero).symm)
      · intro h
        exact (congrArg (C q) h).trans ((C q).map_zero)
    have hk : classValue = 0 ↔ P q w ∈ M := Submodule.Quotient.mk_eq_zero M
    rw [ha,hk,show M = _ from fittedPatch_derivative_range G hBox q]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(fittedPatchPush_bijective G hBox q).1 ha⟩
    · rintro ⟨uv,huv⟩
      exact ⟨uv,congrArg (P q) huv⟩
  have hRight (q : rectangle) (w : ℂ) :
      multiReading m q.val (multiRightInverse m q.val w) = w := by
    have h := (hModel.1 q.val q.property).2.2.2.1
    exact congrArg (fun f : ℂ →L[ℝ] ℂ => f w) h
  let A (q : rectangle) : ℂ →L[ℝ] ℂ := (n q).comp (multiRightInverse m q.val)
  have hFactor (q : rectangle) (w : Four) : n q w = A q (multiReading m q.val w) := by
    have hk : w - multiRightInverse m q.val (multiReading m q.val w) ∈ (multiReading m q.val).ker := by
      change multiReading m q.val (w - multiRightInverse m q.val (multiReading m q.val w)) = 0
      rw [map_sub,hRight]
      simp
    rw [← hnKer q] at hk
    change n q (w - multiRightInverse m q.val (multiReading m q.val w)) = 0 at hk
    rw [map_sub] at hk
    exact sub_eq_zero.mp hk
  have hABij (q : rectangle) : Bijective (A q) := by
    constructor
    · apply (A q).toLinearMap.ker_eq_bot.mp
      ext w
      change A q w = 0 ↔ w = 0
      constructor
      · intro h
        have hk : multiRightInverse m q.val w ∈ (n q).ker := h
        rw [hnKer] at hk
        change multiReading m q.val (multiRightInverse m q.val w) = 0 at hk
        rwa [hRight] at hk
      · intro h
        simp [h]
    · intro w
      obtain ⟨v,hv⟩ := hnSurj q w
      exact ⟨multiReading m q.val v,(hFactor q v).symm.trans hv⟩
  let L (q : rectangle) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (A q).toLinearMap (hABij q)).toContinuousLinearEquiv
  exact ⟨L, fun q w => (hn q w).symm.trans (hFactor q w)⟩

end Poincare4D.ActualNativeWhitneyTwistPatchTransition
