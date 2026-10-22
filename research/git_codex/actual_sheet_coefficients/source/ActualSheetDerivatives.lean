import ActualSheetCoefficientTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs SignedWhitneyFillings SmoothSignedWhitneyBoundaries
open ActualIntersectionSign TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Equality-certified transport keeps the genuine ambient chart at the
same actual point. Thus g's represented derivative is its true chart derivative. -/
theorem secondSheetDerivative_eq_first (f g : C(SphereTwo,X))
    (a b : SphereTwo) (h : f a=g b) :
    secondSheetDerivative f g a b h=firstSheetDerivative g b := by
  apply ContinuousLinearMap.ext
  intro v
  change chartTangentEquiv (𝓡∂ 4) (f a)
      (equalTangentFiber (𝓡∂ 4) h.symm
        (mfderiv (𝓡 2) (𝓡∂ 4) g b ((chartTangentEquiv (𝓡 2) b).symm v)))=
    chartTangentEquiv (𝓡∂ 4) (g b)
      (mfderiv (𝓡 2) (𝓡∂ 4) g b ((chartTangentEquiv (𝓡 2) b).symm v))
  exact congrArg (fun L => L
    (mfderiv (𝓡 2) (𝓡∂ 4) g b ((chartTangentEquiv (𝓡 2) b).symm v)))
    (equalTangentFiber_chart (𝓡∂ 4) h.symm)

/-- The actual difference derivative is invertible, from the original
injective derivatives and actual complementary ranges, via DS089. -/
theorem meeting_difference_invertible (f g : C(SphereTwo,X))
    (a b : SphereTwo) (h : f a=g b)
    (hfa : Injective (mfderiv (𝓡 2) (𝓡∂ 4) f a))
    (hgb : Injective (mfderiv (𝓡 2) (𝓡∂ 4) g b))
    (ht : SphereMeetTransverseAt (𝓡∂ 4) f g a b h) :
    ((firstSheetDerivative f a).coprod (-secondSheetDerivative f g a b h)).IsInvertible := by
  let A := firstSheetDerivative f a
  let B := secondSheetDerivative f g a b h
  have hA : Injective A := representDerivative_injective _ _ _ hfa
  have hB : Injective B := representDerivative_injective _ _ _
    ((equalTangentFiber (𝓡∂ 4) h.symm).injective.comp hgb)
  have hc : IsCompl A.range B.range := by
    dsimp [A,B,firstSheetDerivative,secondSheetDerivative]
    rw [representDerivative_range,representDerivative_range]
    exact Submodule.isCompl_map (chartTangentEquiv (𝓡∂ 4) (f a)).toLinearEquiv ht
  refine ⟨pairedDerivativeEquiv A B hA hB hc,?_⟩
  apply ContinuousLinearMap.ext
  intro p
  change A p.1-B p.2=A p.1 + -(B p.2)
  exact sub_eq_add_neg _ _

/-- Genuine HasFDerivAt for the ORIGINAL smooth sheet in its chosen source
and ambient charts. Only the standard SOURCE sphere model is boundaryless. -/
theorem originalSheetGerm_hasFDerivAt (f : C(SphereTwo,X))
    (hfs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f) (a : SphereTwo) :
    HasFDerivAt (originalSheetGerm f a) (firstSheetDerivative f a) (sourceCoordinate a) := by
  have hmd := hfs.mdifferentiableAt (x := a) (by simp)
  have hd := hmd.differentiableWithinAt_writtenInExtChartAt
  rw [ModelWithCorners.range_eq_univ] at hd
  have hdiff := hd.differentiableAt Filter.univ_mem
  change HasFDerivAt (writtenInExtChartAt (𝓡 2) (𝓡∂ 4) a f)
    (representDerivative (chartTangentEquiv (𝓡 2) a).symm
      (chartTangentEquiv (𝓡∂ 4) (f a)) (mfderiv (𝓡 2) (𝓡∂ 4) f a))
    (extChartAt (𝓡 2) a a)
  rw [represented_derivative_eq_written (𝓡 2) (𝓡∂ 4) f a hmd]
  exact hdiff.hasFDerivAt

theorem originalSheetGerm_meeting (f g : C(SphereTwo,X))
    (a b : SphereTwo) (h : f a=g b) :
    originalSheetGerm f a (sourceCoordinate a)=originalSheetGerm g b (sourceCoordinate b) := by
  change writtenInExtChartAt (𝓡 2) (𝓡∂ 4) a f (extChartAt (𝓡 2) a a)=
    writtenInExtChartAt (𝓡 2) (𝓡∂ 4) b g (extChartAt (𝓡 2) b b)
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source a),
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source b),h]

/-- Injectivity identifies actual preimages; no source chart or sign is
changed when an alternative witness of the SAME original point is used. -/
theorem actual_coefficient_preimage_independent (f g : C(SphereTwo,X))
    (hf : Injective f) (hg : Injective g) (x : ActualIntersection f g)
    (a b : SphereTwo) (ha : f a=x.val) (hb : g b=x.val) :
    actualSheetCoefficient f g x=meetingCoefficient f g a b (ha.trans hb.symm) := by
  have hla : (leftPreimage f g x).val=a := hf ((leftPreimage f g x).property.trans ha.symm)
  have hrb : (rightPreimage f g x).val=b := hg ((rightPreimage f g x).property.trans hb.symm)
  unfold actualSheetCoefficient
  subst a
  subst b
  rfl

end Poincare4D.ActualSheetCoefficients
