import ActualChartBackground

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Only a model reindexing, on the same literal native W. -/
def modelChange (U : Opens P) :
    CappedCylinder (U:Set P) ≃ₘ^∞⟮nativeModel,fiveModel⟯ CappedCylinder (U:Set P) :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel _ fiveCoordinates

def toFiveField (V : (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x) :
    (x:CappedCylinder (U:Set P)) → TangentSpace fiveModel x :=
  fun x => mfderiv nativeModel fiveModel (modelChange U) x (V x)

def toNativeField (V : (x:CappedCylinder (U:Set P)) → TangentSpace fiveModel x) :
    (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x :=
  fun x => mfderiv fiveModel nativeModel (modelChange U).symm x (V x)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem toNativeField_toFiveField
    (V : (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x)
    (x:CappedCylinder (U:Set P)) : toNativeField (toFiveField V) x=V x := by
  have h := mfderiv_comp x
    (((modelChange U).symm.contMDiff x).mdifferentiableAt (by simp))
    (((modelChange U).contMDiff x).mdifferentiableAt (by simp))
  have heq : ((modelChange U).symm ∘ modelChange U) =
      (id : CappedCylinder (U:Set P)→CappedCylinder (U:Set P)) := rfl
  rw [heq,mfderiv_id] at h
  exact (DFunLike.congr_fun h (V x)).symm

omit [T2Space P] in
theorem toFiveField_smooth
    (V : (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel _))) :
    ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,toFiveField V x⟩ : TangentBundle fiveModel _)) := by
  let W := CappedCylinder (U:Set P)
  let : IsManifold fiveModel ∞ W := by
    change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ W
    infer_instance
  have h := ((modelChange U).contMDiff.contMDiff_tangentMap (m:=∞) (by simp)).comp hV
  apply (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mpr
  exact h

omit [T2Space P] in
theorem toNativeField_smooth
    (V : (x:CappedCylinder (U:Set P)) → TangentSpace fiveModel x)
    (hV : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle fiveModel _))) :
    ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,toNativeField V x⟩ : TangentBundle nativeModel _)) := by
  have h := ((modelChange U).symm.contMDiff.contMDiff_tangentMap (m:=∞) (by simp)).comp hV
  apply (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mp
  exact h

omit [T2Space P] in
theorem toFiveField_rate (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (V : (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x)
    (x : CappedCylinder (U:Set P)) :
    dfV fiveModel g (toFiveField V) x =
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) := by
  let W := CappedCylinder (U:Set P)
  let : IsManifold fiveModel ∞ W := by
    change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ W
    infer_instance
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg
  have hd := mfderiv_comp x ((hg5 x).mdifferentiableAt (by simp))
    (((modelChange U).contMDiff x).mdifferentiableAt (by simp))
  exact congrArg (NormedSpace.fromTangentSpace (g x))
    (DFunLike.congr_fun hd (V x)).symm

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem toFiveField_compact
    (V : (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x)
    (hc : IsCompact (tsupport V)) : IsCompact (tsupport (toFiveField V)) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx hzero
  apply hx
  change mfderiv nativeModel fiveModel (modelChange U) x (V x)=0
  exact (congrArg (mfderiv nativeModel fiveModel (modelChange U) x) hzero).trans
    (ContinuousLinearMap.map_zero _)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem toNativeField_compact
    (V : (x:CappedCylinder (U:Set P)) → TangentSpace fiveModel x)
    (hc : IsCompact (tsupport V)) : IsCompact (tsupport (toNativeField V)) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx hzero
  apply hx
  change mfderiv fiveModel nativeModel (modelChange U).symm x (V x)=0
  exact (congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) hzero).trans
    (ContinuousLinearMap.map_zero _)

end Poincare4D.NativeRelativeCriticalSwap
