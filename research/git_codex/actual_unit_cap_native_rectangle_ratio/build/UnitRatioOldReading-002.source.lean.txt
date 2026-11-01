import UnitRatioOldGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction ActualUnitCapCommonOrientation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma oldPoint_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (oldPoint L) :=
  (scale_smooth L.P.epsilon).continuous.comp
    (ActualNativeTwistFitting.baseline_smooth.continuous.comp continuous_subtype_val)

lemma oldA_joint (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun p : NativeRect × V4=>
      (⟨cap (rectSource L p.1),oldA L p.1 p.2⟩ : TangentBundle JFour X)) := by
  let inp : NativeRect × V4 → TangentBundle ActualUnitPolarTwistPatch.sourceModel V4 :=
    fun p=>⟨oldPoint L p.1,p.2⟩
  have hin : Continuous inp := by
    convert! (tangentBundleModelSpaceHomeomorph ActualUnitPolarTwistPatch.sourceModel).symm.continuous.comp
      (((oldPoint_continuous L).comp continuous_fst).prodMk continuous_snd) using 1
  have hmap : Continuous (fun p : NativeRect × V4=>
      tangentMap ActualUnitPolarTwistPatch.sourceModel JFour E.chart (inp p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs := (L.P.fit _ (L.P.rectangle_in p.1.property)).1
    have hchart := E.chart.contMDiffOn.contMDiffAt (E.chart.open_source.mem_nhds hs)
    exact (hchart.continuousAt_tangentMap (by simp)).comp hin.continuousAt
  apply hmap.congr
  intro p
  exact (tangent_bundle_transport (oldBaseEq L p.1) _).symm

lemma oldClass_continuous (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun q : NativeRect=>
      (⟨rectDisk L q,Submodule.Quotient.mk (oldA L q ClosedBoundaryTwistPatch.e1)⟩ : NormalTotal cap disk)) := by
  have htan := (oldA_joint L).comp (continuous_id.prodMk (continuous_const (y:=ClosedBoundaryTwistPatch.e1)))
  have hp : Continuous (fun q : NativeRect=>
      (⟨rectDisk L q,oldA L q ClosedBoundaryTwistPatch.e1⟩ : NativePullback cap disk)) := by
    apply (inducing_pullbackTotalSpaceEmbedding NV (TangentSpace JFour)
      (fun z : disk=>cap z)).continuous_iff.mpr
    exact (rectDisk_continuous L).prodMk htan
  exact (nativeQuotient_continuous cap disk).comp hp

variable (M : MarkedBoundaryFrame cap c beta)
  (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
  (L : UnitCapIntegerInsertionData E m caller)

def oldReading (q : NativeRect) : ℂ :=
  (Dold.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk (oldA L q ClosedBoundaryTwistPatch.e1)⟩).2

lemma oldReading_continuous : Continuous (oldReading M Dold L) :=
  ((common_full_trivialization_continuous Dold.diskCoordinates Dold.disk_baseSet).comp
    (oldClass_continuous L)).snd

lemma oldReading_nonzero (q : NativeRect) : oldReading M Dold L q≠0 := by
  let := Dold.disk_linear
  exact ActualWhitneyBoundaryExtension.coordinate_nonzero Dold.diskCoordinates Dold.disk_baseSet
    (rectDisk L q) _ (old_class_nonzero L hc q)

def actualOld : C(NativeRect,Punctured) :=
  ⟨fun q=>⟨oldReading M Dold L q,oldReading_nonzero M Dold L q⟩,
    (oldReading_continuous M Dold L).subtype_mk _⟩

lemma oldReading_global (q : NativeRect) : oldReading M Dold L q=
    (globalTrivialization Dold.coordinates
      ⟨⟨rectDisk L q,Dold.coordinates.room.contains (rectDisk L q).property⟩,
        (Submodule.Quotient.mk (oldA L q ClosedBoundaryTwistPatch.e1) : DiskNormalQuotient cap (rectSource L q))⟩).2 :=
  Dold.coordinate_restrict (rectDisk L q) _
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.oldReading_nonzero
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.oldReading_global
