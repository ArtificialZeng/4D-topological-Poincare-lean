import UnitCapRectangleAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualNormalQuotientBundle ActualIntegerFrequencyQuotient

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma rectSource_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (rectSource L) := by
  have h : Continuous (fun q : Rect=>L.sourceChart q.val) :=
    L.sourceChart.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
      (fun q=>L.V_source (L.rectangle_in q.property))
  exact h.congr (rect_source_chart L)

lemma rectDisk_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (rectDisk L) :=
  (rectSource_continuous L).subtype_mk _

lemma rectPoint_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (rectPoint L) :=
  (scale_smooth L.P.epsilon).continuous.comp
    ((ActualIntegerFrequencyTwistPatch.multi_smooth m).continuous.comp continuous_subtype_val)

lemma rectA_joint (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun p : Rect × ActualUnitCapNativeBottomCoordinates.Four=>
      (⟨L.capNew (rectSource L p.1),rectA L p.1 p.2⟩ : TangentBundle JFour X)) := by
  let inp : Rect × ActualUnitCapNativeBottomCoordinates.Four → TangentBundle ActualUnitPolarTwistPatch.sourceModel ActualUnitCapNativeBottomCoordinates.Four :=
    fun p=>⟨rectPoint L p.1,p.2⟩
  have hin : Continuous inp := by
    convert! (tangentBundleModelSpaceHomeomorph ActualUnitPolarTwistPatch.sourceModel).symm.continuous.comp
      (((rectPoint_continuous L).comp continuous_fst).prodMk continuous_snd) using 1
  have hmap : Continuous (fun p : Rect × ActualUnitCapNativeBottomCoordinates.Four=>
      tangentMap ActualUnitPolarTwistPatch.sourceModel JFour E.chart (inp p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs := (L.P.fit _ (L.P.rectangle_in p.1.property)).2
    have hc := E.chart.contMDiffOn.contMDiffAt (E.chart.open_source.mem_nhds hs)
    exact (hc.continuousAt_tangentMap (by simp)).comp hin.continuousAt
  apply hmap.congr
  intro p
  exact (tangent_bundle_transport (rectBaseEq L p.1) _).symm

lemma rectQ_inverse_joint (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun p : Rect × ℂ=>
      (⟨rectDisk L p.1,(rectQ L p.1).symm p.2⟩ : NormalTotal L.capNew disk)) := by
  have hRI : Continuous (fun q : Rect=>multiRightInverse m q.val) :=
    (multiRightInverse_continuous m).comp_continuous continuous_subtype_val (fun q=>q.property)
  have hvec : Continuous (fun p : Rect × ℂ=>multiRightInverse m p.1.val p.2) :=
    (hRI.comp continuous_fst).clm_apply continuous_snd
  have htan := (rectA_joint L).comp (continuous_fst.prodMk hvec)
  have hp : Continuous (fun p : Rect × ℂ=>
      (⟨rectDisk L p.1,rectA L p.1 (multiRightInverse m p.1.val p.2)⟩ : NativePullback L.capNew disk)) := by
    apply (inducing_pullbackTotalSpaceEmbedding Native (TangentSpace JFour)
      (fun z : disk=>L.capNew z)).continuous_iff.mpr
    exact ((rectDisk_continuous L).comp continuous_fst).prodMk htan
  apply ((nativeQuotient_continuous L.capNew disk).comp hp).congr
  intro p
  exact congrArg (fun q : DiskNormalQuotient L.capNew (rectSource L p.1)=>
    (⟨rectDisk L p.1,q⟩ : NormalTotal L.capNew disk)) (rectQ_symm L p.1 p.2).symm

lemma rect_in_localDomain (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    rectDisk L q∈localDomain L := ⟨q.val,L.rectangle_in q.property,rect_source_chart L q⟩

/-- Reuse the genuine whole nonnegative-source quotient descent; no new
coinduced topology or pointwise-only continuity claim. -/
lemma rectQ_forward_sections (L : UnitCapIntegerInsertionData E m caller)
    (tau : ∀ q : Rect,DiskNormalQuotient L.capNew (rectSource L q))
    (htau : Continuous (fun q : Rect=>(⟨rectDisk L q,tau q⟩ : NormalTotal L.capNew disk))) :
    Continuous (fun q : Rect=>rectQ L q (tau q)) := by
  have hcont := (localCoordinate_continuousOn L).comp_continuous htau (fun q=>rect_in_localDomain L q)
  apply hcont.congr
  intro q
  change localCoordinate L (⟨rectDisk L q,tau q⟩ : NormalTotal L.capNew disk)=rectQ L q (tau q)
  refine Submodule.Quotient.induction_on _ (tau q) ?_
  intro v
  have hq : L.sourceChart.symm (rectSource L q)=q.val :=
    (congrArg L.sourceChart.symm (rect_source_chart L q)).symm.trans
      (L.sourceChart.left_inv (L.V_source (L.rectangle_in q.property)))
  calc
    _ = multiReading m (L.sourceChart.symm (rectSource L q))
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (rectSource L q)) v) :=
      localCoordinate_mk L (rectDisk L q) (rect_in_localDomain L q) v
    _ = multiReading m q.val
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (rectSource L q)) v) :=
      congrArg (fun p : ActualUnitCapNativeBottomCoordinates.Plane=>multiReading m p
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (rectSource L q)) v)) hq
    _ = _ := ((rectQ_mk L q v).trans
      (congrArg (multiReading m q.val) (rectA_inverse_actual L q v))).symm
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_forward_sections
