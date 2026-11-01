import UnitCapBottomAlgebra
import UnitCapBottomLocalGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualNormalQuotientBundle ActualIntegerFrequencyQuotient

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma reading_kernel_local (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    (readingOperator L (L.sourceChart.symm (z : ℂ)) (local_preimage L z hz).1).ker=
      (show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew (z : ℂ)).range := by
  have h := reading_kernel_source L _ (local_preimage L z hz).1 (local_nonnegative L z hz)
  have hR := congrArg (fun w : ℂ=>(show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew w).range)
    (local_preimage L z hz).2
  exact h.trans hR

def localQuotient (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    NormalFiber L.capNew disk z →ₗ[ℝ] ℂ :=
  (mfderiv IPlane JFour L.capNew (z : ℂ)).range.liftQ
    (readingOperator L (L.sourceChart.symm (z : ℂ)) (local_preimage L z hz).1).toLinearMap
    (le_of_eq (reading_kernel_local L z hz).symm)

lemma localQuotient_mk (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L)
    (v : TangentSpace JFour (L.capNew (z : ℂ))) :
    localQuotient L z hz (Submodule.Quotient.mk v)=
      multiReading m (L.sourceChart.symm (z : ℂ))
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (z : ℂ)) v) := by
  change multiReading m (L.sourceChart.symm (z : ℂ))
    ((chartJet L _ (local_preimage L z hz).1).symm v)=_
  apply congrArg (multiReading m (L.sourceChart.symm (z : ℂ)))
  exact (chartJet_inverse L _ (local_preimage L z hz).1 v).trans
    (congrArg (fun x : X=>(show Native →L[ℝ] Four from
      mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm x) v) (local_physical_eq L z hz))

def localCoordinate (L : UnitCapIntegerInsertionData E m caller) (p : NormalTotal L.capNew disk) : ℂ :=
  if h : p.proj∈localDomain L then localQuotient L p.proj h p.2 else 0

def localNormalDomain (L : UnitCapIntegerInsertionData E m caller) : Set (NormalTotal L.capNew disk) :=
  {p | p.proj∈localDomain L}

lemma localCoordinate_mk (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L)
    (v : TangentSpace JFour (L.capNew (z : ℂ))) :
    localCoordinate L (⟨z,Submodule.Quotient.mk v⟩ : NormalTotal L.capNew disk)=
      multiReading m (L.sourceChart.symm (z : ℂ))
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (z : ℂ)) v) := by
  change (if h : z∈localDomain L then localQuotient L z h (Submodule.Quotient.mk v) else 0)=_
  rw [dite_eq_left hz]
  exact localQuotient_mk L z hz v

/-- Actual descent on a relatively open patch of the EXISTING coinduced
normal total space. No product/fibre topology is assigned by the coordinates. -/
lemma localCoordinate_continuousOn (L : UnitCapIntegerInsertionData E m caller) :
    ContinuousOn (localCoordinate L) (localNormalDomain L) := by
  have hQ : IsOpenQuotientMap (nativeQuotient L.capNew disk) :=
    ⟨nativeQuotient_surjective L.capNew disk,nativeQuotient_continuous L.capNew disk,
      nativeQuotient_open L.capNew L.smooth disk⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hQ.restrictPreimage (localNormalDomain L)).isQuotientMap.continuous_iff.mpr
  let T := nativeQuotient L.capNew disk ⁻¹' localNormalDomain L
  have hb : Continuous (fun p : T=>p.val.proj) :=
    (Pullback.continuous_proj Native (TangentSpace JFour) (fun z : disk=>L.capNew z)).comp continuous_subtype_val
  have hbp : Continuous (fun p : T=>(⟨p.val.proj,p.property⟩ : localDomain L)) := hb.subtype_mk _
  have hq := (local_inverse_continuous L).comp hbp
  have hreading : Continuous (fun p : T=>multiReading m (L.sourceChart.symm (p.val.proj : ℂ))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hR := multiReading_continuousAt_nonnegative m (L.sourceChart.symm (p.val.proj : ℂ))
      (local_nonnegative L p.val.proj p.property)
    exact hR.comp_of_eq hq.continuousAt rfl
  have hlift : Continuous (fun p : T=>Pullback.lift (fun z : disk=>L.capNew z) p.val) :=
    (Pullback.continuous_lift Native (TangentSpace JFour) (fun z : disk=>L.capNew z)).comp continuous_subtype_val
  have hmap : Continuous (fun p : T=>tangentMap JFour ActualUnitPolarTwistPatch.sourceModel
      E.chart.symm (Pullback.lift (fun z : disk=>L.capNew z) p.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc := E.chart.symm.contMDiffOn.contMDiffAt
      (E.chart.open_target.mem_nhds (local_cap_target L p.val.proj p.property))
    exact (hc.continuousAt_tangentMap (by simp)).comp_of_eq hlift.continuousAt rfl
  have hvec := ((tangentBundleModelSpaceHomeomorph ActualUnitPolarTwistPatch.sourceModel).continuous.comp hmap).snd
  have hresult := hreading.clm_apply hvec
  apply hresult.congr
  intro p
  exact (localCoordinate_mk L p.val.proj p.property p.val.2).symm

lemma actualQ_forward_sections (L : UnitCapIntegerInsertionData E m caller)
    (tau : ∀ u : Arc,DiskNormalQuotient L.capNew (bottomSource L u))
    (htau : Continuous (fun u : Arc=>(⟨bottomDisk L u,tau u⟩ : NormalTotal L.capNew disk))) :
    Continuous (fun u : Arc=>actualQ L u (tau u)) := by
  have hcont := (localCoordinate_continuousOn L).comp_continuous htau (fun u=>bottom_in_localDomain L u)
  apply hcont.congr
  intro u
  change localCoordinate L (⟨bottomDisk L u,tau u⟩ : NormalTotal L.capNew disk)=actualQ L u (tau u)
  refine Submodule.Quotient.induction_on _ (tau u) ?_
  intro v
  have hq : L.sourceChart.symm (bottomSource L u)=((u : ℝ),0) :=
    (congrArg L.sourceChart.symm (bottom_source_chart L u)).symm.trans
      (L.sourceChart.left_inv (L.V_source (L.rectangle_in (bottom_rectangle u))))
  calc
    _ = multiReading m (L.sourceChart.symm (bottomSource L u))
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (bottomSource L u)) v) :=
      localCoordinate_mk L (bottomDisk L u) (bottom_in_localDomain L u) v
    _ = multiReading m ((u : ℝ),0)
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (bottomSource L u)) v) :=
      congrArg (fun q : Plane=>multiReading m q
        (mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (L.capNew (bottomSource L u)) v)) hq
    _ = _ := ((actualQ_mk L u v).trans
      (congrArg (multiReading m ((u : ℝ),0)) (actualA_inverse_actual L u v))).symm
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_forward_sections
