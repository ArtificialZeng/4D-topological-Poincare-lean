import UnitCapBottomJet
import NormalBundleAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def localDomain (L : UnitCapIntegerInsertionData E m caller) : Set disk :=
  {z | (z : ℂ)∈L.sourceChart '' L.V}

lemma localDomain_open (L : UnitCapIntegerInsertionData E m caller) : IsOpen (localDomain L) :=
  (source_image_open L.sourceChart L.open_V L.V_source).preimage continuous_subtype_val

lemma local_preimage (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    L.sourceChart.symm (z : ℂ)∈L.V ∧ L.sourceChart (L.sourceChart.symm (z : ℂ))=(z : ℂ) := by
  obtain ⟨q,hq,he⟩ := hz
  have hi : L.sourceChart.symm (z : ℂ)=q :=
    (congrArg L.sourceChart.symm he).symm.trans (L.sourceChart.left_inv (L.V_source hq))
  exact ⟨hi.symm ▸ hq,by rw [hi];exact he⟩

lemma local_nonnegative (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    0≤(L.sourceChart.symm (z : ℂ)).2 := by
  have h := local_preimage L z hz
  apply (L.source_disk_iff _ h.1).mp
  exact h.2.symm ▸ z.property

lemma local_physical_eq (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    E.chart (chartPoint L (L.sourceChart.symm (z : ℂ)))=L.capNew (z : ℂ) := by
  have h := local_preimage L z hz
  have hv := local_nonnegative L z hz
  have hg := (L.plateau_germ _ h.1 (by linarith [L.eta_pos])).eq_of_nhds
  have hi := L.sourceChart.left_inv (L.V_source h.1)
  have h1 := congrArg (physicalPatch E L.P.epsilon m) hi
  have h2 := congrArg L.capNew h.2
  exact (h2.symm.trans (hg.trans h1)).symm

lemma local_cap_target (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    L.capNew (z : ℂ)∈E.chart.target := by
  have hs := (L.P.fit _ (L.V_physical (local_preimage L z hz).1)).2
  exact (local_physical_eq L z hz) ▸ E.chart.map_source hs

lemma local_source_target (L : UnitCapIntegerInsertionData E m caller) (z : disk) (hz : z∈localDomain L) :
    (z : ℂ)∈L.sourceChart.target := by
  obtain ⟨q,hq,he⟩ := hz
  exact he ▸ L.sourceChart.map_source (L.V_source hq)

lemma local_inverse_continuous (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun z : localDomain L=>L.sourceChart.symm (z.val : ℂ)) :=
  L.sourceChart.symm.contMDiffOn.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun z=>local_source_target L z.val z.property)

lemma bottom_in_localDomain (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    bottomDisk L u∈localDomain L :=
  ⟨((u : ℝ),0),L.rectangle_in (bottom_rectangle u),bottom_source_chart L u⟩

/-- Existing literal model continuity localized to the genuine nonnegative
source half-plane; all coefficient/pole/Householder suppliers are reused. -/
lemma multiReading_continuousAt_nonnegative (m : ℤ) (q : Plane) (hv : 0≤q.2) :
    ContinuousAt (multiReading m) q := by
  have hn := lengthV_pos m q
  have hh := pole_clearance m q hv
  have ha : ContinuousAt (aCoeff m) q := (a_smooth m).continuous.continuousAt
  have hb : ContinuousAt (bCoeff m) q := (b_smooth m).continuous.continuousAt
  have hd : ContinuousAt (dCoeff m) q := (d_smooth m).continuous.continuousAt
  have hl : ContinuousAt (lengthV m) q := (lengthV_continuous m).continuousAt
  have hu : ContinuousAt (uColumn m) q := (uColumn_smooth m).continuous.continuousAt
  unfold multiReading normalReflect shear ActualWholePatchQuotient.reflect
    ActualWholePatchQuotient.poleFunctional ActualWholePatchQuotient.poleVector
  fun_prop (disch := positivity)
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.local_physical_eq
