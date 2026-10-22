import ActualSelfPairsTarget
import CoordinateSphereDerivatives
import PairedDerivativeEquiv
import NormedInverseDerivative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionSelfPairs
open ManifoldRelativeImmersion
open TransverseSphereIntersections
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The existing C3 equality-certified transport is literally the same map,
not an unrelated identification of fibres over distinct image points. -/
theorem tangentTransport_eq_existing {a b : X} (h : a=b) :
    tangentTransport h = equalTangentFiber JFour h := by
  subst b
  rfl

/-- The actual preferred-coordinate difference near this pair of source points. -/
def selfMeetingDifference (d : ℂ → X) (x y : ℂ) : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) :=
  fun q => writtenInExtChartAt IPlane JFour x d q.1 -
    writtenInExtChartAt IPlane JFour y d q.2

theorem written_self_contDiffAt (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (x : ℂ) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt IPlane JFour x d) (extChartAt IPlane x x) := by
  have h := (contMDiffAt_iff.mp (hd.contMDiffAt (x:=x))).2
  rw [ModelWithCorners.range_eq_univ] at h
  exact contDiffWithinAt_univ.mp h

/-- Actual complementarity in the equality-transported common tangent fibre
is carried by real chart Jacobians to complementary written derivatives. -/
theorem transverse_written_self_derivatives
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (ht : NativeSelfTransverse d S) (x y : ℂ) (hx : x∈S) (hy : y∈S)
    (hne : x≠y) (h : d x=d y) :
    Injective (fderiv ℝ (writtenInExtChartAt IPlane JFour x d) (extChartAt IPlane x x)) ∧
    Injective (fderiv ℝ (writtenInExtChartAt IPlane JFour y d) (extChartAt IPlane y y)) ∧
    IsCompl
      (fderiv ℝ (writtenInExtChartAt IPlane JFour x d) (extChartAt IPlane x x)).range
      (fderiv ℝ (writtenInExtChartAt IPlane JFour y d) (extChartAt IPlane y y)).range := by
  let L := (chartTangentEquiv IPlane x).symm
  let R := (chartTangentEquiv IPlane y).symm
  let C := chartTangentEquiv JFour (d x)
  let D := chartTangentEquiv JFour (d y)
  let a := mfderiv IPlane JFour d x
  let b := mfderiv IPlane JFour d y
  let E := equalTangentFiber JFour h.symm
  have hB : representDerivative R D b = representDerivative R C (E.toContinuousLinearMap.comp b) := by
    apply ContinuousLinearMap.ext
    intro v
    change D (b (R v)) = C (E (b (R v)))
    exact (congrArg (fun A => A (b (R v))) (equalTangentFiber_chart JFour h.symm)).symm
  have hnative := ht x hx y hy hne h
  have hcompl : IsCompl a.range (E.toContinuousLinearMap.comp b).range := by
    rw [tangentTransport_eq_existing] at hnative
    exact ⟨hnative.1,by simpa only [codisjoint_iff] using hnative.2⟩
  have hC : IsCompl (representDerivative L C a).range (representDerivative R D b).range := by
    rw [hB,representDerivative_range,representDerivative_range]
    exact Submodule.isCompl_map C.toLinearEquiv hcompl
  have hA := representDerivative_injective L C a (himm x hx)
  have hB' := representDerivative_injective R D b (himm y hy)
  have ha := represented_derivative_eq_written IPlane JFour d x (hd.mdifferentiableAt (by simp))
  have hb := represented_derivative_eq_written IPlane JFour d y (hd.mdifferentiableAt (by simp))
  change representDerivative L C a = _ at ha
  change representDerivative R D b = _ at hb
  rw [ha] at hA hC
  rw [hb] at hB' hC
  exact ⟨hA,hB',hC⟩

/-- DS089's existing generic difference equivalence, instantiated with the
actual written derivatives; no chosen inverse is a hypothesis. -/
theorem selfMeetingDifference_derivative_invertible
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (ht : NativeSelfTransverse d S) (x y : ℂ) (hx : x∈S) (hy : y∈S)
    (hne : x≠y) (h : d x=d y) :
    (fderiv ℝ (selfMeetingDifference d x y)
      (extChartAt IPlane x x,extChartAt IPlane y y)).IsInvertible := by
  let p := (extChartAt IPlane x x,extChartAt IPlane y y)
  let a := writtenInExtChartAt IPlane JFour x d
  let b := writtenInExtChartAt IPlane JFour y d
  let A := fderiv ℝ a p.1
  let B := fderiv ℝ b p.2
  obtain ⟨hA,hB,hAB⟩ := transverse_written_self_derivatives d hd S himm ht x y hx hy hne h
  let D := pairedDerivativeEquiv A B hA hB hAB
  have ha : HasFDerivAt a A p.1 :=
    ((written_self_contDiffAt d hd x).differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt b B p.2 :=
    ((written_self_contDiffAt d hd y).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (selfMeetingDifference d x y) (pairedDerivative A B) p :=
    (ha.comp p hasFDerivAt_fst).sub (hb.comp p hasFDerivAt_snd)
  refine ⟨D,?_⟩
  exact hf.fderiv.symm

/-- Actual local uniqueness of distinct transverse self-pairs. The target
manifold keeps its true half-space model; only the source ℂ × ℂ is boundaryless. -/
theorem local_unique_transverse_self_pair
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (ht : NativeSelfTransverse d S) (p : ℂ × ℂ) (hp : p∈selfPairs d S) :
    ∃ V : Set (ℂ × ℂ), V∈𝓝 p ∧ ∀ q∈V, q∈selfPairs d S → q=p := by
  let a := (extChartAt IPlane p.1 p.1,extChartAt IPlane p.2 p.2)
  let ψ := selfMeetingDifference d p.1 p.2
  let κ : ℂ × ℂ→ℂ × ℂ := fun q => (extChartAt IPlane p.1 q.1,extChartAt IPlane p.2 q.2)
  have hψ : ContDiffAt ℝ ∞ ψ a :=
    ((written_self_contDiffAt d hd p.1).comp a contDiffAt_fst).sub
      ((written_self_contDiffAt d hd p.2).comp a contDiffAt_snd)
  obtain ⟨A,hA⟩ := selfMeetingDifference_derivative_invertible d hd S himm ht p.1 p.2
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hder : HasFDerivAt ψ (A : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) a := by
    rw [hA]
    exact (hψ.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨V,hV,hVI⟩ := locally_injective_of_actual_derivative 𝓘(ℝ,ℂ × ℂ) ψ a
    hψ.contMDiffAt (normed_mfderiv_invertible A hder)
  have haV : a∈V := mem_of_mem_nhds hV
  have hκ : ContinuousAt κ p :=
    ((continuousAt_extChartAt (I:=IPlane) p.1).comp continuousAt_fst).prodMk
      ((continuousAt_extChartAt (I:=IPlane) p.2).comp continuousAt_snd)
  have hs₁ : ∀ᶠ q in 𝓝 p, q.1∈(extChartAt IPlane p.1).source :=
    continuousAt_fst.eventually (extChartAt_source_mem_nhds (I:=IPlane) p.1)
  have hs₂ : ∀ᶠ q in 𝓝 p, q.2∈(extChartAt IPlane p.2).source :=
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I:=IPlane) p.2)
  have hkV : ∀ᶠ q in 𝓝 p, κ q∈V := hκ.eventually hV
  refine ⟨{q | q.1∈(extChartAt IPlane p.1).source ∧
    q.2∈(extChartAt IPlane p.2).source ∧ κ q∈V},hs₁.and (hs₂.and hkV),?_⟩
  intro q hq heq
  have hcharts : extChartAt JFour (d p.2)=extChartAt JFour (d p.1) :=
    congrArg (fun x => extChartAt JFour x) hp.2.2.2.symm
  have hz : ψ (κ q)=0 := by
    change writtenInExtChartAt IPlane JFour p.1 d (extChartAt IPlane p.1 q.1)-
      writtenInExtChartAt IPlane JFour p.2 d (extChartAt IPlane p.2 q.2)=0
    rw [writtenInExtChartAt_apply_extChartAt hq.1,
      writtenInExtChartAt_apply_extChartAt hq.2.1,hcharts,heq.2.2.2,sub_self]
  have hz₀ : ψ a=0 := by
    change writtenInExtChartAt IPlane JFour p.1 d (extChartAt IPlane p.1 p.1)-
      writtenInExtChartAt IPlane JFour p.2 d (extChartAt IPlane p.2 p.2)=0
    rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p.1),
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p.2),hcharts,hp.2.2.2,sub_self]
  have hk : κ q=a := hVI hq.2.2 haV (hz.trans hz₀.symm)
  apply Prod.ext
  · exact (extChartAt IPlane p.1).injOn hq.1 (mem_extChartAt_source p.1) (congrArg Prod.fst hk)
  · exact (extChartAt IPlane p.2).injOn hq.2.1 (mem_extChartAt_source p.2) (congrArg Prod.snd hk)

/-- The actual involution exchanges the two ORIGINAL parameter points. -/
theorem actual_pair_swap_involution (d : ℂ → X) (S : Set ℂ) : ActualPairInvolution d S := by
  let τ : selfPairs d S → selfPairs d S := fun p =>
    ⟨Prod.swap p.val, p.property.2.1,p.property.1,Ne.symm p.property.2.2.1,p.property.2.2.2.symm⟩
  refine ⟨τ,?_,?_,fun _=>rfl⟩
  · intro p
    apply Subtype.ext
    exact Prod.swap_swap p.val
  · intro p he
    have h : p.val.2=p.val.1 := congrArg (fun q : selfPairs d S => q.val.1) he
    exact p.property.2.2.1 h.symm

end Poincare4D.ActualImmersionSelfPairs
