import UnitSelfPairTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitPolarTwistPatch ActualUnitCapIntegerInsertion
open ActualOriginalSameCapBoundaryFrame ActualGlobalBoundaryTwistInsertion

/-- Equality with the OLD constant-normal collar, NOT the curved |w|=1 torus. -/
lemma polar_second_constant_normal {epsilon : ℝ} (he : 0<epsilon)
    (theta0 : Circle) (beta : ℂ) (q : ActualUnitPolarTwistPatch.Four)
    (h : (polarParam theta0 beta (centeredScale epsilon q)).2=beta) : q 1=0 ∧ q 3=0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [polarParam,centeredScale,ActualNativeTwistRoom.center] at hr hi
  constructor
  · have hh := hr.resolve_left he.ne'
    simpa [Matrix.vecHead,Matrix.vecTail,Function.comp_def] using hh
  · have hh := hi.resolve_left he.ne'
    simpa [Matrix.vecHead,Matrix.vecTail,Function.comp_def] using hh

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {O : Set X}
  {E : PolarRoom cap c theta0 beta a O} {m : ℤ} {caller : ℝ}

/-- Actual closed footprint disk sources have nonnegative real source v;
compact-support bounds then put their SAME source-chart inverse in rectangle. -/
lemma footprint_disk_rectangle (L : UnitCapIntegerInsertionData E m caller)
    {x : ℂ} (hx : x∈disk) (hfoot : x∈L.sourceChart '' sourceSupport L.eta) :
    ∃ q : ActualUnitCapIntegerInsertion.Plane,q∈ClosedBoundaryTwistPatch.rectangle ∧
      q∈L.V ∧ L.sourceChart q=x := by
  obtain ⟨q,hq,he⟩ := hfoot
  have hV := L.support_in hq
  have hd : L.sourceChart q∈disk := he.symm ▸ hx
  have hv := (L.source_disk_iff q hV).mp hd
  have hrect : q∈ClosedBoundaryTwistPatch.rectangle :=
    ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,⟨hv,by linarith [hq.2.2]⟩⟩
  exact ⟨q,hrect,hV,he⟩

lemma changed_disk_rectangle (L : UnitCapIntegerInsertionData E m caller)
    {x : ℂ} (hx : x∈disk) (hne : L.capNew x≠cap x) :
    ∃ q : ActualUnitCapIntegerInsertion.Plane,q∈ClosedBoundaryTwistPatch.rectangle ∧
      q∈L.V ∧ L.sourceChart q=x := by
  apply footprint_disk_rectangle L hx
  by_contra h
  exact hne (L.outside_value x h)

lemma actual_rectangle_value (L : UnitCapIntegerInsertionData E m caller)
    (q : ActualUnitCapIntegerInsertion.Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle)
    {x : ℂ} (he : L.sourceChart q=x) : L.capNew x=physicalPatch E L.P.epsilon m q := by
  have hp : x=unitSource theta0 L.P.epsilon q := he.symm.trans (L.source_formula q)
  exact (congrArg L.capNew hp).trans (L.rectangle_formula q hq)
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.polar_second_constant_normal
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.changed_disk_rectangle
