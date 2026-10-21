import NativeFiniteDisjointCancelCore
import NativeCancelPairStripFinal

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelFinal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets NativeFiniteDisjointCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Every per-window output is constructed from the actual unconditional
same-W provider and the original raw family, before the finite assembly. -/
theorem nativeFiniteDisjointCancelTarget_holds :
    nativeFiniteDisjointCancelTarget (P:=P) (U:=U) (g:=g) := by
  intro ι _ _ a b data hg hd
  have single : ∀ i, ∃ f : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g (a i) (b i) f ∧ MorseStrip fiveModel f (a i) (b i) ∧
      ∀ x, f x∈Ioo (a i) (b i) → ¬ IsCriticalPointAt fiveModel f x := by
    intro i
    obtain ⟨f,hm,hs,_,_,hno⟩ :=
      NativeCancelPairStripFinal.nativeCancelPairStripTarget_holds
        (data i).D (data i).F hg (data i).hp (data i).hq (data i).hε
        (data i).good (data i).chart (data i).gap
    exact ⟨f,hm,hs,hno⟩
  choose f hm hs hno using single
  exact ⟨assemble g f,assemble_conclusion hg hd hm hs hno⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelFinal
