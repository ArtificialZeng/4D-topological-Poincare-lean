import NativeLocallyFiniteCancelProper
import NativeCancelPairStripFinal

/-! Actual raw-data Final. Every local function is obtained from the same
unconditional native single-pair producer at the ORIGINAL g and window. -/
noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelFinal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets NativeLocallyFiniteCancelTargets
open NativeLocallyFiniteCancelCore NativeLocallyFiniteCancelProper
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- No successful modification, reach, or new Flow certificate is supplied.
Pair selection, window separation and local finiteness remain the raw inputs. -/
theorem nativeLocallyFiniteCancelTarget_holds :
    nativeLocallyFiniteCancelTarget (P:=P) (U:=U) (g:=g) := by
  intro a b data hg hd hlf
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
  have H := assemble_conclusion hg hd hlf hm hs hno
  exact ⟨assemble g f, H, batchConclusion_proper hlf H⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelFinal

#check @Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelFinal.nativeLocallyFiniteCancelTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelFinal.nativeLocallyFiniteCancelTarget_holds
