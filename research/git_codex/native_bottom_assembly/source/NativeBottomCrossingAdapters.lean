import NativeReachBottomLeaves
import NativeCancelTopTools
import NativeQSideBottomFinal
import NativeCrossingRegionTarget
import NativeBottomQAdapters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomCrossingAdapters
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeReachBottomLeaves

/-- The separately-owned LEAD006 hit has the literal original crossing sets;
only the additional pure radius control is unused by its stronger producer. -/
theorem nativeCrossingFirstExit_of_hit [T2Space P]
    (HH : NativeCrossingRegionTargets.nativeCrossingRegionHitTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCrossingFirstExit (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve ρ hρ x hx
  exact HH D F hg hp hq hε hchart hlt C K G ρ hρ.1 hρ.2.1 hρ.2.2.1 Φ hcurve x hx

/-- Literal reference1066: first exit is either in the original p closed ball
or in the actual q signed-nonpositive region. No descent cycle is introduced. -/
theorem nativeCrossingBottom_of_firstExit_pBall [T2Space P]
    (HH : nativeCrossingFirstExit (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HP : nativePClosedBallBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCrossingBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve ρ hρ x hx
  obtain ⟨t,ht,hface,_⟩ := HH D F hg hp hq hε hchart hlt C K G Φ hcurve ρ hρ x hx
  have hdesc : ∃ T : ℝ, 0≤T ∧ g (Φ T (Φ t x))≤a := by
    rcases hface with hP|⟨hQ,hN⟩
    · obtain ⟨y,hy,hyχ⟩ := hP
      have hball : Φ t x∈NativePFirstAxialEntryTargets.pClosedBall C :=
        ⟨y,by change morseNorm 5 y≤C.data.ρB; rw [hy]; exact hρ.2.1.le,hyχ⟩
      exact HP D F hg hp hq hε hchart hlt C K G Φ hcurve (Φ t x) hball
    · exact NativeBottomQAdapters.nativeQPositiveNonpositiveBottom_holds
        D F hg hp hq hε hchart hlt C K G Φ hcurve (Φ t x) hQ hN
  obtain ⟨T,hT,hval⟩ := hdesc
  refine ⟨t+T,add_nonneg ht hT,?_⟩
  simpa only [add_comm t T,Φ.map_add] using hval

#print axioms nativeCrossingFirstExit_of_hit
#print axioms nativeCrossingBottom_of_firstExit_pBall
end Poincare4D.NativeRelativeCriticalSwap.NativeBottomCrossingAdapters
