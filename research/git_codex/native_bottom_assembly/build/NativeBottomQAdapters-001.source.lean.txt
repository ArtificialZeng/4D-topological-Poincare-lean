import NativeReachBottomLeaves
import NativeCancelTopTools
import NativeQSideBottomFinal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomQAdapters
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

/-- Consume the same-W author-compiled twelve-field q-side producer literally. -/
theorem nativeQNegativeBottom_holds [T2Space P] :
    nativeQNegativeBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).negative_bottom x hx

/-- The literal signed lower Q face reaches the bottom under the given flow. -/
theorem nativeSignedQFaceBottom_holds [T2Space P] :
    nativeSignedQFaceBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx hu
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).region_face_bottom x hx hu

/-- Positive and nonpositive signed coordinate regions intersect only at
signed coordinate zero. The real q-negative bottom theorem then applies. -/
theorem nativeQPositiveNonpositiveBottom_holds [T2Space P] :
    nativeQPositiveNonpositiveBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx hn
  have H := NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve
  have hp0 := (NativeQSideBottom.positive_inverse D F hg hp hq hε hchart hlt C K G Φ hcurve hx).1
  have hn0 : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)≤0 := by
    obtain ⟨y,hy,rfl⟩ := hn
    rw [NativeQSideBottom.symm_of_sq_le D F hg hp hq hε hchart hlt C K G Φ hcurve hy.1]
    exact hy.2
  exact H.negative_bottom x (H.positive_negative x hx (le_antisymm hn0 hp0))

#print axioms nativeQNegativeBottom_holds
#print axioms nativeSignedQFaceBottom_holds
#print axioms nativeQPositiveNonpositiveBottom_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeBottomQAdapters
