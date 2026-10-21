import NativePAnnulusMiddleEntryCore
import NativePAxialAnnulusExit
import NativePOuterMiddle

/-! The actual fixed Claude finite-exit producer removes Hexit completely.
The actual DS201 outer-face/middle producer removes Hmiddle. The terminal is
the exact unchanged imported raw middle-entry target, with both suppliers
consumed internally on the same original data, radius and actual flow. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativePFirstAxialEntryTargets
open PAnnulusMiddleEntryTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Same original raw target for first outer-face entry; no finite-exit,
barrier, sign, stay or successful first-hit premise remains. -/
theorem nativePAnnulusOuterFaceTarget_holds :
    nativePAnnulusOuterFaceTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePAnnulusOuterFaceTarget_of_exit
    NativePAxialAnnulusExitTargets.nativePAxialAnnulusExitTarget_holds

/-- Honest conditional adapter for the separate DS201 pointwise target.
This theorem alone does not discharge the original raw middle terminal. -/
theorem nativePAxialAnnulusReachMiddleTarget_of_outer_middle
    (Hmiddle : NativePOuterMiddleTargets.nativePOuterMiddleTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    NativePBallMiddleNextTargets.nativePAxialAnnulusReachMiddleTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G ρs hAs hsB hcut Φ k hΦ x hx
  obtain ⟨t,ht,hW,hN,hall⟩ := nativePAnnulusOuterFaceTarget_holds
    D F hg hp hq hε hchart hlt C K G ρs hAs hsB hcut Φ hΦ x hx
  have hT := PFirstAxialEntry.closedBall_target C
    (PFirstAxialEntry.annulus_subset_closedBall C K ρs hW)
  have hB := (inverse_mem_annulus C K hW).2.2
  have hχ : (D.chart p hp).χ ((D.chart p hp).χ.symm (Φ t x))=Φ t x :=
    (D.chart p hp).χ.right_inv hT
  obtain ⟨height,hmem⟩ := Hmiddle D F hg hp hq hε hchart hlt C K
    ((D.chart p hp).χ.symm (Φ t x)) hN hB
  have height' : g (Φ t x)=k.middle.lo₂ := (congrArg g hχ).symm.trans height
  have hmem' : Φ t x∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ :=
    Eq.mp (congrArg (fun z=>z∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁) hχ) hmem
  exact ⟨t,ht,hmem',height',hall⟩

/-- Exact unchanged original raw terminal. Both finite-exit and actual
outer-face/middle obligations are discharged by their real producers;
no stay, successful first-hit or entry certificate remains. -/
theorem nativePAxialAnnulusReachMiddleTarget_holds :
    NativePBallMiddleNextTargets.nativePAxialAnnulusReachMiddleTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePAxialAnnulusReachMiddleTarget_of_outer_middle
    NativePOuterMiddleTargets.nativePOuterMiddleTarget_proof

#print axioms nativePAxialAnnulusReachMiddleTarget_holds
#print axioms nativePAxialAnnulusReachMiddleTarget_of_outer_middle
#print axioms nativePAnnulusOuterFaceTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry
