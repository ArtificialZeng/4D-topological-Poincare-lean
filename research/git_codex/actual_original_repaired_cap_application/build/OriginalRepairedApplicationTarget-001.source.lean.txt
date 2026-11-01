import OriginalProtectedFieldConsumer
import RepairedNativeMain
import UnitTorusAngularMain
import IntegerFramingConsumers
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalRepairedCapApplication
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalProtectedFieldEuler
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction
open ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualUnitCapTorusAngularExtension ActualWhitneyBoundaryFraming

def originalRepairedCapApplicationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (caller : ℝ), 0 < caller →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    ∃ F g : ℂ → ieSet T v,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g C ∧
      selfTriples g C = ∅ ∧
      (selfPairs g C).Finite ∧
      ActualPairInvolution g C ∧
      (doublePointImages g C).Finite ∧
      ∃ hReady : OriginalProtectedFieldEulerReady T hT w g,
        let _d0 := Classical.choose hReady
        let hCap := Classical.choose_spec hReady
        let cap := Classical.choose hCap
        let hA := Classical.choose_spec hCap
        let aOld := Classical.choose hA
        let hOld := Classical.choose_spec hA
        let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
        let theta0 : Circle := 1
        let a : ℝ := aOld / 2
        let U : Set (ieSet T v) := JFour.interior (ieSet T v) \ (g '' C)
        IsOpen U ∧
        (∀ x ∈ U, JFour.IsInteriorPoint x) ∧
        Disjoint U (g '' C) ∧
        cap (theta0 : ℂ) ∈ U ∧
        NativeCapLedger cap g C ∧
        (∀ x ∈ disk, ∀ y ∈ C, cap x = g y →
          x ∈ interior disk ∧ y ∈ interior C) ∧
        ∃ (M : MarkedBoundaryFrame cap c beta)
          (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
          (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
          (∀ m : ℤ, RepairedNativeLedger R m) ∧
          (∀ (m : ℤ) (z : ℂ), z ∈ disk →
            JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z)) ∧
          let FF := R.repaired.F
          let m : ℤ := FF.common.s * Dold.winding.value
          ∃ A : UnitCapTorusAngularData (FF.L m) (FF.Sec m),
            (FF.Match m).integer.winding.value = 0 ∧
            HasNonzeroExtension A.sigmaAngular

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.originalRepairedCapApplicationTarget
