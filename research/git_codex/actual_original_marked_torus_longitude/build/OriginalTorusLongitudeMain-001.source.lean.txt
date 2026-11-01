import OriginalTorusLongitudeCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalMarkedTorusLongitude
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualOriginalSameCapBoundaryFrame
open ActualTruncatedThirdCoreIncidence (betaPt)

theorem actual_original_marked_torus_longitude : originalMarkedTorusLongitudeTarget :=
  originalMarkedTorusLongitudeTarget_holds

/-- Expanded original-only chart/sign telescope, with SAME cap/M/u. -/
theorem original_torus_longitude_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := betaPt (T.sign 1 v j)
    ∀ (cap : ℂ → ieSet T v) (M : MarkedBoundaryFrame cap c (beta : ℂ))
      (u : Circle),
      ∃ he : originalTorusAngularCurve c beta u 0 = cap (u : ℂ),
        tangentTransport he
          (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c beta u) 0 1) =
            originalTorusAngularSign (T.sign 1 v j) •
              markedColumn cap c (beta : ℂ) M.boundary_eq u 0 ∧
        (Submodule.Quotient.mk
          (tangentTransport he
            (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c beta u) 0 1)) :
            DiskNormalQuotient cap (u : ℂ)) =
              originalTorusAngularSign (T.sign 1 v j) • M.sigma.value u := actual_original_marked_torus_longitude
end Poincare4D.ActualOriginalMarkedTorusLongitude
#print axioms Poincare4D.ActualOriginalMarkedTorusLongitude.actual_original_marked_torus_longitude
