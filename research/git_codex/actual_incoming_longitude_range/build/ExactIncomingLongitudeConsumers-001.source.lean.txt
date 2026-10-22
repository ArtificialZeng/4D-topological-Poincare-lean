import LongitudeIncomingNullity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingLongitudeRange
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec ActualSameSeamMeridianNextSpec ActualPureMarkedCutNextSpec
variable {n : ℕ}

theorem exact_raw_original_hole_in_seam :
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (a : Label (T.kinkCount 1 v)),
      ∃ H : C(I × loopCircle, saSet T v),
        (∀ θ, saVal T v (H (0, θ)) = (holeLoop T v a θ).val) ∧
        ∀ θ, H (1, θ) = H (1, 0) :=
  originalHoleNullityInSeamTarget_holds

theorem exact_raw_original_corrected_parallel_incoming :
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (θ₀ : loopCircle),
      ∃ H : C(I × loopCircle, explicitIncomingFootprint T v),
        (∀ θ, incomingVal T v (H (0, θ)) = (correctedParallelLoop T v θ₀ θ).val) ∧
        ∀ θ, H (1, θ) = H (1, 0) :=
  originalCorrectedParallelIncomingNullityTarget_holds

theorem exact_raw_original_longitude_incoming :
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (s : I), 0 < (s:ℝ) → (s:ℝ) < 1 →
      ∃ H : C(I × loopCircle, explicitIncomingFootprint T v),
        (∀ θ, incomingVal T v (H (0, θ)) = longitudeAt T v s θ) ∧
        ∀ θ, H (1, θ) = H (1, 0) :=
  originalLongitudeIncomingNullityTarget_holds

end Poincare4D.ActualIncomingLongitudeRange
