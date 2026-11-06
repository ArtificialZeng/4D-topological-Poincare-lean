import NativeDiskInteriorPreparation
import NativeInteriorLiftCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
open ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- A genuine whole normal-product diffeomorphism has boundaryless source
model. The whole SAME original sphere is therefore interior-valued; there is
no whole-sphere interiority success premise. -/
theorem native_normalSlice_interior {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, JFour⟯ O)
    (a : NormalBall r) (m : CellBoundary 3) :
    JFour.IsInteriorPoint (normalSlice O T a m) := by
  have hp : NormalProductModel.IsInteriorPoint (a,m) := BoundarylessManifold.isInteriorPoint
  have ht : JFour.IsInteriorPoint (T (a,m)) :=
    ((T.isLocalDiffeomorph (a,m)).isInteriorPoint_iff (by simp)).mp hp
  exact JFour.isInteriorPoint_iff_isInteriorPoint_val.mp ht

open WholeWhitneyCollar SameRichCollarGenericDisk

/-- Literal ProtectedGenericDisk field application, with the SAME old beta,
actual round homeomorphism and global alpha; no disk-interiority input added. -/
theorem protected_round_disk_interior [T2Space X]
    {r s : ℝ} {O Q : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, JFour⟯ O}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel, JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s}
    {A : TubeArcData O T Q S a b}
    (C : WholeCollar O T Q S a b A) (F : C(Lens, X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk C F N)
    (h : (closedBall (0 : ℂ) 1) ≃ₜ Lens)
    (hh : ∀ z, (h z).val = ActualRoundLensSource.roundLensFormula z.val)
    (α : ℂ → WholeWhitneyCollar.Plane)
    (hα : EqOn α ActualRoundLensSource.roundLensFormula (closedBall (0 : ℂ) 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1,
      JFour.IsInteriorPoint (ActualRoundMixedTransport.roundDiskMap B.beta α z) :=
  original_round_disk_interior B.beta B.interior_target h hh α hα

#print axioms protected_round_disk_interior

#print axioms native_normalSlice_interior
end Poincare4D.NativeInteriorWorkingRegion
