import CanonicalCellSphere

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology

abbrev NormalBall (r : ℝ) := {x : E2 // ‖x‖<r}
def normalBallOpen (r : ℝ) : Opens E2 :=
  ⟨{x | ‖x‖<r},isOpen_lt continuous_norm continuous_const⟩

instance normalBallChartedSpace (r : ℝ) : ChartedSpace E2 (NormalBall r) :=
  TopologicalSpace.Opens.instChartedSpace (s:=normalBallOpen r)

instance normalBallIsManifold (r : ℝ) : IsManifold 𝓘(ℝ,E2) ∞ (NormalBall r) :=
  inferInstanceAs (IsManifold 𝓘(ℝ,E2) ∞ (normalBallOpen r))

theorem normalBall_val_smooth (r : ℝ) : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞
    (Subtype.val : NormalBall r → E2) :=
  contMDiff_subtype_val (I:=𝓘(ℝ,E2)) (U:=normalBallOpen r)

abbrev NormalProductModel := 𝓘(ℝ,E2).prod 𝓘(ℝ,E2)
abbrev NormalSphereProduct (r : ℝ) := NormalBall r × CellBoundary 3

theorem normalSphereProduct_val_smooth (r : ℝ) :
    ContMDiff NormalProductModel 𝓘(ℝ,E2 × E3) ∞
      (fun w : NormalSphereProduct r => (w.1.val,w.2.val)) :=
  ((normalBall_val_smooth r).comp contMDiff_fst).prodMk_space
    (cellBoundary3_val_smooth.comp contMDiff_snd)

end Poincare4D.ActualSmoothMorseNormalProducts
