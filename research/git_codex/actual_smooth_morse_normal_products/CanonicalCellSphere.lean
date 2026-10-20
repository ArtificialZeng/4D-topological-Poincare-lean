import ActualBeltAmbientSmooth
import ActualNativeAttachingNeighborhood
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Literal norm-sphere and Mathlib's metric sphere are equal as sets. -/
theorem cellBoundary3_set_eq_sphere : {x : E3 | ‖x‖=1}=sphere (0:E3) 1 := by
  ext x
  simp only [mem_ofPred_eq,mem_sphere,dist_zero_right]

/-- Actual identity-underlying equivalence, with both topology directions. -/
def cellBoundary3Sphere : CellBoundary 3 ≃ₜ sphere (0:E3) 1 :=
  Homeomorph.setCongr cellBoundary3_set_eq_sphere

/-- Transport a supplied canonical atlas through a TRUE equality of subsets. -/
@[instance_reducible] def equalSetChartedSpace {X H : Type} [TopologicalSpace X] [TopologicalSpace H]
    {S T : Set X} (h : S=T) [C : ChartedSpace H T] : ChartedSpace H S := by
  subst T
  exact C

/-- The transported atlas keeps the SAME smooth transition structure. -/
theorem equalSet_isManifold {X E H : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {S T : Set X} (h : S=T)
    [ChartedSpace H T] [IsManifold I ∞ T] :
    let _ := equalSetChartedSpace (H:=H) h
    IsManifold I ∞ S := by
  subst T
  exact inferInstance

/-- The transported inclusion keeps its real smooth formula. -/
theorem equalSet_val_smooth {X E H F G : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    [ChartedSpace G X] {S T : Set X} (h : S=T) [ChartedSpace H T]
    (hv : ContMDiff I J ∞ (Subtype.val : T → X)) :
    let _ := equalSetChartedSpace (H:=H) h
    ContMDiff I J ∞ (Subtype.val : S → X) := by
  subst T
  exact hv

/-- Canonical S2 atlas on the unchanged original CellBoundary3 subtype. -/
instance cellBoundary3ChartedSpace : ChartedSpace E2 (CellBoundary 3) :=
  equalSetChartedSpace (H:=E2) cellBoundary3_set_eq_sphere

instance cellBoundary3IsManifold : IsManifold 𝓘(ℝ,E2) ∞ (CellBoundary 3) :=
  equalSet_isManifold 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere

theorem cellBoundary3_val_smooth : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E3) ∞
    (Subtype.val : CellBoundary 3 → E3) :=
  equalSet_val_smooth 𝓘(ℝ,E2) 𝓘(ℝ,E3) cellBoundary3_set_eq_sphere
    (contMDiff_coe_sphere (E:=E3) (n:=2) (m:=∞))

end Poincare4D.ActualSmoothMorseNormalProducts
