import OriginalModelChartInstances
import ModelDifferential

/-! Actual downstream typechecking with ORIGINAL M/Q and original differential.
These examples are API instantiations, not additional mathematical milestones. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Poincare4D
open LashofOriginalModelChartInstances LashofFormalModelIndependence

example : Euclidean4 = EuclideanSpace ℝ (Fin 4) := rfl

section GeneralManifold
variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace Euclidean4 M] [ChartedSpace Euclidean4 Q]

example (X : Set M) :
    letI := twoChartedSpace M
    letI := twoChartedSpace Q
    LashofFormalGermSSet.formal (E := Euclidean4) M Q X ≅
      LashofFormalGermSSet.formal (E := LashofTwoHandleGeometry.Space) M Q X := by
  letI := twoChartedSpace M
  letI := twoChartedSpace Q
  exact modelIso X

example (X : Set M) :
    letI := threeChartedSpace M
    letI := threeChartedSpace Q
    LashofFormalGermSSet.formal (E := Euclidean4) M Q X ≅
      LashofFormalGermSSet.formal (E := LashofThreeHandleGeometry.Space) M Q X := by
  letI := threeChartedSpace M
  letI := threeChartedSpace Q
  exact modelIso X

variable [TopologicalSpace.MetrizableSpace M]

example (X : Set M) :
    letI := twoChartedSpace M
    letI := twoChartedSpace Q
    LashofFormalGermSSet.differential (E := Euclidean4) M Q X ≫
        (modelIso (E := Euclidean4) (E' := LashofTwoHandleGeometry.Space) (Q := Q) X).hom =
      LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space) M Q X := by
  letI := twoChartedSpace M
  letI := twoChartedSpace Q
  exact differential_square X

example (X : Set M) :
    letI := threeChartedSpace M
    letI := threeChartedSpace Q
    LashofFormalGermSSet.differential (E := Euclidean4) M Q X ≫
        (modelIso (E := Euclidean4) (E' := LashofThreeHandleGeometry.Space) (Q := Q) X).hom =
      LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space) M Q X := by
  letI := threeChartedSpace M
  letI := threeChartedSpace Q
  exact differential_square X
end GeneralManifold

/-- The model's original self atlas and original carriers also coexist with
Euclidean4 charts on that very same physical source and target. -/
example (X : Set LashofTwoHandleGeometry.Space) :
    letI := euclideanChartedSpaceOnTwo
    LashofFormalGermSSet.formal (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space X ≅
      LashofFormalGermSSet.formal (E := Euclidean4)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space X := by
  letI := euclideanChartedSpaceOnTwo
  exact modelIso X

example (X : Set LashofThreeHandleGeometry.Space) :
    letI := euclideanChartedSpaceOnThree
    LashofFormalGermSSet.formal (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space X ≅
      LashofFormalGermSSet.formal (E := Euclidean4)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space X := by
  letI := euclideanChartedSpaceOnThree
  exact modelIso X
