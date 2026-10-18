import RegularSourceChart
import ActualManifoldPointEquivalence
import SourceChartDifferential

/-! A genuine centered local chart, with the literal source and target points.
This supplies the chart-isomorphism consumer without assuming a global chart. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory

namespace LashofPointSourceChart

universe u
variable {E M : Type u} [NormedAddCommGroup E]
  [TopologicalSpace M] [ChartedSpace E M]

def centeredChart (p : M) : OpenPartialHomeomorph E M :=
  (Homeomorph.addRight (chartAt E p p)).toOpenPartialHomeomorph.trans (chartAt E p).symm

theorem zero_mem_source (p : M) : (0 : E) ∈ (centeredChart (E := E) p).source := by
  rw [centeredChart,OpenPartialHomeomorph.trans_source]
  refine ⟨mem_univ _,?_⟩
  change 0 + chartAt E p p ∈ (chartAt E p).target
  rw [zero_add]
  exact (chartAt E p).map_source (mem_chart_source E p)

theorem centeredChart_zero (p : M) : centeredChart (E := E) p 0 = p := by
  change (chartAt E p).symm (0 + chartAt E p p) = p
  rw [zero_add]
  exact (chartAt E p).left_inv (mem_chart_source E p)

theorem point_mem_target (p : M) : p ∈ (centeredChart (E := E) p).target := by
  have h := (centeredChart (E := E) p).map_source (zero_mem_source p)
  simpa only [centeredChart_zero] using h

theorem centeredChart_symm_point (p : M) : (centeredChart (E := E) p).symm p = 0 := by
  have h := (centeredChart (E := E) p).left_inv (zero_mem_source p)
  simpa only [centeredChart_zero] using h

theorem singleton_source (p : M) : ({0} : Set E) ⊆ (centeredChart (E := E) p).source := by
  intro x hx
  rw [mem_singleton_iff.mp hx]
  exact zero_mem_source p

theorem singleton_target (p : M) : ({p} : Set M) ⊆ (centeredChart (E := E) p).target := by
  intro x hx
  rw [mem_singleton_iff.mp hx]
  exact point_mem_target p

theorem maps_singleton (p : M) : MapsTo (centeredChart (E := E) p) ({0} : Set E) {p} := by
  intro x hx
  rw [mem_singleton_iff.mp hx]
  exact mem_singleton_iff.mpr (centeredChart_zero p)

theorem symm_maps_singleton (p : M) : MapsTo (centeredChart (E := E) p).symm {p} ({0} : Set E) := by
  intro x hx
  rw [mem_singleton_iff.mp hx]
  exact mem_singleton_iff.mpr (centeredChart_symm_point p)

def regularPointIso (Q : Type u) [TopologicalSpace Q] (p : M) :
    LashofRegularGermSSet.regular M Q ({p} : Set M) ≅
      LashofRegularGermSSet.regular E Q ({0} : Set E) :=
  LashofRegularSourceChart.chartIso (centeredChart p) (singleton_source p)
    (singleton_target p) (maps_singleton p) (symm_maps_singleton p)

def formalPointIso (Q : Type u) [TopologicalSpace Q] [ChartedSpace E Q] (p : M) :
    LashofFormalGermSSet.formal (E := E) M Q ({p} : Set M) ≅
      LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) :=
  LashofFormalSourceChart.sourceIsoTo (centeredChart p) (singleton_source p)
    (singleton_target p) (maps_singleton p) (symm_maps_singleton p)

theorem point_differential_square (Q : Type u) [TopologicalSpace Q] [ChartedSpace E Q]
    [TopologicalSpace.MetrizableSpace M] (p : M) :
    LashofFormalGermSSet.differential (E := E) M Q ({p} : Set M) ≫
        (formalPointIso Q p).hom =
      (regularPointIso Q p).hom ≫ LashofFormalGermSSet.differential (E := E) E Q ({0} : Set E) :=
  LashofSourceChartDifferential.differential_square (centeredChart p)
    (singleton_source p) (maps_singleton p)

#print axioms centeredChart
#print axioms regularPointIso
#print axioms formalPointIso
#print axioms point_differential_square

end LashofPointSourceChart
