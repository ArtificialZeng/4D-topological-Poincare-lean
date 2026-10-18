import PointSourceChart
import SSetIsoHomotopyTransport

/-! The actual point differential equivalence on a general source manifold.
This consumes the independently proved source-chart square and DeepSeek's
actual interval-homotopy transport, with the original germ definitions. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory LashofPointSourceChart

namespace LashofActualSourcePointEquivalence

universe u
variable {E M Q : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace.MetrizableSpace M] [TopologicalSpace Q] [ChartedSpace E Q]

/-- At every source point, the literal differential of regular spatial
germs has a genuine two-sided simplicial homotopy inverse. There is no
supplied local chart, realization or inverse-map hypothesis. -/
theorem actual_point_differential_homotopy_equivalence (p : M) :
    ∃ r : LashofFormalGermSSet.formal (E := E) M Q ({p} : Set M) ⟶
        LashofRegularGermSSet.regular M Q ({p} : Set M),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := E) M Q ({p} : Set M) ≫ r)
        (𝟙 (LashofRegularGermSSet.regular M Q ({p} : Set M)))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := E) M Q ({p} : Set M))
        (𝟙 (LashofFormalGermSSet.formal (E := E) M Q ({p} : Set M)))) := by
  obtain ⟨r,h0,h1⟩ :=
    LashofActualManifoldPointEquivalence.actual_point_differential_homotopy_equivalence
      (E := E) (Q := Q)
  exact DS030.nonempty_transport (regularPointIso Q p) (formalPointIso Q p)
    (LashofFormalGermSSet.differential (E := E) M Q ({p} : Set M))
    (LashofFormalGermSSet.differential (E := E) E Q ({0} : Set E))
    (point_differential_square Q p) r h0 h1

#print axioms actual_point_differential_homotopy_equivalence

end LashofActualSourcePointEquivalence
