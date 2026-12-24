import Submission.P4D.Port436
import Submission.P4D.HemisphereSelfChart

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory
open LashofHemisphereSelfChart

namespace LashofHemisphereDifferential
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {v : E} (hv : ‖v‖ = 1)

include hv in
/-- Actual comparison over the original curved hemisphere times original free
disk. Original source, target, model, carrier and differential are retained;
the proved ambient self-chart alone transports the compact-convex result. -/
theorem original_half_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ (E × F) = 4) :
    ∃ r : LashofFormalGermSSet.formal (E := E × F) (E × F) (E × F) (half (v:=v)) ⟶
        LashofRegularGermSSet.regular (E × F) (E × F) (half (v:=v)),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := E × F) (E × F) (E × F) (half (v:=v)) ≫ r)
        (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := E × F) (E × F) (E × F) (half (v:=v)))
        (𝟙 _)) := by
  let e := productChart (F:=F) hv
  have hsrc : half (v:=v) (F:=F) ⊆ e.source := half_subset_source hv
  have htgt : flatProduct hv (F:=F) ⊆ e.target := flatProduct_subset_target hv
  have hf : MapsTo e (half (v:=v)) (flatProduct hv) := by
    intro x hx
    rw [← image_half hv]
    exact mem_image_of_mem e hx
  have hb : MapsTo e.symm (flatProduct hv) (half (v:=v)) := inverse_mapsTo_flatProduct hv
  let a := LashofRegularSourceChart.chartIso (Q:=E × F) e.symm htgt hsrc hb hf
  let b := LashofFormalSourceChart.sourceIsoTo (E:=E × F) (Q:=E × F) e.symm htgt hsrc hb hf
  obtain ⟨r,h0,h1⟩ :=
    LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
      h4 (flatProduct_compact hv) (flatProduct_convex hv) (v,0) (pole_mem_flatProduct hv)
  exact DS030.nonempty_transport a b
    (LashofFormalGermSSet.differential (E:=E × F) (E × F) (E × F) (half (v:=v)))
    (LashofFormalGermSSet.differential (E:=E × F) (E × F) (E × F) (flatProduct hv))
    (LashofSourceChartDifferential.differential_square e.symm htgt hb) r h0 h1

end LashofHemisphereDifferential
#print axioms LashofHemisphereDifferential.original_half_differential_homotopy_equivalence
