import Submission.P4D.Port436
import Submission.P4D.CompactConvexPointRLP
import Submission.P4D.HomotopySquareComparison
import Submission.P4D.FormalCompactConvexEquivalence
import Submission.P4D.ActualPointHomotopyEquivalence
import Submission.P4D.RegularGermKan
import Submission.P4D.SourceChartDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory

namespace LashofActualCompactConvexDifferential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

/-- The actual original differential on a compact convex carrier containing
zero is a homotopy equivalence, from the actual three sides of its square. -/
theorem actual_centered_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0K : (0:E) ∈ K) :
    ∃ r : LashofFormalGermSSet.formal (E := E) E E K ⟶
        LashofRegularGermSSet.regular E E K,
      Nonempty (SSet.Homotopy (LashofFormalGermSSet.differential (E := E) E E K ≫ r)
        (𝟙 (LashofRegularGermSSet.regular E E K))) ∧
      Nonempty (SSet.Homotopy (r ≫ LashofFormalGermSSet.differential (E := E) E E K)
        (𝟙 (LashofFormalGermSSet.formal (E := E) E E K))) := by
  obtain ⟨ra,ha0,ha1⟩ :=
    LashofCompactConvexPointRLP.exists_point_restriction_homotopy_equivalence h4 hK hconv h0K
  obtain ⟨rb,hb0,_hb1⟩ :=
    LashofFormalCompactConvexEquivalence.actual_restriction_homotopy_equivalence
      (E := E) (Q := E) h0K hK hconv
  obtain ⟨rp,hp0,hp1⟩ :=
    LashofActualPointEquivalence.actual_point_differential_homotopy_equivalence (E := E)
  exact LashofHomotopySquareComparison.exists_inverse_of_square
    (LashofRegularGermSSet.restriction (Q := E) (LashofCompactConvexBoundary.point_subset h0K))
    (LashofFormalGermSSet.restriction (E := E) (Q := E)
      (LashofCompactConvexBoundary.point_subset h0K))
    (LashofFormalGermSSet.differential (E := E) E E K)
    (LashofFormalGermSSet.differential (E := E) E E ({0}:Set E))
    (LashofFormalGermSSet.differential_restriction
      (LashofCompactConvexBoundary.point_subset h0K))
    ra rb rp ha0.some ha1.some hb0.some hp0.some hp1.some

/-- The same original differential over arbitrary original K and center p.
Recentered geometry is transported back through genuine source isomorphisms
and the actual differential square; the theorem never changes K's definition. -/
theorem actual_compact_convex_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (p : E) (hpK : p ∈ K) :
    ∃ r : LashofFormalGermSSet.formal (E := E) E E K ⟶
        LashofRegularGermSSet.regular E E K,
      Nonempty (SSet.Homotopy (LashofFormalGermSSet.differential (E := E) E E K ≫ r)
        (𝟙 (LashofRegularGermSSet.regular E E K))) ∧
      Nonempty (SSet.Homotopy (r ≫ LashofFormalGermSSet.differential (E := E) E E K)
        (𝟙 (LashofFormalGermSSet.formal (E := E) E E K))) := by
  let T : E ≃ₜ E := Homeomorph.addLeft p
  let K0 : Set E := T ⁻¹' K
  have hK0 : IsCompact K0 := T.isCompact_preimage.mpr hK
  have hconv0 : Convex ℝ K0 := hconv.translate_preimage_right p
  have hzero : (0:E) ∈ K0 := by change p + 0 ∈ K; simpa using hpK
  let e := T.toOpenPartialHomeomorph
  have hsrc : K0 ⊆ e.source := fun _ _ => Set.mem_univ _
  have htgt : K ⊆ e.target := fun _ _ => Set.mem_univ _
  have hfor : MapsTo e K0 K := fun _ hx => hx
  have hback : MapsTo e.symm K K0 := by
    intro x hx
    change T (T.symm x) ∈ K
    rwa [T.apply_symm_apply]
  let a := LashofRegularSourceChart.chartIso (Q := E) e hsrc htgt hfor hback
  let b := LashofFormalSourceChart.sourceIsoTo (E := E) (Q := E) e hsrc htgt hfor hback
  obtain ⟨r,h0,h1⟩ := actual_centered_differential_homotopy_equivalence h4 hK0 hconv0 hzero
  exact DS030.nonempty_transport a b
    (LashofFormalGermSSet.differential (E := E) E E K)
    (LashofFormalGermSSet.differential (E := E) E E K0)
    (LashofSourceChartDifferential.differential_square e hsrc hfor) r h0 h1

end LashofActualCompactConvexDifferential
#print axioms LashofActualCompactConvexDifferential.actual_centered_differential_homotopy_equivalence
#print axioms LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
