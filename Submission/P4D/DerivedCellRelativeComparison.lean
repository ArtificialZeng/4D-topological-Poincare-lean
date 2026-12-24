import Submission.P4D.Port436
import Submission.P4D.OriginalOneHandleUnionExtension
import Submission.P4D.OriginalZeroHandleUnionExtension
import Submission.P4D.DerivedChartNormBridge

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual derived cells in an original four-manifold chart consume the proved
relative comparisons. All PL data belong to the local Euclidean complex;
no global PL structure or desired comparison is assumed on the manifold. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory Poincare4D Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge
namespace LashofDerivedCellRelativeComparison
local instance : DecidableEq Euclidean4 := Classical.decEq Euclidean4
open LashofRelativeComparisonIsoTransport
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

/-- Exact original regular/formal restriction comparison on D and D union H. -/
abbrev CellUnionComparison (D H : Set M) : Prop :=
  StrictRelativeComparison
    (LashofRegularGermSSet.restriction (Q := Euclidean4)
      (show D ⊆ D ∪ H from subset_union_left))
    (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
      (show D ⊆ D ∪ H from subset_union_left))
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (D ∪ H))
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)

omit [T2Space M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M] in
private theorem trans_image {N : Type} [TopologicalSpace N]
    (c : OpenPartialHomeomorph N Euclidean4) (e : OpenPartialHomeomorph Euclidean4 M)
    (A : Set N) : (c.trans e) '' A = e '' (c '' A) := by
  rw [image_image]
  rfl

omit [T2Space M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M] in
private theorem core_in_trans_source {N : Type} [TopologicalSpace N]
    (c : OpenPartialHomeomorph N Euclidean4) (e : OpenPartialHomeomorph Euclidean4 M)
    {A : Set N} {H : Set Euclidean4} (hc : c.source = univ)
    (hA : c '' A = H) (hH : H ⊆ e.source) : A ⊆ (c.trans e).source := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by rw [hc]; trivial, hH (hA ▸ mem_image_of_mem c hx)⟩

variable (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
  {s : Finset Euclidean4} (hs : s ∈ R.faces)
  (hR : IsCombinatorialManifoldWithBoundary 4 R)
  (hsB : s ∉ (boundaryComplex 4 R).faces)
  (e : OpenPartialHomeomorph Euclidean4 M)
  (hCell : (derivedNeighborhoodCell R s).space ⊆ e.source)
  {D : Set M} (hD : IsClosed D)
  (hOverlap : D ∩ e '' (derivedNeighborhoodCell R s).space = e '' lowerTrace R s)

include hs hR hsB hCell hD hOverlap

/-- The actual original index-1 derived cell, with its entire lower trace. -/
theorem derived_one_union_relative_comparison (hcard : s.card = 2) :
    CellUnionComparison D (e '' (derivedNeighborhoodCell R s).space) := by
  obtain ⟨c,hsrc,_hstar,_hwhole,_hside,_hcell,_htrace,hcore,hattach⟩ :=
    exists_one_protected_expanded_chart R hs (by simp [Euclidean4]) hR hsB hcard
      univ univ ∅ isOpen_univ isOpen_univ isClosed_empty
      (subset_univ _) (disjoint_empty _) (subset_univ _)
  have hcore' : c '' LashofHandleContract.handleCore = (derivedNeighborhoodCell R s).space := hcore
  have hatt' : c '' LashofHandleContract.attaching = lowerTrace R s := hattach
  have hSource : LashofHandleContract.handleCore ⊆ (c.trans e).source :=
    core_in_trans_source c e hsrc hcore' hCell
  have hc : (c.trans e) '' LashofHandleContract.handleCore = e '' (derivedNeighborhoodCell R s).space := by
    rw [trans_image,hcore']
  have ha : (c.trans e) '' LashofHandleContract.attaching = e '' lowerTrace R s := by
    rw [trans_image,hatt']
  have ho : D ∩ (c.trans e) '' LashofHandleContract.handleCore = (c.trans e) '' LashofHandleContract.attaching := by
    rw [hc,ha]
    exact hOverlap
  have h := LashofOriginalLowHandleUnionExtension.one_union_relative_comparison hD (c.trans e) hSource ho
  change CellUnionComparison D ((c.trans e) '' LashofHandleContract.handleCore) at h
  simpa only [hc] using h

#print axioms derived_one_union_relative_comparison

/-- The actual original index-2 derived cell, with its entire lower trace. -/
theorem derived_two_union_relative_comparison (hcard : s.card = 3) :
    CellUnionComparison D (e '' (derivedNeighborhoodCell R s).space) := by
  obtain ⟨c,hsrc,_hstar,_hwhole,_hside,_hcell,_htrace,hcore,hattach,_hprev,_hsame⟩ :=
    exists_round_protected_expanded_chart R hs (by simp [Euclidean4]) hR hsB
      (k := 2) hcard (by norm_num) univ univ ∅ isOpen_univ isOpen_univ isClosed_empty
      (subset_univ _) (disjoint_empty _) (subset_univ _)
  have hcore' : c '' LashofTwoHandleGeometry.core = (derivedNeighborhoodCell R s).space := hcore
  have hatt' : c '' LashofTwoHandleGeometry.attaching = lowerTrace R s := hattach
  have hSource : LashofTwoHandleGeometry.core ⊆ (c.trans e).source :=
    core_in_trans_source c e hsrc hcore' hCell
  have hc : (c.trans e) '' LashofTwoHandleGeometry.core = e '' (derivedNeighborhoodCell R s).space := by
    rw [trans_image,hcore']
  have ha : (c.trans e) '' LashofTwoHandleGeometry.attaching = e '' lowerTrace R s := by
    rw [trans_image,hatt']
  have ho : D ∩ (c.trans e) '' LashofTwoHandleGeometry.core = (c.trans e) '' LashofTwoHandleGeometry.attaching := by
    rw [hc,ha]
    exact hOverlap
  have h := LashofOriginalHandleUnionExtension.two_union_relative_comparison hD (c.trans e) hSource ho
  change CellUnionComparison D ((c.trans e) '' LashofTwoHandleGeometry.core) at h
  simpa only [hc] using h

#print axioms derived_two_union_relative_comparison

/-- The actual original index-3 derived cell, with its entire lower trace. -/
theorem derived_three_union_relative_comparison (hcard : s.card = 4) :
    CellUnionComparison D (e '' (derivedNeighborhoodCell R s).space) := by
  obtain ⟨c,hsrc,_hstar,_hwhole,_hside,_hcell,_htrace,hcore,hattach,_hprev,_hsame⟩ :=
    exists_round_protected_expanded_chart R hs (by simp [Euclidean4]) hR hsB
      (k := 3) hcard (by norm_num) univ univ ∅ isOpen_univ isOpen_univ isClosed_empty
      (subset_univ _) (disjoint_empty _) (subset_univ _)
  have hcore' : c '' LashofThreeHandleGeometry.core = (derivedNeighborhoodCell R s).space := hcore
  have hatt' : c '' LashofThreeHandleGeometry.attaching = lowerTrace R s := hattach
  have hSource : LashofThreeHandleGeometry.core ⊆ (c.trans e).source :=
    core_in_trans_source c e hsrc hcore' hCell
  have hc : (c.trans e) '' LashofThreeHandleGeometry.core = e '' (derivedNeighborhoodCell R s).space := by
    rw [trans_image,hcore']
  have ha : (c.trans e) '' LashofThreeHandleGeometry.attaching = e '' lowerTrace R s := by
    rw [trans_image,hatt']
  have ho : D ∩ (c.trans e) '' LashofThreeHandleGeometry.core = (c.trans e) '' LashofThreeHandleGeometry.attaching := by
    rw [hc,ha]
    exact hOverlap
  have h := LashofOriginalHandleUnionExtension.three_union_relative_comparison hD (c.trans e) hSource ho
  change CellUnionComparison D ((c.trans e) '' LashofThreeHandleGeometry.core) at h
  simpa only [hc] using h

#print axioms derived_three_union_relative_comparison

/-- The actual original index-0 derived cell, with its entire lower trace. -/
theorem derived_zero_union_relative_comparison (hcard : s.card = 1) :
    CellUnionComparison D (e '' (derivedNeighborhoodCell R s).space) := by
  obtain ⟨c,hsrc,_hstar,_hwhole,_hside,_hcell,_htrace,hcore,hattach,_hprev,_hsame⟩ :=
    exists_round_protected_expanded_chart R hs (by simp [Euclidean4]) hR hsB
      (k := 0) hcard (by norm_num) univ univ ∅ isOpen_univ isOpen_univ isClosed_empty
      (subset_univ _) (disjoint_empty _) (subset_univ _)
  have hcore' : c '' LashofZeroHandle.core = (derivedNeighborhoodCell R s).space := hcore
  have hatt' : c '' LashofZeroHandle.attaching = lowerTrace R s := hattach
  have hSource : LashofZeroHandle.core ⊆ (c.trans e).source :=
    core_in_trans_source c e hsrc hcore' hCell
  have hc : (c.trans e) '' LashofZeroHandle.core = e '' (derivedNeighborhoodCell R s).space := by
    rw [trans_image,hcore']
  have ha : (c.trans e) '' LashofZeroHandle.attaching = e '' lowerTrace R s := by
    rw [trans_image,hatt']
  have ho : D ∩ (c.trans e) '' LashofZeroHandle.core = (c.trans e) '' LashofZeroHandle.attaching := by
    rw [hc,ha]
    exact hOverlap
  have h := LashofOriginalLowHandleUnionExtension.zero_union_relative_comparison hD (c.trans e) hSource ho
  change CellUnionComparison D ((c.trans e) '' LashofZeroHandle.core) at h
  simpa only [hc] using h

#print axioms derived_zero_union_relative_comparison

/-- All actual low-index derived cells in one original four-manifold chart.
The original complex supplies the chart; no desired comparison is an input. -/
theorem derived_low_index_union_relative_comparison {k : ℕ}
    (hcard : s.card = k + 1) (hk : k ≤ 3) :
    CellUnionComparison D (e '' (derivedNeighborhoodCell R s).space) := by
  interval_cases k
  · exact derived_zero_union_relative_comparison R hs hR hsB e hCell hD hOverlap hcard
  · exact derived_one_union_relative_comparison R hs hR hsB e hCell hD hOverlap hcard
  · exact derived_two_union_relative_comparison R hs hR hsB e hCell hD hOverlap hcard
  · exact derived_three_union_relative_comparison R hs hR hsB e hCell hD hOverlap hcard

#print axioms derived_low_index_union_relative_comparison
end LashofDerivedCellRelativeComparison
