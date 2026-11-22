import I5XStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private theorem mem_frontier_iff_of_inter_eq {Z : Type} [TopologicalSpace Z]
    {A Y E : Set Z} (hA : IsClosed A) (hY : IsClosed Y)
    (hE : IsOpen E) (heq : A ∩ E = Y ∩ E) {z : Z} (hz : z ∈ E) :
    z ∈ frontier A ↔ z ∈ frontier Y := by
  have hmem : z ∈ A ↔ z ∈ Y := by
    have he := Set.ext_iff.mp heq z
    simpa only [mem_inter_iff, hz, and_true] using he
  have hInt : interior A ∩ E = interior Y ∩ E := by
    have h := congrArg interior heq
    simpa only [interior_inter, hE.interior_eq] using h
  have hIntMem : z ∈ interior A ↔ z ∈ interior Y := by
    have he := Set.ext_iff.mp hInt z
    simpa only [mem_inter_iff, hz, and_true] using he
  rw [frontier, frontier, hA.closure_eq, hY.closure_eq, mem_sdiff, mem_sdiff, hmem, hIntMem]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem TradeMove.frontier_eq_off_closure {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result) {w : W U}
    (hw : w ∉ closure M.support) : w ∈ frontier X ↔ w ∈ frontier Res.tail := by
  let E := (closure M.support)ᶜ
  have hEq : X ∩ E = Res.tail ∩ E := by
    ext z
    constructor
    · rintro ⟨ha, hz⟩
      have ho : z ∉ M.support := fun h => hz (subset_closure h)
      exact ⟨(Set.ext_iff.mp Res.outside z |>.mpr ⟨ha, ho⟩).1, hz⟩
    · rintro ⟨hy, hz⟩
      have ho : z ∉ M.support := fun h => hz (subset_closure h)
      exact ⟨(Set.ext_iff.mp Res.outside z |>.mp ⟨hy, ho⟩).1, hz⟩
  exact mem_frontier_iff_of_inter_eq (neat_isClosed N) Res.closed isClosed_closure.isOpen_compl hEq hw

/-- The old side that already lies on the preferred side of the new frontier. -/
def protectedSide (mode : Mode) (X : Set (W U)) : Set (W U) :=
  match mode with
  | .attach => interior X
  | .subtract => Xᶜ

theorem TradeMove.core_union_side_avoids_frontier {B X : Set (W U)}
    {N : NeatFrontier U X} {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result) :
    M.core.site.disk ∪ protectedSide mode X ⊆ (frontier Res.tail)ᶜ := by
  cases mode with
  | attach =>
    have hc : M.core.site.disk ⊆ interior Res.tail := Res.core_done 0
    have hs : protectedSide .attach X ⊆ interior Res.tail := interior_mono Res.nested
    exact fun _ hw hf => hf.2 (union_subset hc hs hw)
  | subtract =>
    have hc : Disjoint M.core.site.disk Res.tail := Res.core_done 0
    have hs : protectedSide .subtract X ⊆ Res.tailᶜ := compl_subset_compl.mpr Res.nested
    intro w hw hf
    have hy : w ∈ Res.tail := Res.closed.frontier_subset hf
    rcases hw with hd | hX
    · exact disjoint_left.mp hc hd hy
    · exact hs hX hy

/-- If the support meets the marked disk only in a designated cleared region,
the same disk map loses exactly the old contours in that region, for every
frozen result. The core and monotonicity fields alone clear that region. -/
theorem TradeMove.innerLevel_eq_sdiff_of_cleared_region {B X : Set (W U)}
    {N : NeatFrontier U X} {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result)
    (f : Disk 2 → W U) (D : Set (Disk 2))
    (hclear : f '' (ball 0 1 ∩ D) ⊆ M.core.site.disk ∪ protectedSide mode X)
    (hkeep : ∀ z ∈ ball (0 : Disk 2) 1, z ∉ D → f z ∉ closure M.support) :
    innerLevel Res.neat f = innerLevel N f \ D := by
  ext z
  change (z ∈ ball 0 1 ∧ Res.neat.ρ (f z) = Res.neat.c) ↔
    (z ∈ ball 0 1 ∧ N.ρ (f z) = N.c) ∧ z ∉ D
  have hnew : (Res.neat.ρ (f z) = Res.neat.c) ↔ f z ∈ frontier Res.tail := by
    rw [neat_frontier_eq Res.neat]
    rfl
  have hold : (N.ρ (f z) = N.c) ↔ f z ∈ frontier X := by
    rw [neat_frontier_eq N]
    rfl
  rw [hnew, hold]
  constructor
  · rintro ⟨hz, hf⟩
    have hn : z ∉ D := fun hd =>
      M.core_union_side_avoids_frontier Res (hclear (mem_image_of_mem f ⟨hz, hd⟩)) hf
    exact ⟨⟨hz, (M.frontier_eq_off_closure Res (hkeep z hz hn)).mpr hf⟩, hn⟩
  · rintro ⟨⟨hz, hf⟩, hn⟩
    exact ⟨hz, (M.frontier_eq_off_closure Res (hkeep z hz hn)).mp hf⟩

end Poincare4D.H1.Handle.I5X
