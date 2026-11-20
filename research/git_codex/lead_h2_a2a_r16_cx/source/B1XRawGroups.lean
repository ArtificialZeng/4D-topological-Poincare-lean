import B1XThicken
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2F
open DifferentialGeometry.Topology

private theorem thin_of_product {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ x y : X, Subsingleton (Path.Homotopic.Quotient x y))
    (hY : ∀ x y : Y, Subsingleton (Path.Homotopic.Quotient x y))
    (x y : X × Y) : Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  have hl := (hX x.1 y.1).elim (Path.Homotopic.projLeft p) (Path.Homotopic.projLeft q)
  have hr := (hY x.2 y.2).elim (Path.Homotopic.projRight p) (Path.Homotopic.projRight q)
  rw [← Path.Homotopic.prod_projLeft_projRight p,← Path.Homotopic.prod_projLeft_projRight q]
  exact congrArg₂ Path.Homotopic.prod hl hr

private theorem thin_outside {X : Type} [TopologicalSpace X] {K F : Set X} (B : CutBand K F)
    (hF : ∀ x : F, Subsingleton (FundamentalGroup F x))
    (x y : ↥(B.region \ K)) : Subsingleton (Path.Homotopic.Quotient x y) := by
  let t : Ioo (0 : ℝ) B.ε := ⟨B.ε/2,by constructor <;> linarith [B.pos]⟩
  let : ContractibleSpace (Ioo (0 : ℝ) B.ε) := (convex_Ioo 0 B.ε).contractibleSpace ⟨t.val,t.property⟩
  let e := B.outsideChart
  exact thin_paths_of_retract ⟨e.symm,e.symm.continuous⟩ ⟨e,e.continuous⟩
    e.apply_symm_apply (thin_of_product (thin_paths_of_based_groups hF) (fun _ _ => inferInstance)) x y

/-- Marked van Kampen on the actual outward overlaps, plus the closed-shell
retraction, kills each based group of the shell. -/
theorem subsingleton_shell_of_bands {X : Type} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {K F₁ F₂ : Set X}
    (hc : IsClosed K) (hbd : frontier K ⊆ F₁ ∪ F₂)
    (B : CutBand K F₁) (D : CutBand K F₂) (hd : Disjoint B.region D.region)
    (h₁ : ∀ x : F₁, Subsingleton (FundamentalGroup F₁ x))
    (h₂ : ∀ x : F₂, Subsingleton (FundamentalGroup F₂ x))
    (hX : ∀ x : X, Subsingleton (FundamentalGroup X x))
    (z : K) : Subsingleton (FundamentalGroup K z) := by
  let U := thickened B D
  have hU : IsOpen U := open_thickened B D
  have hKU : K ⊆ U := subset_thickened B D hbd
  have hcover : U ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  have hInt : U ∩ Kᶜ = (B.region \ K) ∪ (D.region \ K) := by
    ext x
    constructor
    · rintro ⟨(h | h) | h, hx⟩
      · exact False.elim (hx (interior_subset h))
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr ⟨h,hx⟩
    · rintro (⟨h,hx⟩ | ⟨h,hx⟩)
      · exact ⟨Or.inl (Or.inr h),hx⟩
      · exact ⟨Or.inr h,hx⟩
  have hThin : ∀ x y : ↥(U ∩ Kᶜ), Subsingleton (Path.Homotopic.Quotient x y) := by
    rw [hInt]
    exact thin_paths_of_disjoint_union (B.open_region.sdiff hc) (D.open_region.sdiff hc)
      (hd.mono sdiff_subset sdiff_subset) (thin_outside B h₁) (thin_outside D h₂)
  have hz := subsingleton_left_of_thin_open_cover hU hc.isOpen_compl hcover hThin hX
  have hr : LeftInverse (thickRetract B D hd) (inc K U hKU) := fun x =>
    Subtype.ext (thickRetract_fixes B D hd _ x.property)
  have hpath := thin_paths_of_retract (inc K U hKU) (thickRetract B D hd) hr
    (thin_paths_of_based_groups hz) z z
  exact End.homEquiv.injective.subsingleton

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem actual_locally_path_connected : LocallyPathConnectedSpace (W U) := by
  let : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact (CappedBoundary.cappedOpen U).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace

private theorem frontier_groups (O : AnchoredOutput seed) (n : ℕ)
    (z : frontier (O.ends.raw.tail n)) :
    Subsingleton (FundamentalGroup (frontier (O.ends.raw.tail n)) z) := by
  by_cases hn : 0 < n
  · exact O.ends.raw.frontier_pi1 n hn z
  · obtain ⟨x,hx⟩ := z
    rw [Nat.eq_zero_of_not_pos hn,O.ends.raw.zero,frontier_univ] at hx
    exact hx.elim

/-- Actual H1 improvement 5 on the two frontiers gives the first B1 clause
for every ordered raw window, including the empty zero frontier. -/
theorem raw_shell_groups (O : AnchoredOutput seed) {n m : ℕ}
    (hnm : n < m) (z : ↥(O.ends.raw.tail n \ interior (O.ends.raw.tail m))) :
    Subsingleton (FundamentalGroup ↥(O.ends.raw.tail n \ interior (O.ends.raw.tail m)) z) := by
  let : LocallyPathConnectedSpace (W U) := actual_locally_path_connected
  let : SimplyConnectedSpace (W U) := seed.simply_connected
  obtain ⟨B,D,hd⟩ := shell_bands O hnm
  exact subsingleton_shell_of_bands (shell_closed O n m) (shell_frontier_subset O n m)
    B D hd (frontier_groups O n) (frontier_groups O m) (fun _ => inferInstance) z

theorem raw_Y_groups {O : AnchoredOutput seed} {w : Windows O}
    (h : E1SelectionR2 w) (i : ℕ) (z : w.Y i) :
    Subsingleton (FundamentalGroup (w.Y i) z) :=
  raw_shell_groups O (h.1.2.2.1 i).1 z

theorem raw_Q_groups {O : AnchoredOutput seed} {w : Windows O}
    (h : E1SelectionR2 w) (i : ℕ) (z : w.Q i) :
    Subsingleton (FundamentalGroup (w.Q i) z) :=
  raw_shell_groups O (h.1.2.2.1 i).2.1 z

end Poincare4D.B1X
