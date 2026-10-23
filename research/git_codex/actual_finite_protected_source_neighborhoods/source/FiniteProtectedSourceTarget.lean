import NativeBoundarySourceControlMain
import FiniteCompactNeighborhoods

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
namespace Poincare4D.ActualFiniteProtectedSourceNeighborhoods
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation

/-- The actual closed arc in the two-dimensional moving SOURCE chart. -/
def sourceArc {X : Type} [TopologicalSpace X] (b : OpenPartialHomeomorph X Plane) : Set X :=
  b.symm '' (Complex.ofReal '' Icc (-1 : ℝ) 1)

/-- All family data share the same stationary set and moving map. Original
arc separation and protected avoidance remain honest geometric hypotheses. -/
def finiteProtectedSourceTarget : Prop :=
  ∀ {ι X M : Type} [Finite ι] [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    (S : Set M) (g : C(X,M)) (b : ι → OpenPartialHomeomorph X Plane)
    (_hbtarget : ∀ i t, t ∈ Icc (-1 : ℝ) 1 → (t : Plane) ∈ (b i).target)
    (Um Us : ι → Set FourSpace) (_hUm : ∀ i, IsOpen (Um i)) (_hUs : ∀ i, IsOpen (Us i))
    (_hKm : ∀ i, movingZero ⊆ Um i) (_hKs : ∀ i, stationaryZero ⊆ Us i)
    (F : ∀ i, C(↥(Um i ∪ Us i),M)) (d : ι → C(Plane,M))
    (_hzero : ∀ i z, ∀ hz : (z,0) ∈ Um i ∪ Us i, F i ⟨(z,0),hz⟩ = d i z)
    (_hpre : ∀ i (p : ↥(Um i ∪ Us i)), F i p ∈ S ↔ p.val ∈ stationaryModel)
    (_hclean : ∀ i z, ‖z‖ < 1 → 0 < z.im → d i z ∉ S)
    (Jb : ι → Set ℝ) (_hJb : ∀ i, IsOpen (Jb i)) (_hIJb : ∀ i, Icc (-1 : ℝ) 1 ⊆ Jb i)
    (_hmoving : ∀ i (t u : ℝ), t ∈ Jb i → ∀ hp : ((t : Plane),(u : Plane)) ∈ Um i,
      (⟨t,u⟩ : Plane) ∈ (b i).target →
      F i ⟨((t : Plane),(u : Plane)),Or.inl hp⟩ = g ((b i).symm (⟨t,u⟩ : Plane)))
    (A : Set X) (_hA : IsClosed A)
    (_hdisjoint : Pairwise (fun i j => Disjoint (sourceArc (b i)) (sourceArc (b j))))
    (_havoid : ∀ i, Disjoint (sourceArc (b i)) A),
    (∀ i, IsCompact (sourceArc (b i))) ∧
    ∃ P : ι → Set X,
      (∀ i, IsOpen (P i) ∧ sourceArc (b i) ⊆ P i ∧ P i ⊆ Aᶜ) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
    ∃ D : ι → BoundaryData S g,
      (∀ i, (∀ z : Base (D i).η, (D i).disk z = d i z.val) ∧
        (∀ y, (D i).patch y = (b i).symm (⟨y.val 0,y.val 2⟩ : Plane)) ∧
        range (D i).patch ⊆ (b i).source ∧ range (D i).patch ⊆ P i) ∧
      Pairwise (fun i j => Disjoint (range (D i).patch) (range (D j).patch)) ∧
      (∀ x ∈ A, ∀ i, x ∉ range (D i).patch) ∧
    ∃ C : Set X, IsCompact C ∧ C ⊆ ⋃ i, range (D i).patch ∧ ∃ G : C(ℝ × X,M),
      (∀ t x, t ≤ 0 → G (t,x) = g x) ∧
      (∀ t x, x ∉ C → G (t,x) = g x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = G (1,x)) ∧
      (∀ x, G (1,x) ∈ S ↔ (∀ i, x ∉ range (D i).patch) ∧ g x ∈ S) ∧
      (∀ t x, x ∈ A → G (t,x) = g x)

end Poincare4D.ActualFiniteProtectedSourceNeighborhoods
