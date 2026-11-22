import H1I3FlowFamily
import H1I3FreshStrictFeet

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3StrictLower
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem whiskered_path_mem {M : Type} [TopologicalSpace M] {p q p' q' : M}
    (lPath : Path p' p) (κ : Path p q) (rPath : Path q q') {B : Set M}
    (hl : ∀ t, lPath t ∈ B) (hκ : ∀ t, κ t ∈ B) (hr : ∀ t, rPath t ∈ B) :
    ∀ t, ((lPath.trans κ).trans rPath) t ∈ B := by
  have hs : range ((lPath.trans κ).trans rPath) ⊆ B := by
    rw [Path.trans_range,Path.trans_range]
    exact union_subset (union_subset (range_subset_iff.mpr hl) (range_subset_iff.mpr hκ))
      (range_subset_iff.mpr hr)
  exact range_subset_iff.mp hs

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem separated_path_ranges (s : Side) {p q : W U} (lower upper : Path p q)
    (hlower : ∀ t, t ≠ 0 → t ≠ 1 → lower t ∈ interiorStratum U)
    (hupper : ∀ t, upper t ∈ sideSet U s) :
    range lower ∩ range upper = {p,q} := by
  ext w
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨v,hv⟩⟩
    by_cases h0 : t = 0
    · subst t
      rw [lower.source]
      exact mem_insert p _
    by_cases h1 : t = 1
    · subst t
      rw [lower.target]
      exact mem_insert_of_mem _ (mem_singleton q)
    have hout := Set.disjoint_left.mp (interiorStratum_disjoint_side s) (hlower t h0 h1)
    exact (hout (hv ▸ hupper v)).elim
  · intro hw
    rcases mem_insert_iff.mp hw with e | e
    · subst w
      exact ⟨⟨0,lower.source⟩,⟨0,upper.source⟩⟩
    · have e' : w = q := e
      subst w
      exact ⟨⟨1,lower.target⟩,⟨1,upper.target⟩⟩

/-- The original relative classes admit strict separated lower representatives
in the very same finite layer. The spliced homotopy uses only the common band. -/
theorem finite_strict_separated_lower_paths
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    (s : Side) {ι : Type} [Finite ι] (p q : ι → W U)
    (γ δ : ∀ i, Path (p i) (q i)) (Δ : ∀ i, (γ i).Homotopy (δ i))
    (hγ : ∀ i t, γ i t ∈ X ∩ H1.band R m b)
    (hδ : ∀ i t, δ i t ∈ sideSet U s ∩ H1.band R m b)
    (hΔ : ∀ i z, Δ i z ∈ H1.band R m b) :
    ∃ F : TaggedStrictFeet (B := H1.band R m b) N s p q,
      ∃ lower : ∀ i, Path (F.foot (i,false)) (F.foot (i,true)),
      ∃ ηL : ∀ i, (((F.left i).trans (γ i)).trans (F.right i)).Homotopy (lower i),
      (∀ i z, ηL i z ∈ X ∩ H1.band R m b) ∧
      (∀ i t, lower i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ i t, t ≠ 0 → t ≠ 1 → lower i t ∈ interiorStratum U) ∧
      (∀ i t, (((F.left i).trans (δ i)).trans (F.right i)) t ∈
        sideSet U s ∩ H1.band R m b) ∧
      (∀ i, range (lower i) ∩ range (((F.left i).trans (δ i)).trans (F.right i)) =
        {F.foot (i,false),F.foot (i,true)}) ∧
      (∀ i z, ((ηL i).symm.trans (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))) z
        ∈ H1.band R m b) := by
  let B := H1.band R m b
  have hp (i : ι) : p i ∈ X ∩ (B ∩ sideSet U s) := by
    have a := hγ i 0
    have c := hδ i 0
    rw [(γ i).source] at a
    rw [(δ i).source] at c
    exact ⟨a.1,a.2,c.1⟩
  have hq (i : ι) : q i ∈ X ∩ (B ∩ sideSet U s) := by
    have a := hγ i 1
    have c := hδ i 1
    rw [(γ i).target] at a
    rw [(δ i).target] at c
    exact ⟨a.1,a.2,c.1⟩
  obtain ⟨F⟩ := finite_tagged_strict_feet N (original_band_open R m b) s p q hp hq
  let κ := fun i => ((F.left i).trans (γ i)).trans (F.right i)
  let τ := fun i => ((F.left i).trans (δ i)).trans (F.right i)
  have hκ (i : ι) : ∀ t, κ i t ∈ X ∩ B :=
    whiskered_path_mem _ _ _ (fun t => ⟨(F.left_mem i t).1,(F.left_mem i t).2.1⟩)
      (hγ i) (fun t => ⟨(F.right_mem i t).1,(F.right_mem i t).2.1⟩)
  have hτ (i : ι) : ∀ t, τ i t ∈ sideSet U s ∩ B :=
    whiskered_path_mem _ _ _ (fun t => ⟨(F.left_mem i t).2.2,(F.left_mem i t).2.1⟩)
      (hδ i) (fun t => ⟨(F.right_mem i t).2.2,(F.right_mem i t).2.1⟩)
  obtain ⟨lower,ηL,hηL,hlow,hint⟩ :=
    strict_lower_representatives_interior R m b N
      (fun i => F.foot (i,false)) (fun i => F.foot (i,true)) κ hκ
      (fun i => F.strict (i,false)) (fun i => F.strict (i,true))
  refine ⟨F,lower,ηL,hηL,hlow,hint,hτ,?_,?_⟩
  · intro i
    exact separated_path_ranges s (lower i) (τ i) (hint i) (fun t => (hτ i t).1)
  · intro i z
    apply I3Collar.trans_mem _ _ ?_ ?_ z
    · intro w
      exact (hηL i _).2
    · intro w
      apply I3Collar.hcomp_mem
      · intro j
        exact I3Collar.hcomp_mem _ _ (fun j' => (F.left_mem i j'.2).2.1) (hΔ i) j
      · intro j
        exact (F.right_mem i j.2).2.1

end Poincare4D.H1.Handle.I3StrictLower
