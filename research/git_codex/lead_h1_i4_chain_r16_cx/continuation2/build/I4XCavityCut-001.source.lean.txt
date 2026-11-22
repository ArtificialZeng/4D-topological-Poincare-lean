import I4XDrilling
import I4XDefiningCut
import I4XRepair

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem cutTail_diff_nonpos {X : Set (W U)} (g : W U → ℝ) :
    cutTail X g \ {x | g x ≤ 0} = X \ {x | g x ≤ 0} := by
  ext x
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    have hp : 0 < g x := lt_of_not_ge h.2
    exact ⟨⟨h.1, hp.le⟩, h.2⟩

/-- The new zero level is a clopen interior frontier even before checking detection. -/
theorem cutTail_zeroLevel_frontier {X : Set (W U)} (N : NeatFrontier U X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) :
    {x | g x = 0} ⊆ frontier (cutTail X g) ∧
    IsClopen {x : frontier (cutTail X g) | g x.val = 0} ∧
    {x | g x = 0} ⊆ interiorStratum U := by
  refine ⟨?_, zeroLevel_clopen_frontier_cutTail N g H, ?_⟩
  · rw [frontier_cutTail N g H]
    exact subset_union_right
  · exact fun _ hx => H.off_sides (le_of_eq hx)

theorem not_frontierComponentsMeetSide_cutTail {X : Set (W U)} (N : NeatFrontier U X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) (hne : {x | g x = 0}.Nonempty) (s : Side) :
    ¬ FrontierComponentsMeetSide s (cutTail X g) := by
  obtain ⟨hsub, hcl, hint⟩ := cutTail_zeroLevel_frontier N g H
  exact not_frontierComponentsMeetSide_of_clopen_interior s hne hsub hcl hint

/-- Detection can be computed in the old tail: the boundary representative only
has to stay nonzero after mapping into that tail. -/
theorem detectedClopenFrontier_cutTail {X : Set (W U)} {n : ℕ} (N : NeatFrontier U X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) {A : Type} [TopologicalSpace A] [Nonempty A]
    (map : C(A, X)) (hmap : ∀ a, g (map a).val = 0)
    (a : integralSingularHomology 1 A) (ha : integralSingularHomologyMap 1 map a ≠ 0) :
    DetectedClopenFrontier n (cutTail X g) := by
  let Y := cutTail X g
  let C : Set (W U) := {x | g x = 0}
  let M := minusBoundary n Y
  let D : Set M := {x | x.val.val ∈ C}
  obtain ⟨hsub, hcl, hint⟩ := cutTail_zeroLevel_frontier N g H
  have hY : Y ⊆ X := inter_subset_left
  have hYclosed := neat_isClosed (neat_cutTail N g H)
  let i : C(A,D) := ⟨fun t => ⟨⟨⟨(map t).val, hYclosed.frontier_subset (hsub (hmap t))⟩,
        Or.inl (hsub (hmap t))⟩, hmap t⟩,
      (((continuous_subtype_val.comp map.continuous).subtype_mk _).subtype_mk _).subtype_mk _⟩
  let j : C(D,Y) := (singularSubspaceInclusion M).comp (singularSubspaceInclusion D)
  let k : C(Y,X) := inc Y X hY
  have hne : C.Nonempty := Nonempty.elim inferInstance fun t : A => ⟨(map t).val, hmap t⟩
  have he : k.comp (j.comp i) = map := by
    apply ContinuousMap.ext
    intro t
    rfl
  refine ⟨C, hne, hsub, hcl, hint, integralSingularHomologyMap 1 i a, ?_⟩
  change integralSingularHomologyMap 1 j (integralSingularHomologyMap 1 i a) ≠ 0
  intro hz
  apply ha
  rw [← he, integralSingularHomologyMap_comp, LinearMap.comp_apply,
    integralSingularHomologyMap_comp, LinearMap.comp_apply, hz, map_zero]

/-- Exact obstruction witness from an admissible seed, a compact regular cut,
path reflection after cutting, and a zero-level class detected in the seed. -/
theorem admissibleObstructedTail_of_detected_cut (R : OriginalRealization U) {d m n h : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X) (ht : TailInput R d m n h X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) (hK : IsCompact {x | g x ≤ 0})
    (hj : ∀ y z : cutTail X g, Joined (inc _ _ inter_subset_left y) (inc _ _ inter_subset_left z) →
      Joined y z)
    (hp : ReflectsPathHomotopy (show cutTail X g ⊆ X from inter_subset_left))
    {A : Type} [TopologicalSpace A] [Nonempty A] (map : C(A, X)) (hmap : ∀ a, g (map a).val = 0)
    (a : integralSingularHomology 1 A) (ha : integralSingularHomologyMap 1 map a ≠ 0) :
    AdmissibleObstructedTail R d := by
  let D : InteriorDrilling X (cutTail X g) {x | g x ≤ 0} :=
    ⟨inter_subset_left, cutTail_diff_nonpos g, hK, H.inside, H.off_sides, hj, hp⟩
  exact admissibleObstructedTail_of_drilling R D N (neat_cutTail N g H) ht
    (detectedClopenFrontier_cutTail N g H map hmap a ha)

end Poincare4D.H1.Handle.I4X
