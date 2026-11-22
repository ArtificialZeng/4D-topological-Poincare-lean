import I4XStatements

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def cocoreSkeleton {R : OriginalRealization U} {m n b : ℕ} {X : Set (W U)}
    {N : NeatFrontier U X} {B : Batch R m n b X N} (res : BatchResult B) : Set (W U) :=
  res.tail ∪ ⋃ i, (res.cocore i).set

/-- Glue the given cocore retraction to the identity on the new tail.
The two formulas agree on the actual new frontier. -/
theorem result_stratRetract_cocoreSkeleton {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B) (hX : IsClosed X) : StratRetract U X (cocoreSkeleton res) := by
  classical
  let Y := res.tail
  let T := trace .subtract X Y
  let D := ⋃ i, (res.cocore i).set
  obtain ⟨hsub, H, h0, hT, h1, hfix, hbot, htop⟩ := res.retract_cocore
  have htX : T ⊆ X := sdiff_subset
  have hDX : D ⊆ X := fun _ hx => htX (hsub (Or.inr hx))
  have hYsub : Y ⊆ X := res.nested
  have hYfr (x : W U) (ht : x ∈ T) (hy : x ∈ Y) : x ∈ frontier Y := by
    rw [res.closed.frontier_eq]
    exact ⟨hy, ht.2⟩
  let E : Set (unitInterval × X) := {p | p.2.val ∈ T}
  let F : Set (unitInterval × X) := {p | p.2.val ∈ Y}
  let lift : C(E, T) :=
    ⟨fun p => ⟨p.val.2.val, p.property⟩,
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let g (p : unitInterval × X) :=
    if hp : p ∈ E then H (p.1, lift ⟨p, hp⟩) else p.2.val
  have hgEq (p : E) : g p = H (p.val.1, lift p) := dite_eq_left p.property
  have hgY (p : unitInterval × X) (hp : p ∈ F) : g p = p.2.val := by
    by_cases he : p ∈ E
    · rw [hgEq ⟨p, he⟩]
      exact hfix p.1 (lift ⟨p, he⟩) (Or.inl (hYfr p.2.val he hp))
    · exact dite_eq_right he
  have hEF : E ∪ F = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    by_cases hy : p.2.val ∈ Y
    · exact Or.inr hy
    · exact Or.inl ⟨p.2.property, fun hi => hy (interior_subset hi)⟩
  have hE : IsClosed E :=
    (hX.sdiff isOpen_interior).preimage (continuous_subtype_val.comp continuous_snd)
  have hF : IsClosed F := res.closed.preimage (continuous_subtype_val.comp continuous_snd)
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    rw [← hEF]
    apply ContinuousOn.union_of_isClosed _ _ hE hF
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun p : E => g p)
      simp only [hgEq]
      exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk lift.continuous)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr hgY
  let G : C(unitInterval × X, W U) := ⟨g, hg⟩
  have hzero (x : X) : G (0, x) = x.val := by
    change g (0, x) = x.val
    by_cases he : (0, x) ∈ E
    · rw [hgEq ⟨(0, x), he⟩]
      exact h0 (lift ⟨(0, x), he⟩)
    · exact dite_eq_right he
  have hstay (t : unitInterval) (x : X) : G (t, x) ∈ X := by
    change g (t, x) ∈ X
    by_cases he : (t, x) ∈ E
    · rw [hgEq ⟨(t, x), he⟩]
      exact htX (hT t (lift ⟨(t, x), he⟩))
    · dsimp only [g]
      rw [dite_eq_right he]
      exact x.property
  have hend (x : X) : G (1, x) ∈ Y ∪ D := by
    change g (1, x) ∈ Y ∪ D
    by_cases he : (1, x) ∈ E
    · rw [hgEq ⟨(1, x), he⟩]
      rcases h1 (lift ⟨(1, x), he⟩) with hfr | hd
      · exact Or.inl (res.closed.frontier_subset hfr)
      · exact Or.inr hd
    · have hy : (1, x) ∈ F := by
        by_contra hn
        change x.val ∉ Y at hn
        exact he ⟨x.property, fun hi => hn (interior_subset hi)⟩
      rw [hgY _ hy]
      exact Or.inl hy
  have hGfix (t : unitInterval) (x : X) (hx : x.val ∈ Y ∪ D) :
      G (t, x) = x.val := by
    change g (t, x) = x.val
    rcases hx with hy | hd
    · exact hgY _ hy
    · have he : (t, x) ∈ E := hsub (Or.inr hd)
      rw [hgEq ⟨(t, x), he⟩]
      exact hfix t (lift ⟨(t, x), he⟩) (Or.inr hd)
  have hs (s : Side) (t : unitInterval) (x : X) (hx : x.val ∈ sideSet U s) :
      G (t, x) ∈ sideSet U s := by
    change g (t, x) ∈ sideSet U s
    by_cases he : (t, x) ∈ E
    · rw [hgEq ⟨(t, x), he⟩]
      cases s with
      | bottom => exact hbot t (lift ⟨(t, x), he⟩) hx
      | top => exact htop t (lift ⟨(t, x), he⟩) hx
    · dsimp only [g]
      rw [dite_eq_right he]
      exact hx
  exact ⟨union_subset hYsub hDX, G, hzero, hstay, hend, hGfix, hs .bottom, hs .top⟩

end Poincare4D.H1.Handle.I4X
