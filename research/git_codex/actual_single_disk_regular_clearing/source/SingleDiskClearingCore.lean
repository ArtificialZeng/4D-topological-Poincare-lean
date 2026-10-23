import SingleDiskClearingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace Poincare4D.ActualSingleDiskRegularClearing
open ManifoldArcRealization.FiniteFamilyDiskClearing

/-- A Unit-indexed family has literally no other disks. -/
theorem singleton_otherDisks {M : Type*} (δ : ℂ → M) (i : Unit) :
    otherDisks (fun _ : Unit => δ) i = ∅ := by
  unfold otherDisks
  ext x
  simp only [mem_iUnion, mem_empty_iff_false]
  constructor
  · rintro ⟨j, hji, _⟩
    exact hji (Subsingleton.elim j i)
  · intro h
    exact False.elim h

/-- The family boundary is the original single disk boundary, pointwise. -/
theorem singleton_boundaries {M : Type*} (δ : ℂ → M) :
    boundaries (fun _ : Unit => δ) = δ '' sphere (0 : ℂ) 1 := by
  unfold boundaries
  ext x
  constructor
  · intro hx
    obtain ⟨_, h⟩ := mem_iUnion.mp hx
    exact h
  · intro hx
    exact mem_iUnion.mpr ⟨(), hx⟩

/-- Cross-disk intersection finiteness is vacuous because there are no
unequal disk indices; it is not inferred from disk self-intersection claims. -/
theorem singleton_cross {M : Type*} (δ : ℂ → M) :
    ∀ i j : Unit, i ≠ j →
      {z : ℂ | ‖z‖ < 1 ∧ (fun _ : Unit => δ) i z ∈
        (fun _ : Unit => δ) j '' closedBall (0 : ℂ) 1}.Finite := by
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
  {J : ModelWithCorners ℝ V H'}
  {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {I : ModelWithCorners ℝ ℂ H}

/-- The existing Position gives every position of the singleton family;
its cross-disk triple exclusion follows from the actual empty otherDisks. -/
theorem singleton_family_position (f : C(N,M)) (δ : ℂ → M) (E : Set ℂ) (q : ℂ)
    (hf : Position (I:=I) (J:=J) f δ E q) :
    FamilyPosition (I:=I) (J:=J) f (fun _ : Unit => δ)
      (fun _ : Unit => E) (fun _ : Unit => q) := by
  refine ⟨fun _ => hf, ?_⟩
  intro i p _
  rw [singleton_otherDisks]
  exact fun h => h

end Poincare4D.ActualSingleDiskRegularClearing
