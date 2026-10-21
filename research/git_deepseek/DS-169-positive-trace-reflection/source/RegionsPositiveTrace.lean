import Poincare4D.Freedman.Casson.TreeRealization.NestedDecomposition

/-! Positive-depth trace reflection for the original finite nested regions.

The original `Related` relation remembers stage `0`.  A trace supplied on
strictly positive levels does not, but the stage-`1` common region together
with the nesting field reconstructs stage `0`.  These lemmas therefore reflect
the *original* `Related` equivalence and `limitSet` without imposing any trace
equality at depth `0`, and without shrinking, recognition, compactness,
nonemptiness, or continuity assumptions beyond the existing `Regions` data. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.RegionsPositiveTrace

open CassonDecompositionEnds

universe u v

variable {width : ℕ → ℕ}
variable {parent : ∀ n, Fin (width (n + 1)) → Fin (width n)}

/-- At positive levels, the original `Related` relation is exactly equality or
membership in a common finite region.  The stage-`0` clause is recovered from
the stage-`1` witness by `nested 0`. -/
theorem related_iff_positive {A : Type u} [TopologicalSpace A]
    (S : Regions parent A) (x y : A) :
    S.Related x y ↔
      x = y ∨ ∀ n, 0 < n → ∃ v : Fin (width n),
        x ∈ S.region n v ∧ y ∈ S.region n v := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr fun n _ => h n
  · rintro (rfl | h)
    · exact Or.inl rfl
    · refine Or.inr fun n => ?_
      cases n with
      | zero =>
          obtain ⟨v, hx, hy⟩ := h 1 (by norm_num)
          exact ⟨parent 0 v, S.nested 0 v hx, S.nested 0 v hy⟩
      | succ n =>
          exact h (n + 1) (Nat.succ_pos n)

/-- The original `limitSet` is exactly the positive-level trace.  Again the
stage-`0` component is reconstructed from the stage-`1` region by `nested 0`,
so no positivity or nonemptiness of earlier levels is assumed. -/
theorem limitSet_iff_positive {A : Type u} [TopologicalSpace A]
    (S : Regions parent A) (x : A) :
    x ∈ S.limitSet ↔
      ∀ n, 0 < n → ∃ v : Fin (width n), x ∈ S.region n v := by
  constructor
  · intro hx
    have hx' : ∀ n, x ∈ ⋃ v, S.region n v := by
      simpa only [Regions.limitSet, Set.mem_iInter] using hx
    intro n _
    exact Set.mem_iUnion.mp (hx' n)
  · intro h
    simp only [Regions.limitSet, Set.mem_iInter, Set.mem_iUnion]
    intro n
    cases n with
    | zero =>
        obtain ⟨v, hv⟩ := h 1 (by norm_num)
        exact ⟨parent 0 v, S.nested 0 v hv⟩
    | succ n =>
        exact h (n + 1) (Nat.succ_pos n)

/-- A conditional transport lemma: if `e` realizes the original regions on
every positive level through literal preimages, then it reflects the original
`Related` equivalence.  No condition at depth `0` is assumed; `nested` supplies
it.  Injectivity is used only to reflect the equality branch. -/
theorem related_iff_of_positive_trace {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B]
    (S : Regions parent A) (R : Regions parent B)
    (e : A → B) (he : Function.Injective e)
    (htrace : ∀ n, 0 < n → ∀ v : Fin (width n),
      e ⁻¹' (R.region n v) = S.region n v)
    (x y : A) :
    R.Related (e x) (e y) ↔ S.Related x y := by
  constructor
  · intro hxy
    rcases (related_iff_positive R (e x) (e y)).mp hxy with heq | hpos
    · exact (related_iff_positive S x y).mpr (Or.inl (he heq))
    · refine (related_iff_positive S x y).mpr (Or.inr ?_)
      intro n hn
      obtain ⟨v, hx, hy⟩ := hpos n hn
      have hx' : x ∈ S.region n v := by
        rw [← htrace n hn v]
        exact hx
      have hy' : y ∈ S.region n v := by
        rw [← htrace n hn v]
        exact hy
      exact ⟨v, hx', hy'⟩
  · intro hxy
    rcases (related_iff_positive S x y).mp hxy with heq | hpos
    · exact (related_iff_positive R (e x) (e y)).mpr
        (Or.inl (congrArg e heq))
    · refine (related_iff_positive R (e x) (e y)).mpr (Or.inr ?_)
      intro n hn
      obtain ⟨v, hx, hy⟩ := hpos n hn
      have hx' : e x ∈ R.region n v := by
        show x ∈ e ⁻¹' (R.region n v)
        rw [htrace n hn v]
        exact hx
      have hy' : e y ∈ R.region n v := by
        show y ∈ e ⁻¹' (R.region n v)
        rw [htrace n hn v]
        exact hy
      exact ⟨v, hx', hy'⟩

/-- A conditional transport lemma for `limitSet`, with the same positive-depth
preimage hypothesis and no injectivity assumption.  Both sides are reduced to
their positive-level traces by `limitSet_iff_positive`, and `htrace` matches
those traces level by level. -/
theorem preimage_limitSet_of_positive_trace {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B]
    (S : Regions parent A) (R : Regions parent B) (e : A → B)
    (htrace : ∀ n, 0 < n → ∀ v : Fin (width n),
      e ⁻¹' (R.region n v) = S.region n v) :
    e ⁻¹' R.limitSet = S.limitSet := by
  ext x
  rw [Set.mem_preimage, limitSet_iff_positive R (e x),
    limitSet_iff_positive S x]
  constructor
  · intro h n hn
    obtain ⟨v, hv⟩ := h n hn
    refine ⟨v, ?_⟩
    have hx : x ∈ e ⁻¹' (R.region n v) := hv
    rwa [htrace n hn v] at hx
  · intro h n hn
    obtain ⟨v, hv⟩ := h n hn
    refine ⟨v, ?_⟩
    show x ∈ e ⁻¹' (R.region n v)
    rwa [htrace n hn v]

end Poincare4D.RegionsPositiveTrace
