import H345Joint

/-! Coordinate inclusion and restriction for the frozen R4 support matrix.
The disjoint handle labels determine the two canonical coordinate lifts. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace Poincare4D.H345

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

private def blockOf (σ : Handle Bc) : ℕ :=
  match σ with
  | ⟨i, .inl (.inl _)⟩ => i - 1
  | ⟨i, .inl (.inr _)⟩ => i
  | ⟨i, .inr _⟩ => i

private def rowTag (σ : Handle Bc) : Bool :=
  match σ with
  | ⟨_, .inl (.inr _)⟩ => true
  | ⟨_, .inl (.inl _)⟩ => false
  | ⟨_, .inr _⟩ => false

@[simp] private theorem row_block (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three) :
    blockOf (rowHandleR4 i k) = i := rfl

@[simp] private theorem col_block (i : ℕ) (k : ExchangedTwo Bc i) :
    blockOf (colHandleR4 i k) = i := by
  rcases k with k | (k | k) <;> rfl

@[simp] private theorem row_tag (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three) :
    rowTag (rowHandleR4 i k) = true := rfl

@[simp] private theorem col_tag (i : ℕ) (k : ExchangedTwo Bc i) :
    rowTag (colHandleR4 i k) = false := by
  rcases k with k | (k | k) <;> rfl

private theorem row_injective (i : ℕ) :
    Injective (rowHandleR4 (Bc := Bc) i) := by
  intro a b h
  simpa [rowHandleR4, hX3] using h

private theorem col_injective (i : ℕ) :
    Injective (colHandleR4 (Bc := Bc) i) := by
  intro a b h
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp [colHandleR4, hX2, hB2, hB3] at h ⊢ <;> exact h

variable (Γ : CellularExportR3 Bc)
variable (S : IncidenceSupportR4 (fun i => range (rowHandleR4 (Bc := Bc) i))
  (fun i => range (colHandleR4 (Bc := Bc) i)) (fun i => i % 2 = 1) Γ.inc)

include S in
private theorem row_inc_support (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three)
    (τ : Handle Bc) (h : Γ.chunkInc i (rowHandleR4 i k) τ ≠ 0) :
    τ ∈ range (colHandleR4 (Bc := Bc) i) := by
  by_cases hi : i % 2 = 1
  · obtain ⟨j, ⟨_, ⟨l, hl⟩, ht⟩ | ⟨_, ⟨l, hl⟩, _⟩⟩ :=
      S _ _ (by simpa [CellularExportR3.chunkInc, hi] using h)
    · have hj : j = i := by simpa using congrArg blockOf hl
      exact hj ▸ ht
    · exfalso
      simpa using congrArg rowTag hl
  · obtain ⟨j, ⟨_, _, ⟨l, hl⟩⟩ | ⟨_, ht, ⟨l, hl⟩⟩⟩ :=
      S _ _ (by simpa [CellularExportR3.chunkInc, hi] using h)
    · exfalso
      simpa using congrArg rowTag hl
    · have hj : j = i := by simpa using congrArg blockOf hl
      exact hj ▸ ht

include S in
private theorem col_inc_support (i : ℕ) (σ : Handle Bc)
    (β : ExchangedTwo Bc i) (h : Γ.chunkInc i σ (colHandleR4 i β) ≠ 0) :
    σ ∈ range (rowHandleR4 (Bc := Bc) i) := by
  by_cases hi : i % 2 = 1
  · obtain ⟨j, ⟨_, hs, ⟨l, hl⟩⟩ | ⟨_, _, ⟨l, hl⟩⟩⟩ :=
      S _ _ (by simpa [CellularExportR3.chunkInc, hi] using h)
    · have hj : j = i := by simpa using congrArg blockOf hl
      exact hj ▸ hs
    · exfalso
      simpa using congrArg rowTag hl
  · obtain ⟨j, ⟨_, ⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩, hs⟩⟩ :=
      S _ _ (by simpa [CellularExportR3.chunkInc, hi] using h)
    · exfalso
      simpa using congrArg rowTag hl
    · have hj : j = i := by simpa using congrArg blockOf hl
      exact hj ▸ hs

private def coordinateLift {α β : Type} [Finite α] (f : α ↪ β) :
    (α → ℤ) →ₗ[ℤ] (β →₀ ℤ) :=
  (Finsupp.lmapDomain ℤ ℤ f).comp (Finsupp.linearEquivFunOnFinite ℤ ℤ α).symm.toLinearMap

private theorem coordinateLift_eq {α β : Type} [Finite α] (f : α ↪ β) (v : α → ℤ) :
    coordinateLift f v = ((Finsupp.linearEquivFunOnFinite ℤ ℤ α).symm v).embDomain f := by
  rw [Finsupp.embDomain_eq_mapDomain]
  rfl

private theorem coordinateLift_support {α β : Type} [Finite α] (f : α ↪ β)
    (v : α → ℤ) {b : β} (h : b ∈ (coordinateLift f v).support) : b ∈ range f := by
  rw [coordinateLift_eq, Finsupp.support_embDomain] at h
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
  exact mem_range_self a

private theorem coordinateLift_eval {α β : Type} [Finite α] (f : α ↪ β)
    (v : α → ℤ) (a : α) : coordinateLift f v (f a) = v a := by
  rw [coordinateLift_eq, Finsupp.embDomain_apply_self]
  rfl

private theorem coordinateLift_sum {α β : Type} [Fintype α] (f : α ↪ β)
    (v : α → ℤ) (g : β → ℤ) :
    (coordinateLift f v).sum (fun b n => n * g b) = ∑ a, v a * g (f a) := by
  rw [coordinateLift_eq, Finsupp.sum_embDomain]
  exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)

private theorem sum_restrict {α β : Type} [Fintype α] (b : β →₀ ℤ)
    (f : α ↪ β) (g : β → ℤ) (hg : ∀ q ∉ range f, g q = 0) :
    (∑ a, b (f a) * g (f a)) = b.sum (fun q n => n * g q) := by
  classical
  let keys := Finset.univ.map f
  have hkeys : (∑ q ∈ keys, b q * g q) = ∑ a, b (f a) * g (f a) := by
    simp [keys, Finset.sum_map]
  rw [← hkeys]
  change (∑ q ∈ keys, b q * g q) = ∑ q ∈ b.support, b q * g q
  trans ∑ q ∈ (keys ∪ b.support), b q * g q
  · apply Finset.sum_subset Finset.subset_union_left
    intro q hq hn
    have hr : q ∉ range f := by
      rintro ⟨a, rfl⟩
      exact hn (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [hg _ hr, mul_zero]
  · symm
    apply Finset.sum_subset Finset.subset_union_right
    intro q hq hn
    simp only [Finsupp.mem_support_iff, not_not] at hn
    rw [hn, zero_mul]

private theorem matrix_apply (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three)
    (β : ExchangedTwo Bc i) : Γ.matrix i k β = Γ.chunkInc i (rowHandleR4 i k) (colHandleR4 i β) := by
  rcases β with β | (β | β) <;> rfl

include S in
/-- The exact frozen PAIRS record follows from the frozen SUPPORT of the same
incidence, using finite extension by zero and restriction of coordinates. -/
def pairCompatibility_of_support (i : ℕ) : PairCompatibilityR4 Γ i := by
  classical
  let r : Fin (Bc.raw.Xhandles i).three ↪ Handle Bc := ⟨rowHandleR4 i, row_injective i⟩
  let c : ExchangedTwo Bc i ↪ Handle Bc := ⟨colHandleR4 i, col_injective i⟩
  refine ⟨coordinateLift r, coordinateLift c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v σ hσ
    obtain ⟨k, hk⟩ := coordinateLift_support r v hσ
    exact ⟨k, hk.symm⟩
  · exact coordinateLift_eval r
  · intro v τ hτ
    obtain ⟨β, hβ⟩ := coordinateLift_support c v hτ
    exact ⟨β, hβ.symm⟩
  · exact coordinateLift_eval c
  · intro v τ _ _
    unfold tailBoundaryR4
    rw [coordinateLift_sum]
    by_cases hm : τ ∈ range c
    · obtain ⟨β, rfl⟩ := hm
      rw [coordinateLift_eval c]
      unfold CellularExportR3.boundary
      exact Finset.sum_congr rfl (fun k _ => by rw [matrix_apply]; rfl)
    · have hzero : coordinateLift c (Γ.boundary i v) τ = 0 := by
        by_contra hn
        exact hm (coordinateLift_support c _ (Finsupp.mem_support_iff.mpr hn))
      rw [hzero]
      apply Finset.sum_eq_zero
      intro k _
      rw [show Γ.chunkInc i (r k) τ = 0 by
        by_contra hn
        exact hm (row_inc_support Γ S i k τ hn), mul_zero]
  · intro b _ β
    unfold CellularExportR3.boundary tailBoundaryR4
    simp only [matrix_apply]
    exact sum_restrict b r (fun σ => Γ.chunkInc i σ (c β)) (fun σ hm => by
      by_contra hn
      exact hm (col_inc_support Γ S i σ β hn))

variable {O : H1.H1Output R} {B : BlueprintR21 O}

theorem pairsLeaf_of_support (J : JointDraft B) (S : SupportLeaf J) : PairsLeaf J :=
  fun i => ⟨pairCompatibility_of_support J.cellular S i⟩

end Poincare4D.H345
