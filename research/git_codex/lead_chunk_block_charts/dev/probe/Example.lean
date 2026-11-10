import ChunkBlockCharts

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ChunkBlockCharts.Example

/-- A singleton base in indices 0 and 1, empty thereafter. -/
def F (i : ℕ) := {_p : Unit // i < 2}
instance (i : ℕ) : TopologicalSpace (F i) := inferInstanceAs (TopologicalSpace {_p : Unit // i < 2})

/-- Two genuine closed slabs of the unit interval, sharing their middle face. -/
def Z (i : ℕ) : Set unitInterval :=
  {t | (i = 0 ∧ (t : ℝ) ≤ 1/2) ∨ (i = 1 ∧ 1/2 ≤ (t : ℝ))}

def localTime (i : ℕ) (t : unitInterval) : ℝ :=
  if i = 0 then 2 * (t : ℝ) else 2 * (t : ℝ) - 1

def point (i : ℕ) (s : unitInterval) : unitInterval :=
  if i = 0 then ⟨(s : ℝ)/2, by constructor <;> linarith [s.property.1, s.property.2]⟩
  else ⟨((s : ℝ)+1)/2, by constructor <;> linarith [s.property.1, s.property.2]⟩

/-- The local parameters are 2t and 2t-1, rather than the global parameter t. -/
def product (i : ℕ) : Z i ≃ₜ (F i × unitInterval) where
  toFun x := (⟨(), by rcases x.property with h | h <;> omega⟩,
    ⟨localTime i x, by
      rcases x.property with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · dsimp [localTime]; constructor <;> linarith [x.val.property.1, x.val.property.2]
      · dsimp [localTime]; constructor <;> linarith [x.val.property.1, x.val.property.2]⟩)
  invFun a := ⟨point i a.2, by
    have hi := a.1.property
    have hs := a.2.property
    by_cases h : i = 0
    · left; simp only [h, point, ite_true, true_and]
      linarith [hs.2]
    · have hi1 : i = 1 := by omega
      right; simp only [hi1, point, ite_false, Nat.one_ne_zero, true_and]
      linarith [hs.1]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rcases x.property with ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp [h, point, localTime]
  right_inv := by
    intro a
    apply Prod.ext
    · apply Subtype.ext; exact Subsingleton.elim _ _
    · apply Subtype.ext
      have hi := a.1.property
      by_cases h : i = 0
      · simp [h, point, localTime]; ring
      · have hi1 : i = 1 := by omega
        simp [hi1, point, localTime]; ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_const.subtype_mk
    · apply Continuous.subtype_mk
      dsimp [localTime]
      split_ifs <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    dsimp [point]
    split_ifs <;> fun_prop

def raw (a : Σ i, F i × unitInterval) : unitInterval :=
  (product a.1).symm a.2

def data : ChunkProducts unitInterval F where
  Z := Z
  compact := by
    intro i
    by_cases h0 : i = 0
    · subst i
      exact (show IsClosed (Z 0) from by simpa [Z] using
        (isClosed_le (continuous_subtype_val : Continuous fun t : unitInterval => (t : ℝ))
          (continuous_const : Continuous fun _ : unitInterval => (1/2 : ℝ)))).isCompact
    · by_cases h1 : i = 1
      · subst i
        exact (show IsClosed (Z 1) from by simpa [Z] using
          (isClosed_le (continuous_const : Continuous fun _ : unitInterval => (1/2 : ℝ))
            (continuous_subtype_val : Continuous fun t : unitInterval => (t : ℝ)))).isCompact
      · simp [Z, h0, h1]
  locallyFinite := by
    intro x
    refine ⟨univ, Filter.univ_mem, (Set.toFinite ({0, 1} : Set ℕ)).subset ?_⟩
    rintro i ⟨t, ht, _⟩
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  cover := by
    intro t
    by_cases h : (t : ℝ) ≤ 1/2
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, le_of_lt (lt_of_not_ge h)⟩⟩
  product := product
  seam := Setoid.ker raw
  normalForm := by intros; rfl
  face := by
    intro i j a b hij hab
    have hi := a.1.property
    have hj := b.1.property
    change raw ⟨i, a⟩ = raw ⟨j, b⟩ at hab
    have heq := congrArg (fun t : unitInterval => (t : ℝ)) hab
    change ((point i a.2) : ℝ) = ((point j b.2) : ℝ) at heq
    have ha := a.2.property
    have hb := b.2.property
    have cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      dsimp [point] at heq
      constructor <;> apply Subtype.ext <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · right
      dsimp [point] at heq
      constructor <;> apply Subtype.ext <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  line := Setoid.ker (fun _ : Σ i, F i => ())
  seam_line := by intros; rfl
  consecutive := by
    intro a b _
    have ha := a.2.property
    have hb := b.2.property
    omega

/-- The shared face is actually present, so the incidence assumptions are exercised. -/
theorem middle_face : (⟨(1/2 : ℝ), by constructor <;> norm_num⟩ : unitInterval) ∈ data.Z 0 ∧
    (⟨(1/2 : ℝ), by constructor <;> norm_num⟩ : unitInterval) ∈ data.Z 1 := by
  constructor
  · exact Or.inl ⟨rfl, le_rfl⟩
  · exact Or.inr ⟨rfl, le_rfl⟩


/-- A nontrivial seam relates distinct prism indices, with reset local time. -/
theorem seam_endpoints : data.seam.r
    ⟨0, (⟨(), by decide⟩, 1)⟩ ⟨1, (⟨(), by decide⟩, 0)⟩ := by
  change point 0 1 = point 1 0
  apply Subtype.ext
  norm_num [point]

/-- Apply the proved assembly result to the explicit two-slab model. -/
def exampleCharts : CompactBlockStage.CompactBlockCharts unitInterval (GluedProducts data) :=
  blocksOfHomeomorph (quotientHomeomorph data) data.Z data.compact data.locallyFinite data.cover

#print axioms seam_endpoints
#print axioms exampleCharts

#print axioms data
#print axioms middle_face
end Poincare4D.ChunkBlockCharts.Example
