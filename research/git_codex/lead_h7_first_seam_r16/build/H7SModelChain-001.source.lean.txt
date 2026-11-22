import H7SModelBands
import H7SStatementsR2

/-! Three certified exchanged carriers in a cylinder over two copies of S⁴.
The even chunks are the two lower bands, with their handle direction reversed.
The odd chunk is the upper band on both components. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S.Model

open Section10Skeleton Section10H6 ProperCobordism
open Section10H6.Sanity (pt pt_eta emptyHomeo)

abbrev Base := Sphere4 ⊕ Sphere4
abbrev modelU : Opens Base := ⊤
abbrev Ambient := W modelU

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

theorem zero_half : (0 : unitInterval) < half := by
  change (0 : ℝ) < 1 / 2
  norm_num

theorem half_one : half < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1
  norm_num

abbrev left : Sphere4 → Base := Sum.inl
abbrev right : Sphere4 → Base := Sum.inr

abbrev lowLeft : RelTriad modelU := band continuous_inl Sum.inl_injective zero_half
abbrev high : RelTriad modelU := band (Q := Base) continuous_id Function.injective_id half_one
abbrev lowRight : RelTriad modelU := band continuous_inr Sum.inr_injective zero_half

def emptyTriad : RelTriad modelU where
  carrier := ∅
  lower := ∅
  upper := ∅
  side := ∅
  edge := ∅
  boundary := ∅
  compact := isCompact_empty
  lower_compact := isCompact_empty
  upper_compact := isCompact_empty
  side_compact := isCompact_empty
  lower_in := subset_rfl
  upper_in := subset_rfl
  side_in := subset_rfl
  boundary_eq := by simp
  edge_eq := by simp
  side_chart := emptyHomeo _ _
  side_lower x := x.property.elim
  side_upper x := x.property.elim

def emptyCert : TopCertificate emptyTriad where
  closed_embedding := isClosed_empty.isClosedEmbedding_subtypeVal
  ends_disjoint := by change Disjoint (∅ : Set Ambient) ∅; simp
  manifold x := x.property.elim
  lower_manifold x := x.property.elim
  upper_manifold x := x.property.elim
  edge_manifold x := x.property.elim
  lowerCollar := emptyFaceCollar _ _ rfl
  upperCollar := emptyFaceCollar _ _ rfl
  sideCollar := emptyFaceCollar _ _ rfl
  lower_collar_side q := q.1.property.elim
  upper_collar_side q := q.1.property.elim
  side_collar_lower q := q.1.property.elim
  side_collar_upper q := q.1.property.elim

def emptyProd : TriadProduct emptyTriad where
  e := emptyHomeo (∅ : Set Ambient) ((∅ : Set Ambient) × unitInterval)
  lower x := x.property.elim
  upper x := x.property.elim
  side x := x.property.elim

def rawTriad : ℕ → RelTriad modelU
  | 0 => flipTriad lowLeft
  | 1 => high
  | 2 => flipTriad lowRight
  | _ + 3 => emptyTriad

def rawCert : ∀ i, TopCertificate (rawTriad i)
  | 0 => flipCertificate (bandCert continuous_inl Sum.inl_injective zero_half)
  | 1 => bandCert (Q := Base) continuous_id Function.injective_id half_one
  | 2 => flipCertificate (bandCert continuous_inr Sum.inr_injective zero_half)
  | _ + 3 => emptyCert

def rawProd : ∀ i, TriadProduct (rawTriad i)
  | 0 => flipProduct (bandProd continuous_inl Sum.inl_injective zero_half)
  | 1 => bandProd (Q := Base) continuous_id Function.injective_id half_one
  | 2 => flipProduct (bandProd continuous_inr Sum.inr_injective zero_half)
  | _ + 3 => emptyProd

theorem raw_empty_of_large {i : ℕ} (hi : 3 ≤ i) : rawTriad i = emptyTriad := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  rw [hk, Nat.add_comm]
  rfl

theorem raw_small {i : ℕ} {x : Ambient} (hx : x ∈ (rawTriad i).carrier) : i < 3 := by
  by_contra hi
  rw [raw_empty_of_large (by omega)] at hx
  exact hx.elim

theorem raw_side_empty (i : ℕ) : (rawTriad i).side = ∅ := by
  by_cases hi : i < 3
  · interval_cases i <;> rfl
  · rw [raw_empty_of_large (by omega)]; rfl

theorem carrier0 (x : Ambient) :
    x ∈ (rawTriad 0).carrier ↔ x.val.1 ∈ range left ∧ x.val.2 ≤ half := by
  have h : (0 : unitInterval) ≤ x.val.2 := x.val.2.property.1
  simpa [rawTriad, flipTriad, left, right, h] using (mem_band_carrier continuous_inl Sum.inl_injective zero_half x)

theorem carrier1 (x : Ambient) :
    x ∈ (rawTriad 1).carrier ↔ half ≤ x.val.2 := by
  have h : x.val.2 ≤ (1 : unitInterval) := x.val.2.property.2
  simpa [rawTriad, flipTriad, left, right, h] using (mem_band_carrier (Q := Base) continuous_id Function.injective_id half_one x)

theorem carrier2 (x : Ambient) :
    x ∈ (rawTriad 2).carrier ↔ x.val.1 ∈ range right ∧ x.val.2 ≤ half := by
  have h : (0 : unitInterval) ≤ x.val.2 := x.val.2.property.1
  simpa [rawTriad, flipTriad, left, right, h] using (mem_band_carrier continuous_inr Sum.inr_injective zero_half x)

theorem lower0 (x : Ambient) :
    x ∈ (rawTriad 0).lower ↔ x.val.1 ∈ range left ∧ x.val.2 = half :=
  mem_band_upper continuous_inl Sum.inl_injective zero_half x

theorem lower1 (x : Ambient) :
    x ∈ (rawTriad 1).lower ↔ x.val.2 = half := by
  simpa [rawTriad] using (mem_band_lower (Q := Base) continuous_id Function.injective_id half_one x)

theorem lower2 (x : Ambient) :
    x ∈ (rawTriad 2).lower ↔ x.val.1 ∈ range right ∧ x.val.2 = half :=
  mem_band_upper continuous_inr Sum.inr_injective zero_half x

theorem upper0 (x : Ambient) :
    x ∈ (rawTriad 0).upper ↔ x.val.1 ∈ range left ∧ x.val.2 = 0 :=
  mem_band_lower continuous_inl Sum.inl_injective zero_half x

theorem upper1 (x : Ambient) :
    x ∈ (rawTriad 1).upper ↔ x.val.2 = 1 := by
  simpa [rawTriad] using (mem_band_upper (Q := Base) continuous_id Function.injective_id half_one x)

theorem upper2 (x : Ambient) :
    x ∈ (rawTriad 2).upper ↔ x.val.1 ∈ range right ∧ x.val.2 = 0 :=
  mem_band_lower continuous_inr Sum.inr_injective zero_half x

theorem disjoint_branches {p : Base} (h₀ : p ∈ range left) (h₁ : p ∈ range right) : False := by
  obtain ⟨a, rfl⟩ := h₀
  obtain ⟨b, he⟩ := h₁
  cases he

def rawSystem : ChunkSystem modelU where
  Z := rawTriad
  certificate := rawCert
  product := rawProd
  cover := by
    intro x
    rcases le_total half x.val.2 with ht | ht
    · exact ⟨1, (carrier1 x).mpr ht⟩
    · generalize hx : x.val.1 = p
      cases p with
      | inl p => exact ⟨0, (carrier0 x).mpr ⟨⟨p, hx.symm⟩, ht⟩⟩
      | inr p => exact ⟨2, (carrier2 x).mpr ⟨⟨p, hx.symm⟩, ht⟩⟩
  locallyFinite := by
    intro x
    refine ⟨univ, Filter.univ_mem, (finite_lt_nat 3).subset ?_⟩
    rintro i ⟨y, hy, _⟩
    exact raw_small hy

theorem modelIncidence : ExchangedSeamIncidence rawSystem.Z := by
  intro i j x hij hi hj _
  have hi' := raw_small hi
  have hj' := raw_small hj
  interval_cases i <;> interval_cases j <;> try contradiction
  · obtain ⟨hL, hle⟩ := (carrier0 x).mp hi
    have he := le_antisymm hle ((carrier1 x).mp hj)
    exact ⟨by decide, (lower0 x).mpr ⟨hL, he⟩, (lower1 x).mpr he⟩
  · exact (disjoint_branches ((carrier0 x).mp hi).1 ((carrier2 x).mp hj).1).elim
  · obtain ⟨hL, hle⟩ := (carrier0 x).mp hj
    have he := le_antisymm hle ((carrier1 x).mp hi)
    exact ⟨by decide, (lower1 x).mpr he, (lower0 x).mpr ⟨hL, he⟩⟩
  · obtain ⟨hR, hle⟩ := (carrier2 x).mp hj
    have he := le_antisymm hle ((carrier1 x).mp hi)
    exact ⟨by decide, (lower1 x).mpr he, (lower2 x).mpr ⟨hR, he⟩⟩
  · exact (disjoint_branches ((carrier0 x).mp hj).1 ((carrier2 x).mp hi).1).elim
  · obtain ⟨hR, hle⟩ := (carrier2 x).mp hi
    have he := le_antisymm hle ((carrier1 x).mp hj)
    exact ⟨by decide, (lower2 x).mpr ⟨hR, he⟩, (lower1 x).mpr he⟩

def spherePoint : Sphere4 := ⟨EuclideanSpace.single (0 : Fin 5) (1 : ℝ), by simp [Sphere4]⟩

theorem both_model_seams :
    ((rawTriad 0).lower ∩ (rawTriad 1).lower).Nonempty ∧
      ((rawTriad 2).lower ∩ (rawTriad 1).lower).Nonempty := by
  exact ⟨⟨pt Base (left spherePoint) half, (lower0 _).mpr ⟨mem_range_self _, rfl⟩,
      (lower1 _).mpr rfl⟩,
    ⟨pt Base (right spherePoint) half, (lower2 _).mpr ⟨mem_range_self _, rfl⟩,
      (lower1 _).mpr rfl⟩⟩

end Poincare4D.H7S.Model
