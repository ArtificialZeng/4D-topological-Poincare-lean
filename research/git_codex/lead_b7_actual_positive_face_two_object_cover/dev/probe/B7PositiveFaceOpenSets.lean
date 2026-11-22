import B7RoofPositiveFaceAdjunction
import B7PositiveBoundaryOverlap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Function DifferentialGeometry.Topology
namespace Poincare4D.B7PositiveFaceCover
open B7PositiveRoot

variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

abbrev X := PositiveAdjunction s
abbrev Representatives (n : ℕ) := BoundaryCells n ⊕ OutsideRim n
abbrev quotient : Representatives n → X s := adjunctionMk (attachCell s) attachOutside
abbrev cell : BoundaryCells n → X s := adjunctionCell (attachCell s) attachOutside
abbrev outside : OutsideRim n → X s := adjunctionLower (i := attachCell s) attachOutside

def band (l u : ℝ) : Set I := {t | l < (t : ℝ) ∧ (t : ℝ) < u}
def tails : Set I := {t | (t : ℝ) < 2/5 ∨ 3/5 < (t : ℝ)}
abbrev middle : Set I := band (1/5) (4/5)

theorem isOpen_band (l u : ℝ) : IsOpen (band l u) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

theorem isOpen_tails : IsOpen tails :=
  (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)

def UCell (c : BoundaryCells n) : Prop := c.1 ≠ k ∨ c.2.2 ∈ tails
def VCell (c : BoundaryCells n) : Prop := c.1 = k ∧ c.2.2 ∈ middle

@[simp] theorem end_in_tails (e : Bool) : endTime e ∈ tails := by
  cases e
  · exact Or.inl (show (0 : ℝ) < 2/5 by norm_num)
  · exact Or.inr (show (3/5 : ℝ) < 1 by norm_num)

@[simp] theorem end_not_in_middle (e : Bool) : endTime e ∉ middle := by
  cases e
  · exact fun h => (show ¬ (1/5 : ℝ) < 0 by norm_num) h.1
  · exact fun h => (show ¬ (1 : ℝ) < 4/5 by norm_num) h.2

private def liftSet (P : BoundaryCells n → Prop) (o : Prop)
    (h : ∀ a : BoundaryTrace n, P (attachCell s a) ↔ o) : Set (X s) :=
  Quot.lift (Sum.elim P (fun _ => o)) (by
    rintro _ _ ⟨a, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact propext (h a)
    · exact (propext (h a)).symm)

def U : Set (X s) := liftSet s (UCell k) True (by
  intro a
  change ((a.1.1 ≠ k ∨ (cylinderEnd (s a.1.1) a.1.2 a.2).2 ∈ tails) ↔ True)
  rw [cylinderEnd_time]
  simp)

def V : Set (X s) := liftSet s (VCell k) False (by
  intro a
  change ((a.1.1 = k ∧ (cylinderEnd (s a.1.1) a.1.2 a.2).2 ∈ middle) ↔ False)
  rw [cylinderEnd_time]
  simp)

@[simp] theorem cell_mem_U (c : BoundaryCells n) : cell s c ∈ U s k ↔ UCell k c := Iff.rfl
@[simp] theorem cell_mem_V (c : BoundaryCells n) : cell s c ∈ V s k ↔ VCell k c := Iff.rfl
@[simp] theorem outside_mem_U (p : OutsideRim n) : outside s p ∈ U s k := trivial
@[simp] theorem outside_not_mem_V (p : OutsideRim n) : outside s p ∉ V s k := id

theorem preimage_U :
    quotient s ⁻¹' U s k = Sum.inl '' {c | UCell k c} ∪ range Sum.inr := by
  ext x
  cases x with
  | inl c =>
    change cell s c ∈ U s k ↔ Sum.inl c ∈ _
    simp
  | inr p =>
    change outside s p ∈ U s k ↔ Sum.inr p ∈ _
    simp

theorem preimage_V :
    quotient s ⁻¹' V s k = Sum.inl '' {c | VCell k c} := by
  ext x
  cases x with
  | inl c =>
    change cell s c ∈ V s k ↔ Sum.inl c ∈ _
    simp
  | inr p =>
    change outside s p ∈ V s k ↔ Sum.inr p ∈ _
    simp

private theorem open_UCell : IsOpen {c : BoundaryCells n | UCell k c} := by
  apply isOpen_sigma_iff.mpr
  intro j
  by_cases hj : j = k
  · simp [UCell,hj]
    change IsOpen ((Prod.snd : TorusCylinder → I) ⁻¹' tails)
    exact isOpen_tails.preimage (continuous_snd : Continuous (Prod.snd : TorusCylinder → I))
  · simp [UCell,hj]

private theorem open_VCell : IsOpen {c : BoundaryCells n | VCell k c} := by
  apply isOpen_sigma_iff.mpr
  intro j
  by_cases hj : j = k
  · simp [VCell,hj]
    change IsOpen ((Prod.snd : TorusCylinder → I) ⁻¹' middle)
    exact (isOpen_band (1/5) (4/5)).preimage (continuous_snd : Continuous (Prod.snd : TorusCylinder → I))
  · simp [VCell,hj]

theorem isOpen_U : IsOpen (U s k) := by
  apply (isQuotientMap_adjunctionMk (attachCell s) attachOutside).isCoinducing.isOpen_preimage.mp
  rw [preimage_U]
  exact (isOpenMap_inl _ (open_UCell k)).union isOpen_range_inr

theorem isOpen_V : IsOpen (V s k) := by
  apply (isQuotientMap_adjunctionMk (attachCell s) attachOutside).isCoinducing.isOpen_preimage.mp
  rw [preimage_V]
  exact isOpenMap_inl _ (open_VCell k)

theorem cover : U s k ∪ V s k = univ := by
  apply eq_univ_of_forall
  intro x
  refine Quot.induction_on x ?_
  intro c
  cases c with
  | inl c =>
    change UCell k c ∨ VCell k c
    by_cases hk : c.1 = k
    · by_cases ht : c.2.2 ∈ tails
      · exact Or.inl (Or.inr ht)
      · right
        refine ⟨hk, ?_⟩
        change 1/5 < (c.2.2 : ℝ) ∧ (c.2.2 : ℝ) < 4/5
        change ¬ ((c.2.2 : ℝ) < 2/5 ∨ 3/5 < (c.2.2 : ℝ)) at ht
        push Not at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact Or.inl (Or.inl hk)
  | inr p => exact Or.inl (outside_mem_U s k p)

def atCylinder (x : TorusCylinder) : X s := cell s ⟨k,x⟩

theorem continuous_atCylinder : Continuous (atCylinder s k) := by
  have h : Continuous (@Sigma.mk (Fin n) (fun _ => TorusCylinder) k) := continuous_sigmaMk
  exact (continuous_adjunctionCell _ _).comp h

theorem injective_atCylinder : Injective (atCylinder s k) := by
  intro x y h
  have h' := cellToPositive_injective s (congrArg (positiveBoundaryAdjunction s) h)
  exact eq_of_heq (Sigma.mk.inj h').2

instance t2SpaceX : T2Space (X s) := (positiveBoundaryAdjunction s).symm.t2Space

theorem embedding_atCylinder : IsClosedEmbedding (atCylinder s k) :=
  (continuous_atCylinder s k).isClosedEmbedding (injective_atCylinder s k)

theorem V_eq_image : V s k = atCylinder s k '' (Prod.snd ⁻¹' middle) := by
  ext x
  refine Quot.induction_on x ?_
  intro z
  cases z with
  | inl c =>
    constructor
    · intro h
      obtain ⟨j,q⟩ := c
      obtain ⟨hj, hq⟩ : j = k ∧ q.2 ∈ middle := h
      subst j
      exact ⟨q,hq,rfl⟩
    · rintro ⟨q,hq,he⟩
      have h' := cellToPositive_injective s (congrArg (positiveBoundaryAdjunction s) he)
      change Sigma.mk k q = c at h'
      rw [← h']
      exact ⟨rfl,hq⟩
  | inr p =>
    constructor
    · exact False.elim
    · rintro ⟨q,hq,he⟩
      have hc := (cell_eq_outside_iff s ⟨k,q⟩ p).mp
        (congrArg (positiveBoundaryAdjunction s) he)
      obtain ⟨a,ha,_⟩ := hc
      have ht : (cylinderEnd (s a.1.1) a.1.2 a.2).2 = q.2 :=
        congrArg (fun x : BoundaryCells n => x.2.2) ha
      rw [cylinderEnd_time] at ht
      exact end_not_in_middle a.1.2 (ht.symm ▸ hq)

theorem inter_eq_image : U s k ∩ V s k =
    atCylinder s k '' (Prod.snd ⁻¹' (tails ∩ middle)) := by
  rw [V_eq_image]
  ext x
  constructor
  · rintro ⟨hu,⟨q,hq,rfl⟩⟩
    exact ⟨q, ⟨(show UCell k ⟨k,q⟩ from hu).resolve_left (not_not_intro rfl), hq⟩, rfl⟩
  · rintro ⟨q, hq,rfl⟩
    exact ⟨Or.inr hq.1, q,hq.2,rfl⟩

end Poincare4D.B7PositiveFaceCover
