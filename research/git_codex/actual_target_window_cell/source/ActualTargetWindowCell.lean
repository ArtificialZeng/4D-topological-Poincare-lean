import ActualTargetWindowEndpoints

/-! Literal target quadrants, their actual marked faces and full floor domains.
No range of a desired product map occurs in the cell definition. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowCell

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.BingShrinking.Whitehead

/-- Signed spatial quadrant, including both separating coordinate planes. -/
def quadrant (a b : Bool) : Set (ℝ × ℂ) :=
  {x | 0 ≤ sgn a * x.2.re ∧ 0 ≤ sgn b * x.2.im}

/-- Literal target cell candidate, cut by the original two spatial planes. -/
def cell (s a b : Bool) : Set (ℝ × ℂ) := targetWindowCoord s ∩ quadrant a b

def floorFace (s a b : Bool) : Set (ℝ × ℂ) :=
  cell s a b ∩ floorSurf (xor s true)

def ceilingFace (s a b : Bool) : Set (ℝ × ℂ) :=
  cell s a b ∩ windowR s '' floorSurf (xor s true)

def outerFace (s a b : Bool) : Set (ℝ × ℂ) :=
  cell s a b ∩ {x | ‖x.2‖ = 8}

def realCutFace (s a b : Bool) : Set (ℝ × ℂ) :=
  cell s a b ∩ {x | x.2.re = 0}

def imagCutFace (s a b : Bool) : Set (ℝ × ℂ) :=
  cell s a b ∩ {x | x.2.im = 0}

/-- The actual punctured-torus portion belonging to a full floor quadrant.
In particular, this includes its lateral band; it is not just floorQ. -/
def floorDomain (s a b : Bool) : Set torSurf :=
  {m | (((floorSurfHomeo (xor s true)).symm m : floorSurf (xor s true)) : ℝ × ℂ)
    ∈ quadrant a b}

theorem mem_cell {s a b : Bool} {x : ℝ × ℂ} :
    x ∈ cell s a b ↔ x ∈ targetWindowCoord s ∧
      0 ≤ sgn a * x.2.re ∧ 0 ≤ sgn b * x.2.im := Iff.rfl

theorem cells_cover (s : Bool) :
    cell s false false ∪ cell s false true ∪ cell s true false ∪ cell s true true =
      targetWindowCoord s := by
  ext x
  simp only [cell, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro (((h | h) | h) | h) <;> exact h.1
  · intro hx
    by_cases hr : 0 ≤ x.2.re <;> by_cases hi : 0 ≤ x.2.im
    · exact Or.inl (Or.inl (Or.inl ⟨hx, by simpa [quadrant, sgn] using And.intro hr hi⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx, by simp only [quadrant, sgn, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, Set.mem_ofPred_eq]; exact ⟨hr, by linarith⟩⟩))
    · exact Or.inl (Or.inr ⟨hx, by simp only [quadrant, sgn, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, Set.mem_ofPred_eq]; exact ⟨by linarith, hi⟩⟩)
    · exact Or.inr ⟨hx, by simp only [quadrant, sgn, ite_true, neg_one_mul, Set.mem_ofPred_eq]; constructor <;> linarith⟩

theorem real_adjacent_inter (s b : Bool) :
    cell s false b ∩ cell s true b = realCutFace s false b := by
  ext x
  simp only [cell, quadrant, realCutFace, Set.mem_inter_iff, Set.mem_ofPred_eq, sgn,
    Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  constructor
  · rintro ⟨⟨hx, hr, hi⟩, _, hn, _⟩
    exact ⟨⟨hx, hr, hi⟩, by linarith⟩
  · rintro ⟨⟨hx, hr, hi⟩, he⟩
    exact ⟨⟨hx, hr, hi⟩, hx, by linarith, hi⟩

theorem imag_adjacent_inter (s a : Bool) :
    cell s a false ∩ cell s a true = imagCutFace s a false := by
  ext x
  simp only [cell, quadrant, imagCutFace, Set.mem_inter_iff, Set.mem_ofPred_eq, sgn,
    Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  constructor
  · rintro ⟨⟨hx, hr, hi⟩, _, _, hn⟩
    exact ⟨⟨hx, hr, hi⟩, by linarith⟩
  · rintro ⟨⟨hx, hr, hi⟩, he⟩
    exact ⟨⟨hx, hr, hi⟩, hx, hr, by linarith⟩

theorem opposite_inter (s : Bool) :
    cell s false false ∩ cell s true true =
      targetWindowCoord s ∩ {x | x.2 = 0} := by
  ext x
  simp only [cell, quadrant, Set.mem_inter_iff, Set.mem_ofPred_eq, sgn,
    Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  constructor
  · rintro ⟨⟨hx, hr, hi⟩, _, hnr, hni⟩
    exact ⟨hx, Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)⟩
  · rintro ⟨hx, he⟩
    simp [he, hx]

theorem floorFace_eq (s a b : Bool) :
    floorFace s a b = floorSurf (xor s true) ∩ quadrant a b := by
  ext x
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · exact fun h => ⟨⟨floorSurf_subset_targetWindowCoord s h.1, h.2⟩, h.1⟩

def floorFaceHomeomorph (s a b : Bool) : floorDomain s a b ≃ₜ floorFace s a b where
  toFun m := ⟨(floorSurfHomeo (xor s true)).symm m.val,
    (floorFace_eq s a b).symm ▸ ⟨((floorSurfHomeo (xor s true)).symm m.val).property, m.property⟩⟩
  invFun f := ⟨floorSurfHomeo (xor s true) ⟨f.val, f.property.2⟩, by
    change (((floorSurfHomeo (xor s true)).symm
      (floorSurfHomeo (xor s true) ⟨f.val, f.property.2⟩) : floorSurf (xor s true)) : ℝ × ℂ) ∈ quadrant a b
    simpa using f.property.1.2⟩
  left_inv m := by apply Subtype.ext; exact (floorSurfHomeo (xor s true)).apply_symm_apply m.val
  right_inv f := by
    apply Subtype.ext
    change (((floorSurfHomeo (xor s true)).symm
      (floorSurfHomeo (xor s true) ⟨f.val, f.property.2⟩) : floorSurf (xor s true)) : ℝ × ℂ) = f.val
    exact congrArg Subtype.val ((floorSurfHomeo (xor s true)).symm_apply_apply ⟨f.val, f.property.2⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem floorFaceHomeomorph_apply (s a b : Bool) (m : floorDomain s a b) :
    (floorFaceHomeomorph s a b m : ℝ × ℂ) =
      ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ) := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowCell
