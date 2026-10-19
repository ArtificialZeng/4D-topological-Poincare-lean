import Poincare4D.CutParentBall
import Mathlib.Topology.Homeomorph.Lemmas

/-! The actual original folding map is a homeomorphism away from the cut.
The only removed fibers are the two complete co-core copies; all maps are
restrictions of the original fold, not new chosen geometric comparisons. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutFoldBoundaryHomeomorph
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge

def parentAway (negative : Bool) : Set (Space negative) := (cutSet negative)ᶜ

theorem isOpen_parentAway (negative : Bool) : IsOpen (parentAway negative) :=
  (isClosed_cutSet negative).isOpen_compl

def cutAway (negative : Bool) : Set (CutSpace negative) :=
  fold negative ⁻¹' parentAway negative

theorem isOpen_cutAway (negative : Bool) : IsOpen (cutAway negative) :=
  (isOpen_parentAway negative).preimage (fold negative).continuous

theorem cutAway_eq_compl_cocores (negative : Bool) :
    cutAway negative = (range (cutCocore negative false) ∪ range (cutCocore negative true))ᶜ := by
  rw [← preimage_fold_cutSet]
  rfl

def foldAway (negative : Bool) : cutAway negative → parentAway negative :=
  fun p => ⟨fold negative p,p.property⟩

theorem isQuotientMap_foldAway (negative : Bool) : IsQuotientMap (foldAway negative) :=
  (isQuotientMap_fold negative).restrictPreimage_isOpen (isOpen_parentAway negative)

theorem injective_foldAway (negative : Bool) : Function.Injective (foldAway negative) := by
  intro x y h
  have hf := congrArg Subtype.val h
  rcases (fold_eq_iff negative x y).mp hf with he | ⟨p,he|he⟩
  · exact Subtype.ext he
  all_goals
    have hx : fold negative x ∈ cutSet negative := by
      rw [he.1,fold_cutCocore]
      exact mem_range_self p
    exact (x.property hx).elim

def foldAwayHomeomorph (negative : Bool) : cutAway negative ≃ₜ parentAway negative :=
  IsHomeomorph.homeomorph (foldAway negative)
    (isHomeomorph_iff_isQuotientMap_injective.mpr
      ⟨isQuotientMap_foldAway negative,injective_foldAway negative⟩)

@[simp] theorem foldAwayHomeomorph_apply (negative : Bool) (p : cutAway negative) :
    (foldAwayHomeomorph negative p : Space negative) = fold negative p := rfl

theorem foldAwayHomeomorph_symm_fold (negative : Bool) (p : cutAway negative) :
    (foldAwayHomeomorph negative).symm ⟨fold negative p,p.property⟩ = p :=
  (foldAwayHomeomorph negative).symm_apply_apply p

def ballAway (negative : Bool) : Set (closedBall (0:CutParentBall.E4) 1) :=
  CutParentBall.ballFold negative ⁻¹' parentAway negative

theorem isOpen_ballAway (negative : Bool) : IsOpen (ballAway negative) :=
  (isOpen_parentAway negative).preimage (CutParentBall.ballFold negative).continuous

theorem preimage_ballFold_cutSet (negative : Bool) :
    CutParentBall.ballFold negative ⁻¹' cutSet negative =
      range (CutParentBall.ballCocore negative false) ∪ range (CutParentBall.ballCocore negative true) := by
  ext x
  constructor
  · intro hx
    have h : (CutParentBall.homeomorph negative).symm x ∈
        range (cutCocore negative false) ∪ range (cutCocore negative true) := by
      rw [← preimage_fold_cutSet]
      exact hx
    rcases h with ⟨p,hp⟩ | ⟨p,hp⟩
    · exact Or.inl ⟨p,(congrArg (CutParentBall.homeomorph negative) hp).trans
        ((CutParentBall.homeomorph negative).apply_symm_apply x)⟩
    · exact Or.inr ⟨p,(congrArg (CutParentBall.homeomorph negative) hp).trans
        ((CutParentBall.homeomorph negative).apply_symm_apply x)⟩
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩) <;>
      simp only [Set.mem_preimage,CutParentBall.ballFold_ballCocore] <;> exact mem_range_self p

theorem ballAway_eq_compl_feet (negative : Bool) :
    ballAway negative = (range (CutParentBall.ballCocore negative false) ∪
      range (CutParentBall.ballCocore negative true))ᶜ := by
  rw [← preimage_ballFold_cutSet]
  rfl

def ballToCutAway (negative : Bool) : ballAway negative ≃ₜ cutAway negative :=
  (CutParentBall.homeomorph negative).symm.sets rfl

def ballFoldAwayHomeomorph (negative : Bool) : ballAway negative ≃ₜ parentAway negative :=
  (ballToCutAway negative).trans (foldAwayHomeomorph negative)

@[simp] theorem ballFoldAwayHomeomorph_apply (negative : Bool) (p : ballAway negative) :
    (ballFoldAwayHomeomorph negative p : Space negative) = CutParentBall.ballFold negative p := rfl

end Poincare4D.CutFoldBoundaryHomeomorph
