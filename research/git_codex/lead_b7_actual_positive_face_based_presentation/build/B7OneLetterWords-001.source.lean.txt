import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

open Set
namespace Poincare4D.B7Based

variable {A D : Type} [Group A] [Group D]

abbrev Words (A : Type) [Group A] := Monoid.Coprod A (FreeGroup PUnit)

def wordLeft : A →* Words A := Monoid.Coprod.inl
def wordLetter : Words A := Monoid.Coprod.inr (FreeGroup.of PUnit.unit)

def wordsRelation (leftRel rightRel : D →* A) (d : D) : Words A :=
  wordLeft (leftRel d) * (wordLetter * wordLeft (rightRel d) * (wordLetter : Words A)⁻¹)⁻¹

abbrev WordNormal (leftRel rightRel : D →* A) := Subgroup.normalClosure (range (wordsRelation leftRel rightRel))

abbrev OneLetter (leftRel rightRel : D →* A) := Words A ⧸ WordNormal leftRel rightRel

variable (leftRel rightRel : D →* A)

def leftWord : A →* OneLetter leftRel rightRel := (QuotientGroup.mk' (WordNormal leftRel rightRel)).comp wordLeft
def stableWord : OneLetter leftRel rightRel := QuotientGroup.mk' (WordNormal leftRel rightRel) wordLetter

variable {G : Type} [Group G]

def WordRelations (f : A →* G) (t : G) : Prop :=
  ∀ d, f (leftRel d) = t * f (rightRel d) * t⁻¹

private def freeRead (f : A →* G) (t : G) : Words A →* G :=
  Monoid.Coprod.lift f (FreeGroup.lift (fun _ : PUnit => t))

@[simp] private theorem freeRead_left (f : A →* G) (t : G) (a : A) :
    freeRead f t (wordLeft a) = f a := rfl

@[simp] private theorem freeRead_letter (f : A →* G) (t : G) :
    freeRead f t (wordLetter : Words A) = t := by
  change (FreeGroup.lift (fun _ : PUnit => t)) (FreeGroup.of PUnit.unit) = t
  simp

def wordDesc (f : A →* G) (t : G) (h : WordRelations leftRel rightRel f t) : OneLetter leftRel rightRel →* G :=
  QuotientGroup.lift (WordNormal leftRel rightRel) (freeRead f t) (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨d,rfl⟩
    change freeRead f t (wordsRelation leftRel rightRel d) = 1
    simp [wordsRelation,h d]))

@[simp] theorem wordDesc_left (f : A →* G) (t : G) (h : WordRelations leftRel rightRel f t) :
    (wordDesc leftRel rightRel f t h).comp (leftWord leftRel rightRel) = f := by
  ext a
  rfl

@[simp] theorem wordDesc_stable (f : A →* G) (t : G) (h : WordRelations leftRel rightRel f t) :
    wordDesc leftRel rightRel f t h (stableWord leftRel rightRel) = t := by
  change freeRead f t (wordLetter : Words A) = t
  simp

theorem wordRelations_internal :
    WordRelations leftRel rightRel (leftWord leftRel rightRel) (stableWord leftRel rightRel) := by
  intro d
  have hm : wordsRelation leftRel rightRel d ∈ WordNormal leftRel rightRel :=
    Subgroup.subset_normalClosure (mem_range_self d)
  have h := (QuotientGroup.eq_one_iff (N := WordNormal leftRel rightRel) (wordsRelation leftRel rightRel d)).mpr hm
  change QuotientGroup.mk' (WordNormal leftRel rightRel) (wordsRelation leftRel rightRel d) = 1 at h
  simp only [wordsRelation,map_mul,map_inv] at h
  exact mul_inv_eq_one.mp h

theorem word_hom_ext (f g : OneLetter leftRel rightRel →* G)
    (hl : f.comp (leftWord leftRel rightRel) = g.comp (leftWord leftRel rightRel))
    (ht : f (stableWord leftRel rightRel) = g (stableWord leftRel rightRel)) : f = g := by
  let q := QuotientGroup.mk' (WordNormal leftRel rightRel)
  have hfg : f.comp q = g.comp q := by
    apply Monoid.Coprod.hom_ext
    · exact hl
    · apply FreeGroup.ext_hom
      rintro ⟨⟩
      exact ht
  apply MonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (WordNormal leftRel rightRel) y
  exact DFunLike.congr_fun hfg x

end Poincare4D.B7Based
