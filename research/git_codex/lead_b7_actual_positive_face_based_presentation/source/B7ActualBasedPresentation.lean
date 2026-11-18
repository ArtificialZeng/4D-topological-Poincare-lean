import B7BasedBandGroups
import B7OneLetterWords
import B7BasedLeftRetraction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Topology
namespace Poincare4D.B7Based
open B7PositiveFaceCover
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))

/-- The false end identifies the right vertex group with its copy in the
left vertex group through the actual overlap inclusion. -/
def falseTransfer : B Q k →* A Q k :=
  (leftEndMap Q k false).comp (inverseRight Q k)

/-- The independently based true end, read at the false vertex of the
right piece using the actual vertical path. -/
def rightRelator : End (pW Q k true) →* A Q k :=
  (falseTransfer Q k).comp (rightEndMap Q k true)

abbrev ActualWords : Type := OneLetter (leftEndMap Q k true) (rightRelator Q k)

theorem ambientRight_eq : ambientRight Q k = (ambientLeft Q k).comp (falseTransfer Q k) := by
  apply MonoidHom.ext
  intro b
  have h := based_end_relations Q k (MonoidHom.id (P Q k)) false (inverseRight Q k b)
  change ambientLeft Q k (falseTransfer Q k b) =
    endWeight (stableLoop Q k) false *
      ambientRight Q k (rightEndMap Q k false (inverseRight Q k b)) *
      (endWeight (stableLoop Q k) false)⁻¹ at h
  rw [inverseRight_right] at h
  simpa [endWeight] using h.symm

theorem ambientWordRelations :
    WordRelations (leftEndMap Q k true) (rightRelator Q k) (ambientLeft Q k) (stableLoop Q k) := by
  intro d
  have h := based_end_relations Q k (MonoidHom.id (P Q k)) true d
  change ambientLeft Q k (leftEndMap Q k true d) =
    endWeight (stableLoop Q k) true *
      ambientRight Q k (rightEndMap Q k true d) *
      (endWeight (stableLoop Q k) true)⁻¹ at h
  rw [ambientRight_eq] at h
  exact h

variable {G : Type} [Group G]

theorem realizeWordRelations (f : A Q k →* G) (t : G)
    (h : WordRelations (leftEndMap Q k true) (rightRelator Q k) f t) :
    EndRelations Q k f (f.comp (falseTransfer Q k)) t := by
  intro e d
  cases e
  · change f (leftEndMap Q k false d) =
      (1 : G) * f (leftEndMap Q k false (inverseRight Q k (rightEndMap Q k false d))) * (1 : G)⁻¹
    rw [inverseRight_left]
    simp
  · exact h d

theorem actualWordUniversal (f : A Q k →* G) (t : G)
    (h : WordRelations (leftEndMap Q k true) (rightRelator Q k) f t) :
    ∃! d : P Q k →* G, d.comp (ambientLeft Q k) = f ∧ d (stableLoop Q k) = t := by
  obtain ⟨d,⟨hl,hr,ht⟩,hd⟩ := based_universal Q k f (f.comp (falseTransfer Q k)) t
    (realizeWordRelations Q k f t h)
  refine ⟨d,⟨hl,ht⟩,?_⟩
  rintro g ⟨hl',ht'⟩
  apply hd
  refine ⟨hl', ?_, ht'⟩
  rw [ambientRight_eq,← MonoidHom.comp_assoc,hl']

def wordsIn : ActualWords Q k →* P Q k :=
  wordDesc _ _ (ambientLeft Q k) (stableLoop Q k) (ambientWordRelations Q k)

@[simp] theorem wordsIn_left :
    (wordsIn Q k).comp (leftWord (leftEndMap Q k true) (rightRelator Q k)) = ambientLeft Q k :=
  wordDesc_left _ _ _ _ _

@[simp] theorem wordsIn_stable :
    wordsIn Q k (stableWord (leftEndMap Q k true) (rightRelator Q k)) = stableLoop Q k :=
  wordDesc_stable _ _ _ _ _

private theorem wordCocone :
    EndRelations Q k (leftWord (leftEndMap Q k true) (rightRelator Q k))
      ((leftWord (leftEndMap Q k true) (rightRelator Q k)).comp (falseTransfer Q k))
      (stableWord (leftEndMap Q k true) (rightRelator Q k)) :=
  realizeWordRelations Q k _ _ (wordRelations_internal _ _)

def wordsRead : P Q k →* ActualWords Q k :=
  readEnd (descend Q k _ _ _ (wordCocone Q k)) (pX Q k false)

@[simp] theorem wordsRead_left :
    (wordsRead Q k).comp (ambientLeft Q k) = leftWord (leftEndMap Q k true) (rightRelator Q k) :=
  descend_base_left Q k _ _ _ (wordCocone Q k)

@[simp] theorem wordsRead_stable :
    wordsRead Q k (stableLoop Q k) = stableWord (leftEndMap Q k true) (rightRelator Q k) :=
  descend_stable Q k _ _ _ (wordCocone Q k)

theorem wordsRead_wordsIn : (wordsRead Q k).comp (wordsIn Q k) = MonoidHom.id _ := by
  apply word_hom_ext
  · apply MonoidHom.ext
    intro a
    exact (congrArg (wordsRead Q k) (DFunLike.congr_fun (wordsIn_left Q k) a)).trans
      (DFunLike.congr_fun (wordsRead_left Q k) a)
  · exact (congrArg (wordsRead Q k) (wordsIn_stable Q k)).trans (wordsRead_stable Q k)

theorem wordsIn_wordsRead : (wordsIn Q k).comp (wordsRead Q k) = MonoidHom.id _ := by
  have h (a : A Q k) : wordsIn Q k (wordsRead Q k (ambientLeft Q k a)) = ambientLeft Q k a :=
    (congrArg (wordsIn Q k) (DFunLike.congr_fun (wordsRead_left Q k) a)).trans
      (DFunLike.congr_fun (wordsIn_left Q k) a)
  apply based_hom_ext Q k
  · apply MonoidHom.ext
    exact h
  · apply MonoidHom.ext
    intro b
    change wordsIn Q k (wordsRead Q k (ambientRight Q k b)) = ambientRight Q k b
    rw [ambientRight_eq]
    exact h (falseTransfer Q k b)
  · exact (congrArg (wordsIn Q k) (wordsRead_stable Q k)).trans (wordsIn_stable Q k)

def actualBasedEquiv : P Q k ≃* ActualWords Q k where
  toFun := wordsRead Q k
  invFun := wordsIn Q k
  left_inv x := DFunLike.congr_fun (wordsIn_wordsRead Q k) x
  right_inv x := DFunLike.congr_fun (wordsRead_wordsIn Q k) x
  map_mul' := (wordsRead Q k).map_mul

def roofBasedPresentation :
    FundamentalGroup (spaceX Q) (roofObject Q k false) ≃* ActualWords Q k :=
  (forgetVertex (pX Q k false)).symm.trans (actualBasedEquiv Q k)

def leftVertexCore :
    A Q k ≃* FundamentalGroup ↥(roofUCore Q k) (leftCoreBase Q k) :=
  (forgetVertex (pL Q k false)).trans (leftCoreGroup Q k)

def roofReturnPath : Path (roofObject Q k false) (roofObject Q k false) :=
  ((verticalVPath Q k).map continuous_subtype_val).trans
    (((roofNativeUWhisker Q k).map continuous_subtype_val).symm)

theorem stableLoop_path :
    forgetVertex (pX Q k false) (stableLoop Q k) =
      FundamentalGroup.fromPath ⟦roofReturnPath Q k⟧ := rfl

theorem roofBasedPresentation_return :
    roofBasedPresentation Q k (FundamentalGroup.fromPath ⟦roofReturnPath Q k⟧) =
      stableWord (leftEndMap Q k true) (rightRelator Q k) := by
  rw [← stableLoop_path]
  change wordsRead Q k ((forgetVertex (pX Q k false)).symm
    (forgetVertex (pX Q k false) (stableLoop Q k))) = _
  rw [MulEquiv.symm_apply_apply, wordsRead_stable]

end Poincare4D.B7Based
