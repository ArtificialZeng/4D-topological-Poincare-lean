import FiberBoundaryTrace
import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient

/-!
# CL-ACTUAL-4D-FIBER-COMPACTIFICATION, CP2b: the interior block-sum version of the open-piece homeomorphism

Root dispatch `eefee34ab` allows this addendum ("If you state an interior block-sum version, it must be the ACTUAL
inverse-image subspace of V through that fixed old homeomorphism with exact original block formulas").

* The fixed old homeomorphism is the canonical `InfiniteCorrected.homeomorph T : BlockUnion T ≃ₜ Complement T`
  (`InfiniteCorrectedBlockQuotient`). Here `BlockUnion T` is the complete corrected countable block union, and
  `Complement T = S.limitSetᶜ`.
* `blockInterior T` is the ACTUAL inverse image of the open piece `V = (B ∪ L)ᶜ` through that homeomorphism. It is
  not a renamed whole `BlockUnion`; `blockInterior_eq_preimage` checks this.
* **`blockInteriorHomeomorph T : blockInterior T ≃ₜ quotientOpenPiece T`** is the old homeomorphism followed by CP2's
  `openPieceHomeomorph`. Its laws:
  - `blockInteriorHomeomorph_apply`: the value is the 4D quotient class of the old homeomorphism's value;
  - `blockInteriorHomeomorph_block`: the EXACT original block formula. A block point `blockIn T d v p` off the
    boundary goes to the class of `nodeBlock T d v p`.

No standard `ℝ⁴` or open-handle recognition is assumed or claimed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFiberCompactification

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign (rootN)
open Poincare4D.CassonDesignRealization.ArbitraryTree (RootHandle nodeBlock)
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn Complement)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

variable (T : LevelTree)

/-- The ACTUAL inverse image of the open piece in the corrected countable block union, through the fixed old
homeomorphism. -/
def blockInterior : Set (BlockUnion T) :=
  {β | ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β : Complement T) : RootHandle T) ∉
    boundarySet (rootN T)}

/-- It is EXACTLY the inverse image of the open piece `V`. -/
theorem blockInterior_eq_preimage :
    blockInterior T = (fun β => ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β :
      Complement T) : RootHandle T)) ⁻¹' openPiece T := by
  ext β
  constructor
  · intro h hBL
    rcases hBL with hB | hL
    · exact h hB
    · exact (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β).2 hL
  · intro h hB
    exact h (Or.inl hB)

theorem homeomorph_mem_openPiece (β : blockInterior T) :
    ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β.1 : Complement T) : RootHandle T) ∈
      openPiece T :=
  (Set.ext_iff.1 (blockInterior_eq_preimage T) β.1).1 β.2

/-- **The interior block-sum version of the open-piece homeomorphism.** -/
def blockInteriorHomeomorph : blockInterior T ≃ₜ quotientOpenPiece T where
  toFun β := openPieceHomeomorph T
    ⟨(CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β.1 : RootHandle T),
      homeomorph_mem_openPiece T β⟩
  invFun y := ⟨(CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).symm
      ⟨((openPieceHomeomorph T).symm y).val, fun hL => ((openPieceHomeomorph T).symm y).2 (Or.inr hL)⟩, by
    change ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T
      ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).symm _) : Complement T) :
        RootHandle T) ∉ boundarySet (rootN T)
    rw [Homeomorph.apply_symm_apply]
    exact fun hB => ((openPieceHomeomorph T).symm y).2 (Or.inl hB)⟩
  left_inv β := by
    apply Subtype.ext
    change (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).symm
      ⟨((openPieceHomeomorph T).symm (openPieceHomeomorph T
        ⟨(CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β.1 : RootHandle T),
          homeomorph_mem_openPiece T β⟩)).val, _⟩ = β.1
    simp only [Homeomorph.symm_apply_apply, Subtype.coe_eta]
  right_inv y := by
    change openPieceHomeomorph T ⟨((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T
      ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).symm _) : Complement T) :
        RootHandle T), _⟩ = y
    simp only [Homeomorph.apply_symm_apply, Subtype.coe_eta]
  continuous_toFun := by
    have h : Continuous (fun β : blockInterior T =>
        (⟨(CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β.1 : RootHandle T),
          homeomorph_mem_openPiece T β⟩ : openPiece T)) :=
      ((continuous_subtype_val.comp
        ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).continuous.comp
          continuous_subtype_val))).subtype_mk _
    exact (openPieceHomeomorph T).continuous.comp h
  continuous_invFun := by
    have h : Continuous (fun y : quotientOpenPiece T =>
        (⟨((openPieceHomeomorph T).symm y).val, fun hL => ((openPieceHomeomorph T).symm y).2 (Or.inr hL)⟩ :
          Complement T)) :=
      (continuous_subtype_val.comp (openPieceHomeomorph T).symm.continuous).subtype_mk _
    exact ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).symm.continuous.comp h).subtype_mk _

/-- The value is the 4D quotient class of the old homeomorphism's value. -/
theorem blockInteriorHomeomorph_apply (β : blockInterior T) :
    (blockInteriorHomeomorph T β).val = (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap
      ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T β.1 : Complement T) : RootHandle T) :=
  rfl

/-- **The exact original block formula**: an original block point off the boundary goes to the 4D quotient class of
its original `nodeBlock` image. -/
theorem blockInteriorHomeomorph_block (d : ℕ) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v))
    (hp : blockIn T d v p ∈ blockInterior T) :
    (blockInteriorHomeomorph T ⟨blockIn T d v p, hp⟩).val =
      (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap (nodeBlock T d v p) :=
  rfl

/-- Block-point membership in the interior is the original statement that `nodeBlock T d v p` is off the boundary. -/
theorem blockIn_mem_blockInterior_iff (d : ℕ) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    blockIn T d v p ∈ blockInterior T ↔ nodeBlock T d v p ∉ boundarySet (rootN T) :=
  Iff.rfl

end Poincare4D.ActualFiberCompactification
