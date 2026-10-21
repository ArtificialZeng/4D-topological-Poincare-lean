import BoundaryQuotientEmbedding
import NestedQuotientExterior

/-!
# CL-ACTUAL-4D-FIBER-COMPACTIFICATION, CP0 + CP1 + CP2: whole fibers, the boundary image, and the open piece

Root dispatch `eefee34ab`.

The task notation is: `H = ArbitraryTree.RootHandle T`, `S = ArbitraryTree.actualRegions T` (the FULL 4D regions),
`B = boundarySet (rootN T)`, `Sb = rootActualRegions T`, `q = S.quotientMap`, `L = S.limitSet`, `QB = q '' B`. Every
name is kept qualified in the statements.

* **CP0.**
  - `val_image_branchFiber`: `Subtype.val '' Sb.branchFiber b = S.branchFiber b ∩ B` for EVERY original branch `b`.
  - `nonempty_branchFiber_inter_boundary`: that intersection is nonempty (old `nonempty_branchFiber`).
  - `val_image_limitSet`: `Subtype.val '' Sb.limitSet = L ∩ B`.
  - `image_limitSet_subset`: `q '' L ⊆ QB`.

  All of these come from the frozen original trace (`mem_range_actualPoint_of_region`, `forall_level_iff`). No whole
  4D fiber is assumed to lie in `B`.
* **CP1.**
  - `preimage_boundaryImage`: `q ⁻¹' QB = B ∪ L`. The forward direction uses the old singleton classes off `L`; the
    reverse uses the unique branch and CP0.
  - `image_openPiece`: `q` sends `V = (B ∪ L)ᶜ` EXACTLY onto `Y = QBᶜ`.
  - `openPiece_singleton`: the fibers over `V` are singletons.
* **CP2.** `openPieceHomeomorph T : V ≃ₜ Y`.
  - Its forward map is EXACTLY `x ↦ q x.val`, and its inverse is the restriction of DS167's `exteriorHomeomorph S`
    (`7714e7570`, reused as compiled).
  - Both inverse laws and both continuities hold, together with the representative and inverse formulas.
  - Neither open piece is assumed compact.

Not claimed: recognition of `K_Q`, that its manifold frontier is `QB`, a complete radial design, six-stage control,
raw framing, Casson standardness, Whitney/DET, a proper product or Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFiberCompactification

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign (rootN actualPoint)
open Poincare4D.ActualResidualQuotient (rootActualRegions TreeBranch)
open Poincare4D.ActualBoundaryTrace
open Poincare4D.CassonDesignRealization.ArbitraryTree (RootHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

variable (T : LevelTree)

/-! ## CP0: whole fibers and the boundary trace -/

/-- **The whole-fiber boundary trace**: the 3D boundary branch fiber is EXACTLY the boundary part of the 4D branch
fiber. -/
theorem val_image_branchFiber (b : TreeBranch T) :
    Subtype.val '' (rootActualRegions T).branchFiber b =
      (CassonDesignRealization.ArbitraryTree.actualRegions T).branchFiber b ∩ boundarySet (rootN T) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_iInter.2 fun n => ?_, x.2⟩
    obtain ⟨a, ha⟩ := mem_iInter.1 hx n
    rw [← ha]
    exact ⟨cofaceParam _ a, rfl⟩
  · rintro ⟨hy, hB⟩
    refine ⟨⟨y, hB⟩, mem_iInter.2 fun n => ?_, rfl⟩
    have hlev : ∀ m, (⟨y, hB⟩ : BoundarySphere (rootN T)) ∈ range (actualPoint T (m + 1) (b.val (m + 1))) :=
      fun m => mem_range_actualPoint_of_region T m (b.val (m + 1)) ⟨y, hB⟩ (mem_iInter.1 hy (m + 1))
    cases n with
    | zero =>
      have h1 := (rootActualRegions T).nested 0 (b.val (0 + 1)) (hlev 0)
      simpa only [b.property 0] using h1
    | succ m => exact hlev m

/-- The boundary part of every whole 4D branch fiber is NONEMPTY. -/
theorem nonempty_branchFiber_inter_boundary (b : TreeBranch T) :
    ((CassonDesignRealization.ArbitraryTree.actualRegions T).branchFiber b ∩ boundarySet (rootN T)).Nonempty := by
  rw [← val_image_branchFiber]
  exact ((rootActualRegions T).nonempty_branchFiber b).image _

/-- **The limit-set trace**: `Subtype.val '' Sb.limitSet = L ∩ B`. -/
theorem val_image_limitSet :
    Subtype.val '' (rootActualRegions T).limitSet =
      (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet ∩ boundarySet (rootN T) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x.2⟩
    have h := (forall_level_iff T x x).2 fun n => by
      obtain ⟨v, hv⟩ := mem_iUnion.1 (mem_iInter.1 hx n)
      exact ⟨v, hv, hv⟩
    exact mem_iInter.2 fun n => by
      obtain ⟨v, hv, -⟩ := h n
      exact mem_iUnion.2 ⟨v, hv⟩
  · rintro ⟨hy, hB⟩
    refine ⟨⟨y, hB⟩, ?_, rfl⟩
    have h := (forall_level_iff T ⟨y, hB⟩ ⟨y, hB⟩).1 fun n => by
      obtain ⟨v, hv⟩ := mem_iUnion.1 (mem_iInter.1 hy n)
      exact ⟨v, hv, hv⟩
    exact mem_iInter.2 fun n => by
      obtain ⟨v, hv, -⟩ := h n
      exact mem_iUnion.2 ⟨v, hv⟩

/-- `q '' L ⊆ QB`. -/
theorem image_limitSet_subset :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ''
        (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet ⊆
      (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨b, hb, -⟩ := (CassonDesignRealization.ArbitraryTree.actualRegions T).exists_unique_branch hx
  obtain ⟨z, hzb, hzB⟩ := nonempty_branchFiber_inter_boundary T b
  refine ⟨z, hzB, ?_⟩
  apply ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap_eq_iff _ _).2
  exact (CassonDesignRealization.ArbitraryTree.actualRegions T).related_trans
    ((CassonDesignRealization.ArbitraryTree.actualRegions T).related_symm
      (((CassonDesignRealization.ArbitraryTree.actualRegions T).related_branchPoint_iff b z).2 hzb))
    (((CassonDesignRealization.ArbitraryTree.actualRegions T).related_branchPoint_iff b x).2 hb)

/-! ## CP1: the exact preimage of the boundary image -/

/-- **`q ⁻¹' QB = B ∪ L`.** -/
theorem preimage_boundaryImage :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ⁻¹'
        ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)) =
      boundarySet (rootN T) ∪ (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet := by
  ext x
  constructor
  · rintro ⟨y, hyB, hyx⟩
    by_cases hx : x ∈ (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet
    · exact Or.inr hx
    · left
      have hyx' := ((CassonDesignRealization.ArbitraryTree.actualRegions T).singleton_off_limit hx y).1 hyx
      rw [← hyx']
      exact hyB
  · rintro (hB | hL)
    · exact ⟨x, hB, rfl⟩
    · exact image_limitSet_subset T ⟨x, hL, rfl⟩

/-- The actual open piece `V = H \ (B ∪ L)`. -/
def openPiece : Set (RootHandle T) :=
  (boundarySet (rootN T) ∪ (CassonDesignRealization.ArbitraryTree.actualRegions T).limitSet)ᶜ

/-- The quotient open piece `Y = S.Space \ QB`. -/
def quotientOpenPiece : Set (CassonDesignRealization.ArbitraryTree.actualRegions T).Space :=
  ((CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T))ᶜ

theorem mem_quotientOpenPiece_iff (x : RootHandle T) :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x ∈ quotientOpenPiece T ↔ x ∈ openPiece T := by
  change _ ∉ _ ↔ x ∉ _
  rw [← preimage_boundaryImage T]
  rfl

/-- **`q` sends the actual open piece EXACTLY onto the quotient open piece.** -/
theorem image_openPiece :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' openPiece T = quotientOpenPiece T := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_quotientOpenPiece_iff T x).2 hx
  · intro hz
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact ⟨x, (mem_quotientOpenPiece_iff T x).1 hz, rfl⟩

/-- The quotient fibers over the open piece are singletons. -/
theorem openPiece_singleton {x : RootHandle T} (hx : x ∈ openPiece T) (y : RootHandle T) :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap y =
        (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x ↔ y = x :=
  (CassonDesignRealization.ArbitraryTree.actualRegions T).singleton_off_limit (fun h => hx (Or.inr h)) y

/-! ## CP2: the actual open-piece homeomorphism -/

theorem openPiece_subset_exterior :
    openPiece T ⊆ NestedQuotientExterior.exterior (CassonDesignRealization.ArbitraryTree.actualRegions T) :=
  fun _ hx hL => hx (Or.inr hL)

theorem quotientOpenPiece_subset_exterior :
    quotientOpenPiece T ⊆
      NestedQuotientExterior.quotientExterior (CassonDesignRealization.ArbitraryTree.actualRegions T) :=
  fun _ hy hE => hy (image_limitSet_subset T hE)

/-- **The actual open-piece homeomorphism** `V ≃ₜ Y`. Its forward map is EXACTLY the original quotient map, and its
inverse is the restriction of DS167's `exteriorHomeomorph`. -/
def openPieceHomeomorph : openPiece T ≃ₜ quotientOpenPiece T where
  toFun x := ⟨(CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x.val,
    (mem_quotientOpenPiece_iff T x.val).2 x.2⟩
  invFun y := ⟨((NestedQuotientExterior.exteriorHomeomorph (CassonDesignRealization.ArbitraryTree.actualRegions T)).symm
      ⟨y.val, quotientOpenPiece_subset_exterior T y.2⟩).val, by
    rw [← mem_quotientOpenPiece_iff, ← NestedQuotientExterior.exteriorHomeomorph_apply, Homeomorph.apply_symm_apply]
    exact y.2⟩
  left_inv x := by
    apply Subtype.ext
    have he : (⟨(CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x.val,
        quotientOpenPiece_subset_exterior T ((mem_quotientOpenPiece_iff T x.val).2 x.2)⟩ :
          NestedQuotientExterior.quotientExterior (CassonDesignRealization.ArbitraryTree.actualRegions T)) =
        NestedQuotientExterior.exteriorHomeomorph (CassonDesignRealization.ArbitraryTree.actualRegions T)
          ⟨x.val, openPiece_subset_exterior T x.2⟩ :=
      Subtype.ext rfl
    change ((NestedQuotientExterior.exteriorHomeomorph (CassonDesignRealization.ArbitraryTree.actualRegions T)).symm
      ⟨(CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x.val, _⟩).val = x.val
    rw [he, Homeomorph.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    change (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap
      ((NestedQuotientExterior.exteriorHomeomorph (CassonDesignRealization.ArbitraryTree.actualRegions T)).symm
        ⟨y.val, quotientOpenPiece_subset_exterior T y.2⟩).val = y.val
    rw [← NestedQuotientExterior.exteriorHomeomorph_apply, Homeomorph.apply_symm_apply]
  continuous_toFun :=
    ((CassonDesignRealization.ArbitraryTree.actualRegions T).continuous_quotientMap.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous (fun y : quotientOpenPiece T =>
        (⟨y.val, quotientOpenPiece_subset_exterior T y.2⟩ :
          NestedQuotientExterior.quotientExterior (CassonDesignRealization.ArbitraryTree.actualRegions T))) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp
      ((NestedQuotientExterior.exteriorHomeomorph (CassonDesignRealization.ArbitraryTree.actualRegions T)).symm.continuous.comp
        h1)).subtype_mk _

/-- **Representative formula**: the forward map is EXACTLY the original quotient map. -/
theorem openPieceHomeomorph_apply (x : openPiece T) :
    (openPieceHomeomorph T x).val = (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x.val := rfl

/-- **Inverse formula on the image**: the inverse of the class of `x` is `x`. -/
theorem openPieceHomeomorph_symm_mk (x : RootHandle T) (hx : x ∈ openPiece T) :
    ((openPieceHomeomorph T).symm
      ⟨(CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x, (mem_quotientOpenPiece_iff T x).2 hx⟩).val =
        x := by
  have h := (openPieceHomeomorph T).symm_apply_apply ⟨x, hx⟩
  exact congrArg Subtype.val h

/-- The inverse value is a representative of the class. -/
theorem quotientMap_openPieceHomeomorph_symm (y : quotientOpenPiece T) :
    (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ((openPieceHomeomorph T).symm y).val = y.val :=
  congrArg Subtype.val ((openPieceHomeomorph T).apply_symm_apply y)

theorem isOpen_openPiece : IsOpen (openPiece T) :=
  ((isClosed_boundarySet (rootN T)).union
    (CassonDesignRealization.ArbitraryTree.actualRegions T).isClosed_limitSet).isOpen_compl

theorem isOpen_quotientOpenPiece : IsOpen (quotientOpenPiece T) :=
  (((isClosed_boundarySet (rootN T)).isCompact.image
    (CassonDesignRealization.ArbitraryTree.actualRegions T).continuous_quotientMap).isClosed).isOpen_compl

end Poincare4D.ActualFiberCompactification
