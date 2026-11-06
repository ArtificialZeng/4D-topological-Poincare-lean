import TypeIIFirstHeightTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-TRACE: frozen raw target (one descendant-trace theorem at every finite depth)

Codex root dispatched this successor (`integration 28088cb39`, `CL-ACTUAL-TYPE-II-DESCENDANT-TRACE/TASK.md`) for the
SAME existing author. It extends the exact first-height trace (`CL-ACTUAL-TYPE-II-FIRST-HEIGHT`) from the immediate
successors to EVERY finite depth.

**Setting.** These are the ORIGINAL objects.
- `T : LevelTree`, `D : ℕ`, `w : Vertex T (D + 1)`, and a level `L : ℝ`. Put `d = D + 1`.
- `Desc T D w j = {v : Vertex T (d + (j + 1)) // ancestor T d (j + 1) v = w}` is the depth-`(j + 1)` descendants of
  `w`, via the original `ActualDepthDesign.ancestor`.
- `par j : Desc (j + 1) → Desc j` is the literal original `T.children` projection. Its ancestor proof is the
  ancestor recursion itself.
- `descPiece T D w L j (h, v) = hatch h ∩ sourceRead T D w L ⁻¹' tubeOf T (d + (j + 1)) v.val`. This uses the SAME
  original hatches and the SAME `sourceRead` as the first height.

**`descendantTraceTarget`.** For every `j`:
1. every piece is compact and lies in `interior (hatch h)` of the SAME original hatch;
2. pieces of unequal indices `Bool × Desc j` are disjoint;
3. for every `p ∈ truncDisk 2`, `sourceRead p ∈ tubeOf … v` iff `p ∈ descPiece j (h, v)` for some `h`;
4. **nesting**: `descPiece (j + 1) (h, v) ⊆ interior (descPiece j (h, par j v))` in `ℝ × ℝ`.

At depth `0` there is a canonical `Desc T D w 0 ≃ Succ T D w` that keeps the vertex, and it identifies the pieces
with the first-height `successorPiece`. Empty pieces are allowed. No containment, diameter, limit or fiber
hypothesis is assumed.

Not claimed:
- the summable-error all-depth height limit, and diameter decay;
- the shared-prefix spatial Cantor coding;
- the hairs, relative Lemma 8.1 and Step 3;
- Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDescendantTrace

open Set
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)

/-- The depth-`(j + 1)` descendants of the selected child `w`, through the ORIGINAL `ancestor`. -/
def Desc (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (j : ℕ) : Type :=
  {v : Vertex T (D + 1 + (j + 1)) // Poincare4D.ActualDepthDesign.ancestor T (D + 1) (j + 1) v = w}

/-- The literal original parent projection `T.children`, with the ancestor recursion as its proof. -/
def par (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (j : ℕ) (v : Desc T D w (j + 1)) : Desc T D w j :=
  ⟨(T.children (D + 1 + (j + 1)) v.val).1, v.property⟩

/-- The source piece of a depth-`(j + 1)` descendant tube in an ORIGINAL hatch. -/
def descPiece (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ) (i : Bool × Desc T D w j) :
    Set (ℝ × ℝ) :=
  hatch i.1 ∩ sourceRead T D w L ⁻¹' tubeOf T (D + 1 + (j + 1)) i.2.val

/-- **The exact original descendant trace at every finite depth.** -/
def descendantTraceTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ),
    (∀ (j : ℕ) (i : Bool × Desc T D w j),
      IsCompact (descPiece T D w L j i) ∧ descPiece T D w L j i ⊆ interior (hatch i.1)) ∧
    (∀ (j : ℕ) (i i' : Bool × Desc T D w j), i ≠ i' →
      Disjoint (descPiece T D w L j i) (descPiece T D w L j i')) ∧
    (∀ (j : ℕ) (v : Desc T D w j) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      (sourceRead T D w L p ∈ tubeOf T (D + 1 + (j + 1)) v.val ↔ ∃ h : Bool, p ∈ descPiece T D w L j (h, v))) ∧
    (∀ (j : ℕ) (h : Bool) (v : Desc T D w (j + 1)),
      descPiece T D w L (j + 1) (h, v) ⊆ interior (descPiece T D w L j (h, par T D w j v))) ∧
    ∃ eq0 : Desc T D w 0 ≃ Succ T D w,
      (∀ v : Desc T D w 0, ((eq0 v).val : Vertex T (D + 1 + 1)) = v.val) ∧
      ∀ (h : Bool) (v : Desc T D w 0), descPiece T D w L 0 (h, v) = successorPiece T D w L (h, eq0 v)

end Poincare4D.ActualTypeIIDescendantTrace
