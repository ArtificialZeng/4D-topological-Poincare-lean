# LEAD-CX-H2-C2-ALGEBRA (lead: Claude, 2026-11-16): integer column reduction by elementary operations (the algebra half of H2 leaf C2)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_c2_algebra` (prefix `C2A`). Everything else is read-only. No
  Git commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `Mathlib.LinearAlgebra.Matrix.Transvection` etc., run 001 exit 0; `import Mathlib` as a whole may be unavailable: import the files you need).
  Caps 240 s / 8 GiB. PROBE first; strikes = official builds (three per module). HARD OUTPUT CAP 8 KB per tool output.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. An unresolved step is a reason to TRY, split, and try again. Pure Mathlib-level algebra: no project imports.

## Why
Freedman F:3663–3682 ("there is no obstruction to sliding 3-handles over each other to realize generators of the kernel"): the boundary map
`∂ : C₃ → C₂` of a 2-/3-handle body is an integer matrix; a handle slide is the elementary operation "add an integer multiple of one column to
another". The geometric half (a slide realizes that operation) is a separate leaf; this task is the algebra the geometry consumes.

## Target (freeze it FIRST as `C2AStatements.lean`, official compile, `STATEMENT_FREEZE.sha256`; namespace `Poincare4D.H2.C2Algebra`)
```
inductive ColOp (m : ℕ)
  | slide (i j : Fin m) (hij : i ≠ j) (c : ℤ)   -- new column j := column j + c • column i   (a handle slide, c times)
  | negate (i : Fin m)                          -- new column i := − column i                 (reorientation)
  | swap (i j : Fin m)                          -- exchange columns i and j                   (reordering)
def ColOp.toMatrix {m : ℕ} : ColOp m → Matrix (Fin m) (Fin m) ℤ   -- right multiplication performs the operation
def colOpsMatrix {m : ℕ} (L : List (ColOp m)) : Matrix (Fin m) (Fin m) ℤ := (L.map ColOp.toMatrix).prod
def columnReductionTarget : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ), ∃ (L : List (ColOp m)) (r : ℕ), r ≤ m ∧
    (∀ (i : Fin n) (j : Fin m), j.val < r → (A * colOpsMatrix L) i j = 0) ∧
    LinearIndependent ℤ (fun j : {j : Fin m // r ≤ j.val} => fun i : Fin n => (A * colOpsMatrix L) i j.val)
def kernelBasisTarget : Prop :=   -- the consumer's form
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ), ∃ (L : List (ColOp m)) (r : ℕ), r ≤ m ∧
    (∃ V : Matrix (Fin m) (Fin m) ℤ, colOpsMatrix L * V = 1 ∧ V * colOpsMatrix L = 1) ∧
    ∀ v : Fin m → ℤ, A.mulVec v = 0 ↔ ∃ w : Fin m → ℤ, (∀ j : Fin m, r ≤ j.val → w j = 0) ∧ v = (colOpsMatrix L).mulVec w
```
Before freezing, check the statements on a 1×2 and a 2×2 example by `decide`/`norm_num` in a sanity module (e.g. `A = !![2, 3]`: one slide
sequence gives `!![0, 1]` up to order), and that `ColOp.toMatrix (slide i j hij c) = Matrix.transvection i j c` (or its transpose: fix the
convention so that RIGHT multiplication adds `c •` column `i` to column `j`, and prove that as a lemma). If a clause is ill-typed, repair the
typing only and record it; do not weaken the mathematics.

## Route (suggested; record your actual plan in `PLAN.md`)
1. `C2AOps`: each `ColOp` matrix is invertible over ℤ with an explicit `ColOp` inverse; `A * toMatrix op` formulas entrywise.
2. `C2ARow`: one-row Euclidean step: for a row vector `a : Fin m → ℤ` there is `L` with `(a ᵥ* colOpsMatrix L)` having at most one nonzero
   entry, at a prescribed position (induction on the sum of `natAbs` of the entries, using `Int.emod`/`Int.ediv` slides between two columns).
3. `C2AReduce`: induction on the number of columns still to be cleared (column echelon form): at each stage either all remaining columns are
   zero in all rows considered, or pick a row with a nonzero entry among the active columns, concentrate it into one pivot column by step 2,
   and move that pivot column to the end by a swap; the pivot columns are linearly independent by triangularity.
4. `C2AMain`: `columnReductionTarget_holds`, then `kernelBasisTarget_holds` (if `A U` has first `r` columns zero and the others independent,
   `A v = 0` iff `U⁻¹ v` is supported on the first `r` coordinates).
Modules ≤ 300 lines each; throwing audit `C2AAudit`; `REPORT.md`, `HANDOFF.md` after each module. In `REPORT.md` list any self-contained
sub-lemma of 40–70 lines that you left unproved and that a weaker prover could do from a statement plus hints (exact statement, hints).
Final message (≤ 20 lines): status per module, official exit codes, `HANDOFF.md` path.
