# DS-084: TOP ONLY, genuine original U-valued four-dimensional quotient

Writable author scope ONLY `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-084-original-top-quotient/`. Root dispatches/commits. No other author writes, Git index/Engine operations, new model calls, GUI, clone/worktree traversal, broad repository grep or literature/API survey. Desktop stays untouched.

## Correct current state

DS082 proof `05b0fb413585d9102198c10d4ff8f87915770708` proves the bottom quotient only. DS083 actual saved `BottomCompositeValues.lean` proves its bottom composite point formulas only; its source was actually compiled, root is separately recovering its safety audit/administrative commit. Neither proves TOP or the final paired producer. This task **only** builds TOP; do not attempt final both-end producer or redo bottom formulas.

Dependencies to read: DS082 `OriginalBoundaryAdjunction.lean` bottom pattern and DS081 `OriginalAdjunctionEndRestrictions.lean` originalTopEndHomeomorph. Both imports are already provided by inherited environment: `OriginalBoundaryAdjunction`, `OriginalAdjunctionEndRestrictions`. No predecessor rebuild. Original top-cell classification already exists: `A.cut.top_cell_mem_top_iff p (q,0)` and `unionHomeomorph_top_trace`; consume rather than reprove. DS083 need not be imported for this top task.

## Use this known working context immediately

```lean
import OriginalBoundaryAdjunction
import OriginalAdjunctionEndRestrictions
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ProperCobordism Poincare4D.ProperJointHandles
open Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCCommonEndCutContract
variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P]
attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
variable (T : CutFamily F c η)
```

All namespace and inclusion contexts above are copied from successful actual DS081/DS083 sources; do not waste steps searching these names. Close the namespace in each source. Suggested first small module: `TopBoundaryData.lean`.

## First substantive checkpoint: genuine U-map, continuity, injectivity, lower-face iff

Use original objects:

```lean
abbrev TopBoundaryCells :=
  (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) ×
    StandardHandle (F.top.k p.val) (4-F.top.k p.val)
def topBoundaryCellInclusion (q : TopBoundaryCells (F:=F) (c:=c)) : T.cells :=
  ⟨.inr (.inr q.1),(q.2,0)⟩
```

The actual raw W-point is `T.allCellMap (topBoundaryCellInclusion (T:=T) q)`. It lies on the original top by `(T.top_cell_mem_top_iff q.1 (q.2,0)).mpr rfl`. Define the TRUE U-valued map with the ALREADY PROVED endpoint homeomorphism, avoiding all nested P→U projection problems:

```lean
def topBoundaryCellMap (q : TopBoundaryCells (F:=F) (c:=c)) : U :=
  (originalTopEndHomeomorph (U:=U)).symm
    ⟨T.allCellMap (topBoundaryCellInclusion (T:=T) q),
      (T.top_cell_mem_top_iff q.1 (q.2,0)).mpr rfl⟩
```

Adapt only definitional elaboration if needed; keep this genuine original range proof. No arbitrary chosen element of U, Nonempty U, different model, new radius or desired homeomorphism premise. It must work U=∅.

Prove the exact value:

```lean
top (U:Set P) (topBoundaryCellMap (T:=T) q) =
  T.allCellMap (topBoundaryCellInclusion (T:=T) q)
```

Use `originalTopEndHomeomorph_apply` and its genuine `apply_symm_apply` inverse law. Continuous map into the actual top range follows from `continuous_sigma`, original `T.cellMap_embedding (.inr (.inr p))`, `continuous_id.prodMk continuous_const`, and `.subtype_mk`; compose the actual endpoint inverse. Injectivity: apply original top to spatial equality, rewrite that exact value, then original `T.allCellMap_injective`; copy DS082's actual dependent-Sigma index/second-coordinate proof, no new chart separation.

Compactness: `let := F.top.finite.fintype; infer_instance` as successful bottom instance. No `CompactSpaceSigma` name search.

Let `topBoundaryLower := {x : U | f₁ x≤c-T.δ}` and `topBoundaryFace := {q // onFace F c (.inr (.inr q.1)) (q.2,0)}`. With original `htop : ∀x:U, g(top U x)=f₁ x`, use exact value plus `T.cellMap_lower_iff` to prove membership in that lower set iff original onFace. This completes first real U-valued data checkpoint.

**Immediately compile this saved first module, generate Audit with provided make_audit.py, compile Audit, run finalize, and leave a checkpoint before enlarging.**

## Second checkpoint: actual TOP quotient and full point formulas

Define actual attaching map into topBoundaryLower by the proved iff, inclusion=Subtype.val, then `topBoundaryAdjunction := AdjunctionSpace inclusion attaching`. Use existing `adjunctionHomeomorphUnionImage` for quotient→`(topBoundaryLower ∪ range topBoundaryCellMap : Set U)`. Derive continuity f₁ from original htop and hg.continuous composed with actual top. Preserve original T.d (E/R/s/δ), all zero-time cell faces and original onFace.

Identify this actual U-union with the original top part of `(A.cut.lowerSet ∪ range A.cut.allCellMap)` through `originalTopEndHomeomorph.subtype`; use a predicate on ACTUAL W range point:

`g w.val ≤ c-T.δ ∨ w.val ∈ range (fun q => T.allCellMap(topBoundaryCellInclusion (T:=T) q))`.

This is preferable to projections `w.val.val.1 : P` being incorrectly treated as U. The exact original top classification supplies surjectivity: no interior or bottom cell contributes, each top contributing cell has q.2=0. All these classifications and `unionHomeomorph_top_trace` were already proved; do not reimplement them. Restrict the actual original `A.cut.unionHomeomorph hg` and compose to obtain:

```lean
topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
  {z : A.cut.adjunction // originalTopTrace A z}
```

with genuine inverse/continuity. It is NOT enough to define two functions or a desired Prop.

Then prove full COMPOSITE (not just initial union) formulas:

- original top lower-copy x maps to `A.cut.lowerCopy ⟨top U x.val, by rw [htop]; exact x.property⟩`;
- original top cell-copy q maps to `A.cut.cellCopy (topBoundaryCellInclusion (T:=A.cut) q)`.

For full values, apply the injectivity of original `A.cut.unionHomeomorph hg`, then its actual lower/cell formulas and your union-stage values. DS083 `BottomCompositeValues.lean` is the bounded successful mirror if needed, not an invitation to search other worktrees. No final paired producer, no deep-fixing or critical-level recursion in this task.

## Exact bounded tooling: do not search for Audit context

Own compile.py creates objects and writes trackable `.txt` logs. `python3 compile.py TopBoundaryData` compiles saved source. Generate the all-owned gate directly: `python3 make_audit.py TopBoundaryData` (later add each successful own mathematical module argument), then `python3 compile.py Audit`. The helper already supplies Lean environment context, private/generated ownership checks, standard-three-axiom restriction and owned unsafe/partial/implementedBy/axiom rejection; no repository grep is needed. Keep all own .lean, including any Probe, actually compiled or fix them; do not hide a failed source.

After first real checkpoint: `python3 finalize.py --main TopBoundaryData --next-step 'CP1 actually compiled; quotient pending' --inherited 05b0fb413585d9102198c10d4ff8f87915770708`. Finalize only reads actual latest source/receipt/log hashes; it executes no Lean/Git/receipt commands. Use it again after full quotient and point-value success. It is metadata, not an alternative proof audit.

40-step maximum; first saved CP1+Audit+READY by step20 if possible, no later than24. Last8 reserved for saved main + Audit + READY **before REPORT**. Do not spend twenty steps on survey or worktree grep. If a precise local failure repeats three times, checkpoint preceding success and identify exact type/error; do not relabel whole theorem impossible or start unrelated goals. If only CP1 is complete, READY must say CP1, not full top quotient. Root handles commits and successor task selection. No custom axioms/sorry/admit, extra desired-map inputs, unsafe/partial replacements, or Poincare/HC/DET completion claims.
