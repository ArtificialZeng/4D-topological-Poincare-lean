# SUPERSEDED_BEFORE_DISPATCH — old DS044 fibre task

Reason: Claude already implemented these consumers in active DesignSecondQuotient.lean. It was NEVER dispatched. Preserved for provenance only; DO NOT IMPLEMENT.

# DS-044 — CONDITIONAL CONSUMER: null-decomposition fibre consequences

Status CANDIDATE_NOT_DISPATCHED; root registers owner/lock before start.
Owner DeepSeek Desktop, agent/deepseek, /Users/zeng/Lean4D-worktrees/deepseek.

## Division of work and status boundary

Claude has now proved the generic actual compact Hausdorff/second-countable/metrizable quotient of `nullSetoid`, including `exists_nullQuotient` and its exact fibre-equivalence law, at commit e887b7fad3dbd23cce1ae0bf4fed1666fc7f852f. Claude exclusively owns the remaining actual design specialization (DesignSecondQuotient). DS044 consumes that law as an EXPLICIT parameter. Do not create a new quotient, metric, setoid, or duplicate its topological construction. Completion is CONDITIONAL_CONSUMER_PROVED, never ACTUAL_QUOTIENT_PROVED or THEOREM81_PROVED.

The law `∀ x y, q x = q y ↔ nullRel E x y` specifies the intended fibre relation of q, not a Freedman conclusion. It remains an explicit parameter of DS044. Claude's new generic producer can now supply it when its compact/closed/disjoint/null hypotheses are met; the actual design specialization is separately owned and recorded. Every source declaration and handoff must retain this distinction.

## Owned files

Only research/git_deepseek/DS-044-null-quotient-fibers/{NullQuotientFibers.lean,environment.json,compile.py,build/**,objects/**}, plus DS044 ACK/handoff. Do not modify Claude's NullDecomposition/Theorem81Assembly. Do not reprove closedness, null-family transport, quotient separation, or metrization. No extra agents needed.

## Exact contracts (no proof bodies supplied)

```lean
import NullDecomposition
import Theorem81Assembly
noncomputable section
set_option autoImplicit false
open Set Poincare4D Poincare4D.BingShrinking
namespace DS044NullQuotientFibers
variable {X Q ι : Type*} [MetricSpace X]
variable (E : ι → Set X) (q : X → Q)
variable (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
variable (hq : ∀ x y, q x = q y ↔ nullRel E x y)

theorem fiber_eq_of_mem (i : ι) {x : X} (hx : x ∈ E i) :
    q ⁻¹' {q x} = E i

theorem member_is_fiber (hne : ∀ i, (E i).Nonempty) (i : ι) :
    ∃ y : Q, q ⁻¹' {y} = E i

theorem nontrivial_fiber_eq_member (y : Q)
    (hy : (q ⁻¹' {y}).Nontrivial) :
    ∃ i : ι, q ⁻¹' {y} = E i

theorem largeFiberValues_finite
    (hne : ∀ i, (E i).Nonempty) (hn : NullFamily E)
    {δ : ℝ} (hδ : 0 < δ) :
    (Poincare4D.LargeFiberValues q δ).Finite

theorem nontrivial_fiber_flat
    (hflat : ∀ i, IsFlatTwoCell (E i)) (y : Q)
    (hy : (q ⁻¹' {y}).Nontrivial) :
    IsFlatTwoCell (q ⁻¹' {y})

theorem nontrivial_fiber_disjoint {B : Set X}
    (hB : ∀ i, Disjoint (E i) B) (y : Q)
    (hy : (q ⁻¹' {y}).Nontrivial) :
    Disjoint (q ⁻¹' {y}) B

end DS044NullQuotientFibers
```

Ensure the common hd/hq arguments actually appear in every declaration that uses them: Lean's section variable auto-inclusion does NOT retain arbitrary proof variables absent from a statement. Write explicit `(hd : ...) (hq : ...)` in each theorem, or use an `include hd hq` block. Do not accidentally prove a statement lacking required hypotheses. No topology or metric is needed on Q, and surjectivity is unnecessary: a point outside range has an empty fibre.

Also provide the small source producer in the same namespace:

```lean
theorem flatTwoCell_nonempty {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsFlatTwoCell A) : A.Nonempty
```

This uses the existing full open chart and zero in `plane ∩ closedBall 0 1`; no new geometric input. Place it outside the preceding metric variables if needed. It removes hne in the later flat-cell application. Existing nonempty_starLikeChart is different: it gives chart data, not this set-membership conclusion.

## Actual consumers and proof guidance

The existing `largeFiberValues_finite_of_nullFamily` needs each family member to be a complete fibre and every nontrivial fibre to be a member. Supply those two directions above and use `f := id`, `uniformContinuous_id`, existing NullFamily E. Do not reproduce a nullity proof or assume desired finiteness.

Theorem81Assembly.lean hflat₂ is exactly `∀ y, (q ⁻¹' {y}).Nontrivial → IsFlatTwoCell (q ⁻¹' {y})`; hdisj₂ is the same fibre disjoint from the protected image. The generic B in this packet is to be instantiated by α₁ '' A. Thus last two statements have actual named consumers, with no compactness or quotient-topology work in this task.

Do not add `E i` nontrivial: singleton members are allowed. For `member_is_fiber` nonempty is necessary; the generic original relation can include empty members. The separate nontrivial-fibre direction does not require all members nonempty. Do not weaken whole-set fibre equality to inclusion.

## Sources

Claude NullDecomposition current producer commit e887b7fad3dbd23cce1ae0bf4fed1666fc7f852f (extends 37c5fc6a without changing nullRel/nullSetoid); exact current source SHA and original Theorem81Assembly commit are in dependencies.json. `nullRel E x y := x = y ∨ ∃ i, x ∈ E i ∧ y ∈ E i` (NullDecomposition.lean:32). Source consumer Theorem81Assembly.lean:53–80, 102–112. Flat-cell definition FlatCellStar.lean:30,117. Mathematical correspondence Freedman 1982 printed p.427, §8 Step 2: collapse the pairwise-disjoint null flat disk images. This task is generic fibre bookkeeping and does not prove identification with Freedman's α₂.

## Tested build

Copy this packet environment.json and compile.py to the new DS044 scope. Existing dependency banks are read only; own DS044/objects is the sole output bank. Do not rebuild dependencies or modify Claude's .lake/dev-objects. Both imports, actual hflat₂/hdisj₂ and APIs were checked with official Lean 4.35.0 against the earlier 37c5fc6a snapshot, exit 0, import-check.json/log. The current e887b7fa source adds the actual generic quotient without changing these interfaces, uses the same object bank, and its new Urysohn import is present (dependencies.json). The original import receipt is historical, not a fresh e887b7fa rebuild. Claude's new author receipt separately reports exit 0/standard-three axioms.

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-044-null-quotient-fibers/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-044-null-quotient-fibers/NullQuotientFibers.lean NullQuotientFibers
```

Print axioms for all seven terminals. No sorry/admit/sorryAx/custom unproved axioms. Source and proofs may depend only on their explicit data and proved imports.

## Execution/handoff

ACK and implement immediately after root dispatch. First source/compile within ten minutes; at most twelve targeted compiles before a concrete blocked handoff. Do not churn status files or read the whole project. Commit only scoped source and receipts; handoff full SHA, all terminals, exact compiler/axiom results, and status CONDITIONAL_CONSUMER_PROVED with actual quotient/map law still owned by Claude. No public push or account changes.
