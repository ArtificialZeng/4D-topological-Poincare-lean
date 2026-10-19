# DS-044 — CONDITIONAL PROTECTED CONSUMER ONLY

Status READY; registered sole Desktop reservation DS-044-DESKTOP. Delivery/ACK are recorded separately.
Owner DeepSeek Desktop, agent/deepseek, /Users/zeng/Lean4D-worktrees/deepseek.

IMPORTANT: prior general fibre consumer packet is SUPERSEDED_BEFORE_DISPATCH and preserved in SUPERSEDED-FIBER-BRIEF.md. Claude has already implemented the member/fibre, nontrivial fibre, finite large fibre and flatness consumers in active DesignSecondQuotient.lean. DO NOT implement them again.

Claude owns actual quotient construction and design specialization. It has proved generic `exists_nullQuotient` at e887b7fad3dbd23cce1ae0bf4fed1666fc7f852f. This new DS044 scope handles ONLY a specified protected set B under the original q; hq is explicit and supplied later by the actual quotient. It does not choose B or prove the actual attaching region meets this contract.

## Exclusive files

research/git_deepseek/DS-044-protected-null-quotient/{ProtectedNullQuotient.lean,environment.json,compile.py,build/**,objects/**}, DS044 ACK/handoff. No edits to Claude files. No new quotient, metric, setoid, large-fibre or flatness proof. Do not use the old file/scope in the superseded brief.

## Exact Lean targets

```lean
import NullDecomposition
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D Poincare4D.BingShrinking
namespace DS044ProtectedNullQuotient
variable {X Q ι : Type*} [MetricSpace X]
variable (E : ι → Set X) (q : X → Q) (B : Set X)
variable (hq : ∀ x y, q x = q y ↔ nullRel E x y)
variable (hB : ∀ i, Disjoint (E i) B)
include hq hB

theorem fiber_singleton_of_mem_protected {x : X} (hx : x ∈ B) :
    q ⁻¹' {q x} = {x}

theorem preimage_image_protected : q ⁻¹' (q '' B) = B

theorem injOn_protected : Set.InjOn q B

theorem nontrivial_fiber_disjoint_protected (y : Q)
    (hy : (q ⁻¹' {y}).Nontrivial) :
    Disjoint (q ⁻¹' {y}) B

theorem exists_protected_homeomorph [TopologicalSpace Q] [T2Space Q]
    (hqc : Continuous q) (hBc : IsCompact B) :
    ∃ h : B ≃ₜ (q '' B), ∀ b : B, (h b).val = q b.val

end DS044ProtectedNullQuotient
```

Required hq/hB must be explicit in the final theorem types, using `include` or individual binders. Do not accidentally omit them. No pairwise-disjoint E premise is needed here: every member misses B, and the exact relation law forces classes meeting B to be singletons. No nonemptiness of B is assumed; handle empty B honestly but do NOT specialize the task to B=∅. No global surjectivity or metric on Q is needed.

The homeomorphism must be the ORIGINAL q restricted to B, with the displayed pointwise equality. An arbitrary homeomorphism/nonempty statement is insufficient. Prefer existing compact-to-Hausdorff APIs (`Continuous.homeoOfEquivCompactToT2`, `Continuous.isClosedEmbedding`) to constructing inverse continuity from scratch.

## Actual downstream requirement

Theorem81Assembly.lean:102–112 has hdisj₂ exactly `∀ y, (α₂ ⁻¹' {y}).Nontrivial → Disjoint (α₂ ⁻¹' {y}) (α₁ '' A)`. Here instantiate B=α₁ '' A after the author proves the actual protected-boundary disjointness. `preimage_image_protected` and the literal q restriction homeomorphism are the pair-preservation interface. This task supplies conditional preservation, NOT the actual choice of A, its geometric disjointness, or final relative Theorem8.1.

Source correspondence: these are elementary consequences of the exact equivalence-relation quotient law, consumed by project Theorem81Assembly explicit relative hypotheses. Freedman 1982 pp.427–429 motivate relative disk neighborhoods; this generic lemma does not prove their geometric construction. Existing nullRel is `x=y ∨ ∃i,x∈E i∧y∈E i` from Claude NullDecomposition. Source/provenance in dependencies.json; no duplicate definitions.

## Ready environment

Copy THIS environment.json and compile.py to the NEW DS044-protected-null-quotient scope. All inherited object banks are READ ONLY; own outputs only in DS044 objects/build. Official Lean4.35.0; no dependency rebuild. Existing import smoke is retained with its snapshot provenance; protected-api-check receipts test the new import/API names without implementing any target proof.

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-044-protected-null-quotient/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-044-protected-null-quotient/ProtectedNullQuotient.lean ProtectedNullQuotient
```

Print axioms for all five terminals; only standard propext/Classical.choice/Quot.sound. No sorry/admit/sorryAx/custom unproved axioms.

## Run and handoff

ACK immediately, implement actual Lean, first source/compile within ten minutes. Up to twelve targeted compile repairs before precise blocked report. No status-only rounds, unrelated reading or extra workers. Commit only owned source/environment/receipts; handoff full SHA, exact terminals, compiler/axiom results, status CONDITIONAL_PROTECTED_CONSUMER_PROVED. Actual quotient and design specialization remain Claude's work; actual relative attaching-set geometry remains an explicit separate obligation. No public push/account changes.
