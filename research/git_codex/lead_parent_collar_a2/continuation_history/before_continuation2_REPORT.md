# LEAD-CX-PCOLL-A2 continuation report — blocked, partial result

Date: 2026-11-13. Claude leads. Original `poincare_4d_topological` is INCOMPLETE.

The lead-accepted four modules (`PCA2Profile`, `PCA2Formula`, `PCA2Width`, `PCA2Junction`, gate commit bbdc1b594b) were not edited or rebuilt. `PCA2Candidate` remains byte-identical to its failed 003 source and was not rebuilt. Previous report/handoff/plan/deliverable manifest are preserved in `continuation_history/initial_*`.

## Per-module status and official exits

| Module | Exact status | Attempt: official exit | Source lines |
| --- | --- | --- | --- |
| `PCA2Coords` | FAILED; three-strike cap exhausted | 001: 1, 002: 1, 003: 1 | 177 |
| `PCA2Transition` | COMPILED PARTIAL; full annulus obligation open | 001: 0 | 86 |
| `PCA2Separation` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2Embedding` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2Smooth` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2Main` | BLOCKED / not started; prerequisites unavailable | not run | — |
| `PCA2TransitionAudit` | PASS for five compiled modules; excludes failed modules | 001: 0 | 72 |

Every official build used `python3 environment/build.py <Module>`. Diagnostic probes used `python3 dev/probe/run.py`. No module exceeded three official attempts. No watchdog kills. No network, agents, Git mutations, installs, dependency rebuilds, environment/toolchain/configuration edits, or writes outside the assigned scope.

## The exact requested theorem

**Not proved; no declaration or successful receipt:**

```lean
Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junction :
  pcollA3JunctionTargetR2 → pcollA2TargetR2
```

No `ParentCollarR2` has been constructed in this scope. No conditional proof is represented as an unconditional theorem.

## PCA2Coords: attempt scope and exact stop

The 177-line source contains a corrected fallback-free attaching-torus constructor, radial cross membership, a negative-sign base bound and local membership from explicit scalar time/depth/transverse bounds, positive-sign local membership on the entire local interval, port-disk membership from explicit polar inequalities, outside membership on the closed outside arc (including endpoints), and typed local/cone point constructors. These are **unaccepted**, because the complete module has no successful build. Local/cone membership assumptions are not claimed discharged globally.

Official 001 failed on port-disk positivity and outside translation elaboration. These were repaired in 002, which added the negative-sign estimate and failed on two radial inequality automation calls. Attempt 003 replaced automation with direct order transitivity but failed at:

- `half_nonneg`: unknown identifier. A proposed correction is `div_nonneg hD (by norm_num)` for the nonnegativity of D/2.
- `add_le_add_left hσ normalRadius`: this environment produces `|σ| + normalRadius ≤ gap + normalRadius`, while the proof needs `normalRadius + |σ| ≤ normalRadius + gap`. Use `add_le_add_right` or an explicitly typed/simplified inequality after checking its actual signature.

The exact source of attempt 003 is frozen; no fourth attempt, no renaming or repackaging to evade the cap. There is no `PCA2Coords.olean`, so no successful throwing axiom audit is possible for that module; its official Lean error/receipt is the failed gate. Other elaborated proof blocks are not counted as independently verified theorems.

## PCA2Transition: exact proved content

Five new theorems compile at attempt 001:

1. `PCA2.isOpen_jBoxR2`: the regularized junction box is open, for arbitrary explicit parameters.
2. `PCA2.shared_half_smooth`: for `P : JunctionPreparation negative δ ρ ε₀`, the actual common-scale cone `jPolarR2 negative j P.lam P.η₀` is `ContDiffOn ℝ ∞` on `jBoxR2 j δ ρ (P.η₀/2)`.
3. `PCA2.shared_half_invertible`: with the same P, j, and q in that half-box, assuming `q.1.im ≤ 0`, the derivative of the common-scale cone at q is invertible.
4. `PCA2.shell_radial_difference`: the exact theorem is:

```lean
(negative : Bool) (lam : ℝ → ℝ) {η : ℝ}
(hη : 0 < η) (q : ℂ × ℂ) (hX : q.1.re = 3 * η / 4)
(hd : 0 < regDepth lam (-q.1.im) q.2)
(hdη : regDepth lam (-q.1.im) q.2 ≤ η) :
  (jPolarR2 negative false lam η q).1.re -
    (jPolarR2 negative false lam (2 * η) q).1.re =
    (regDepth lam (-q.1.im) q.2 + q.1.im) / 2
```

This theorem needs no junction or profile assumption: it is a direct exact formula identity under the displayed numerical conditions.

5. `PCA2.shell_cones_ne`: under the same hypotheses and additionally
`0 < regDepth lam (-q.1.im) q.2 + q.1.im`, the two cone maps at q differ.

These prove common-half regularity and quantify actual scale dependence in the transition shell. They do **not** prove failure of injectivity, disprove A3/A2, or provide a full common-scale annulus certificate.

## Frozen quantifier mismatch in the proposed continuation route

The actual frozen definition at `PCollStatementsR2.lean:142` is:

```lean
∀ negative j ρ, ρ < 1/16 → ∃ η₀ c,
  0 < η₀ ∧ η₀ ≤ 1/32 ∧ 0 < c ∧
  ∀ δ lam L κ, ... → L ≤ c → κ ≤ c * η₀ → ...
```

The universal profile quantifiers come **after an existential η₀**. Reapplying this hypothesis returns another existential pair; it does not let the caller prescribe the already chosen minimum η₀. Universal profile admissibility alone does not alter this quantifier order. The map itself depends on η₀. The proved shell discrepancy shows why equality-based transport beyond the common half-box cannot be assumed.

To complete the allocation, a genuine common-scale transition argument is still needed (for example a new scale-uniform analytic lemma or an upstream certificate at a prescribed scale). No frozen file was changed to strengthen this assumption.

## Audit and provenance

`build/PCA2TransitionAudit-001.json`: official exit 0, source hash matches current source. The cumulative throwing audit imports the four accepted modules and `PCA2Transition`, enumerates all their owned declarations including generated/private declarations, traverses the complete constant closure, rejects disallowed axioms/implementations, and checks `INPUTS.sha256` and `CONTINUATION_INPUTS.sha256`.

```
PCA2_CONTINUATION_PARTIAL_AUDIT_PASS modules=5 owned=64 theorems=45
closure=42763 axioms=[Quot.sound, propext, Classical.choice]
```

It excludes uncompiled `PCA2Coords` and excluded `PCA2Candidate`; it is not an A2 construction audit pass. The audit itself is 72 lines. All successful latest source hashes were compared with their official receipt hashes. `CONTINUATION_DELIVERABLES.sha256` records final artifact bytes.

## Remaining obligations

The coordinate proof file needs a fresh lead-authorized budget before either of the two last elaboration errors can be changed/rebuilt. Even once it compiles, the true parent-side cone polar inequalities, the generic local time/depth bound bridge, and the extended outside-width scalar choices need completion. The full common-scale transition shell is also open. Thus no globally glued fallback-free G with all pinned formulas is available for the separation, embedding, or canonical smooth-compatibility proofs. `PCA2Separation`, `PCA2Embedding`, `PCA2Smooth`, and `PCA2Main` remain unstarted with their budgets unused. They are not empty wrappers or synthetic successes.

The run stops at the prescribed coordinate-module cap, preserving every failed snapshot and receipt. No questions or permission requests are pending.
