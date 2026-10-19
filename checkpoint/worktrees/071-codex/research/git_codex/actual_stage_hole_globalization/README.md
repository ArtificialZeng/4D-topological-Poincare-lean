# Actual original-puncture smoothing assembly

Task: `CX-ACTUAL-STAGE-HOLE-GLOBALIZATION`. Author-verified candidate; independent substantive semantic review is separate.

`ActualPunctureSmoothing.lean` proves `LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing` from precisely the original `M : Type`, its topology, Hausdorffness, original Euclidean-four charted-space structure, `h : M ≃ₕ Sphere4`, and `p : M`. The output is a compatible smooth atlas on the **same original subtype topology** of `({p}ᶜ : Set M)`.

There are no additional formal-seed, exhaustion, stage, enumeration, prefix-placement, global-hole-family, local-finiteness, immersion or smoothing inputs in that terminal. Original open-subspace atlas and the derived metrizable instance are used consistently in the assembly. `stateClosed` in the history theorem is definitionally the literal original chart-image union consumed by the smoothing theorem.

## Actual construction and attribution

1. Codex root's `PrefixLedger.lean` computes an exact finite cumulative ledger from its additive recurrence. `ActualHistoryGrouping.lean` extracts the same original per-stage batches from the stored `FiniteRun`, and proves cross-layer placement and the exact closed-hole prefix identity.
2. DeepSeek's original `FiniteRunGrouping` supplies the original definitions and the three single-step ledger equalities; DeepSeek CLI's `EnumerationCompletion.enumeration_checkpoint` proves actual finite-run enumeration. Its successful official-4.35 author source/receipt was preserved and administratively committed by root after the CLI reached its step limit. Source authorship remains DeepSeek (`deepseek-flash/max`), not Codex.
3. Codex's `FiniteRunPrefixCompletion.prefix_placement_checkpoint` proves the three prefix identities and within-layer placement for arbitrary actual `EntryAt` enumerations, without assuming enumeration.
4. The final assembly supplies both proved checkpoints, the actually constructed original-puncture stages and seed, and the original grouped-stage smoothing consumer. It does not select an unrelated hole family or insert a separate geometric assumption.

All dependency commit SHAs and file-level attribution are recorded in `verification.json`. The present scope contains root's two previously compiled sources plus the final assembly and audit; it does not claim their work twice.

## Verification

Pinned official Lean 4.35.0; `python3 compile.py ActualPunctureSmoothing Audit` uses the recorded `environment.json` and existing producer object directories. Original root sources' exact successful receipts are reused. The final combined endpoint was newly compiled, and `Audit.lean` checks all four public declarations in this scope. Every transitive axiom list is exactly the allowed standard three, with zero warnings and exit code 0. No unchanged producer library was rebuilt.

The proof does not establish the actual bare proper product, Euclidean recognition, Casson standardness, disk embedding or the final Poincaré theorem. This is an author-compiled smoothing endpoint, pending independent milestone semantic review. Its current universe scope is `M : Type`.
