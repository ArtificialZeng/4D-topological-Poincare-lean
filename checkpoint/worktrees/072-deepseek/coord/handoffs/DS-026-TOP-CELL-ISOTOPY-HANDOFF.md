# DS-026 handoff — same original shell ambient isotopy

**Deliverable**: `research/git_deepseek/DS-026-top-cell-isotopy/`
**Theorem**: `topCellShellIsotopy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
[FiniteDimensional ℝ E] : LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E`
**Receipts**: `DS-026-CONTRACT` (1 declaration), `DS-026-PROOF` (11), `DS-026-MODEL` (2) — all
`AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three axioms, no sorry.
**Environment**: `coord/handoffs/DS-026-environment.json` (the DS-025 development environment; the
packet's `Spec.lean` recompiled against the frozen `TopCellShell`, kept verbatim as
`TopCellShellIsotopySpec.lean` and imported, so the official contract type is the one proved).

## What is proved

For every admissible input (the DS-025 inputs, unchanged), there are the chart `c` and an actual
ambient isotopy `Ht : unitInterval → E ≃ₜ E` with

* joint continuity of `Ht` and of `t ↦ (Ht t).symm` (`Continuous fun z => Ht z.1 z.2` and the
  inverse);
* `Ht 0 = Homeomorph.refl E`;
* `∀ t, Ht t '' cell = cell` (same-cell preservation at every time);
* the endpoint shell inclusion `Ht 1 '' (cell \ c '' closedBall 0 ρ) ⊆ V`;
* **one common compact support** `K = c '' closedBall 0 b` with `K ⊆ interior cell` and
  `∀ t x, x ∉ K → Ht t x = x`;
* **one common open trace neighbourhood** `O = c '' {y | b < ‖y‖}` with `lowerTrace ⊆ O` and
  `∀ t x, x ∈ O → Ht t x = x`.

## Construction

1. the DS-025 chart `c` and the explicit three-stretch compression `e` (no radial re-derivation);
2. `Homeomorph.alexander_trick` applied to `e.symm` — which fixes the exterior of the `b`-ball —
   gives the model isotopy `Hm : ℝ → E4 ≃ₜ E4` with joint continuity, `Hm 0 = refl`, `Hm 1 = e.symm`
   and both `Hm t` and its inverse fixing the exterior;
3. restricted to `unitInterval` and extended through the global-source chart by
   `exists_homeomorph_extension_family_of_isOpenEmbedding` (with `j := ↑c`, the common compact `K`)
   to the ambient family `Ht`;
4. the model ball `closedBall 0 1` is preserved at every time (both directions use the injectivity
   of `Hm t` and the exterior fixing), giving `Ht t '' cell = cell` through `c`;
5. the endpoint uses `Hm 1 = e.symm` and the DS-025 compression properties
   (`compression_symm_norm_gt`, `symm_preserves_ball`, the compactness radius `a`), exactly as in
   the DS-025 shell proof.

## Correction incorporated

`CONSUMER-CORRECTION.md`: the DS-025 `ShellConsumer` handoff wrongly described `IsLocalHomeomorph f`
(the evaluation map) as the project's regular-family hypothesis; `LashofHandleContract.lean:24–27`
requires `IsLocalHomeomorph (fun z => (z.1, f z))` (the parameter-preserving total map).  The
theorem file is unchanged; the description is withdrawn.

## Limits

Not the S2 step, not the formal germ/differential work (Codex owns those), not the Poincaré
conclusion.  No acceptance is claimed; independent semantic review at the resulting milestone.

## Reproducibility note (round 182)

`coord/handoffs/DS-026-environment.json` now puts `/tmp/ds26v` first: that directory is a **fresh
rebuild of the five committed DS-026 modules from the committed sources alone** (`TopCellShell`,
`ModelIsotopy`, `TopCellIsotopy`, `TopCellShellIsotopySpec`, `Contract`), with zero errors.  The audit
of `Contract.lean` against that environment reports one owned declaration and the standard three
axioms, so the committed deliverable is self-contained: no scratch module name is required.

## Integration reception (round 184)

Integration `155b733d` ("coord: integrate actual formal differential milestone and receive DS026")
records **`External reservation DS-026-DESKTOP: HANDED_OFF`** — the completed ambient-isotopy
deliverable has been received.  Both of my current obligations (DS-025 and DS-026) are therefore in
the HANDED_OFF state.  No acceptance beyond the handoff is claimed; independent semantic review
remains at the resulting milestone per the task text.

## Fidelity check (round 195)

* `diff` between the packet's `coord/dispatch/deepseek-top-cell-isotopy/Spec.lean` (integration
  `616467f4`) and the committed `TopCellShellIsotopySpec.lean` reports **no differences** — the
  contract definition is byte-identical to the packet's, not a copy that could drift.
* `Contract.lean` imports that exact `Spec` module and states
  `topCellShellIsotopy E : LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E`, so the
  proof is **literally** at the official contract type (no restatement, no weakening).
* Same pattern as DS-025: `topCellShell : LashofTopCellShellContract.TopCellShellContract E` at the
  official type, with the contract body verified byte-identical to Codex's `Contract.lean`.
