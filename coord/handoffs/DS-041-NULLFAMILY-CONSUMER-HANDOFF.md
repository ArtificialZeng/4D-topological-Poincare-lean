# DS-041 handoff — compact-carrier null-family consumer (bounded attempt)

**Scope**: `research/git_deepseek/DS-041-nullfamily-consumer/` — the packet's `environment.json`,
`compile.py`, `objects/` copied in; `CompactNullFamilyConsumer.lean` written with all three contract
targets in the correct namespace (`Poincare4D.BingShrinking`, opening `Poincare4D`).
**Compiles**: 3 attempts (07:24:11Z, 07:24:16Z, 07:24:24Z, each 3 s), all exit 1; raw logs
`/tmp/c41.txt`, `/tmp/c41b.txt`, `/tmp/c41c.txt`.

## What is written and what is already right

* The exact three signatures from the packet, in `Poincare4D.BingShrinking`, with `NullFamily` and
  `Poincare4D.LargeFiberValues` referenced, never redefined.
* The first theorem is structurally complete: the `mp` branch uses the ε/2 contrapositive
  (`Metric.diam_le_of_forall_dist_le` plus `linarith`), the `mpr` branch uses
  `hK.isBounded.subset (hdK i)` and `Metric.dist_le_diam_of_mem`; the image theorem consumes
  `FreedmanCompactNullImage.finite_large_diam_image_of_compact` and the equivalence exactly as the
  packet prescribes, with `Set.image_mono` for the carrier inclusion; the LargeFiberValues theorem
  calls the existing `largeFiberValues_finite_of_nullFamily` on the image family with
  `uniformContinuous_id`.

## Exact remaining errors

```
CompactNullFamilyConsumer.lean:27:4  linarith failed to find a contradiction   -- the mp branch
CompactNullFamilyConsumer.lean:60:30 Application type mismatch: hnt has type
  ∀ (y : Z), (π ⁻¹' {y}).Nontrivial → ∃ i, π ⁻¹' {y} = image f (d i)
  but is expected to have type …
```

For the next attempt:
1. the `mp` `linarith` needs the goal inspected (`case mp` context) — likely the hypothesis `hi`
   was rewritten by the preceding `simp only`, so restate it as
   `have hi' : ε ≤ Metric.diam (d i) := by simpa using hi` before `linarith`;
2. the `hnt`/`hfib` mismatch is the **`X₁`/`X₂` instantiation** of `largeFiberValues_finite_of_nullFamily`
   (its `f : X → X₁` and `π : X₁ → X₂`), so pass the identity as `f : X → X` first
   (`largeFiberValues_finite_of_nullFamily hd' uniformContinuous_id hfib hnt hδ` with
   `d' := fun i => f '' d i` typed at `Y`), or instantiate `X₁ := Y` explicitly.

No claim is made; the producer DS-040 at `6fb1aca2` and Claude's `Theorem81Assembly` are used
read-only and unmodified.  This consumer alone does not construct α₂ or prove Freedman Theorem 8.1.
