# β phase-1 handoff

Status: DONE — phase 1 statements and plan only. STOPPED before geometric proofs.
`poincare_4d_topological` is INCOMPLETE. No genuine design instance, β recognition,
actual Casson standardness or frozen geometric target is proved.

## Deliverables and exact results

- `SPEC.md`: source pages/F lines; the two compactifications; gaps versus gaps⁺;
  existing-object ledger; same-S/theta alpha meeting equation; full-collar consumer.
- Three frozen sources in `TARGET_FREEZE.sha256` (SHA256 below).
- `PROOF_DAG.md`: B0–B11, exact suppliers and missing implications, size classes.
- This handoff and `MANIFEST.sha256`: all files created, including archived attempts,
  receipts, snapshots, logs and objects. The manifest excludes itself to avoid
  recursive self-hashing. It includes the final handoff hash. Prepared environment,
  lead-created Imp probe and its initial run are not authored files.

| Frozen source | SHA256 |
|---|---|
| source/ActualBetaDecomposition.lean | f59052e6459438fc091a7e074aa10bb8df45e92efd1fcfdb6b3e88fd49a6e6b3 |
| source/ActualBetaRecognitionTarget.lean | cb7a2e27b2e60f45f6910dc738070c95b22186f896471f8f45f1852c360d63ce |
| source/ActualBetaCommonQuotientTarget.lean | a0426b68ae91c8d791ca7b2d928c5df43577ff1483319e67fba759315038291b |

**Proved, official:** six elementary lemmas in `BetaPresentation`: `quotient_q`,
`q_eq_iff`, `singleton_off_support`, `q_eq_iff_of_mem_support`,
`compact_frontier_singleton`, `sphere_infty_singleton`. They identify the explicit
component relation and its singleton fibers only. No proof of any frozen target.

**Unproved definitions:** `betaCollarSeparationTarget`, `actualBetaRecognitionTarget`,
`betaSphereControlTarget`, `actualBetaDesignIdentificationTarget`,
`actualBetaToCommonQuotientTarget`. These are output obligations, not assumed
inhabited structures. They apply per presentation, not universally to arbitrary
closed design images or arbitrary collars. `BetaPresentation` itself has no actual
producer; its image must still be certified as the SAME actual Φ(S(T)).

## Official receipts and failures

Command form: `python3 environment/build.py <Module>`, official Lean 4.35.0,
prepared environment unchanged, 240 s / 8 GiB watchdog. All source snapshots
match the frozen sources and before/after hashes; no diagnostic output.

| Receipt | Exit | Failed official builds |
|---|---:|---:|
| build/ActualBetaDecomposition-001.json | 0 | 0 |
| build/ActualBetaRecognitionTarget-001.json | 0 | 0 |
| build/ActualBetaCommonQuotientTarget-001.json | 0 | 0 |

Probe failure counts: BetaAPI 1; ActualBetaDecomposition 3;
ActualBetaRecognitionTarget 1; ActualBetaCommonQuotientTarget 0; BetaChecks 0.
No strike limit reached; no watchdog termination. Failures were identifier/instance
and elementary proof elaboration corrections, preserved in runs 002,003,005,006,007.
Final successful probes: decomposition 008, recognition 009, common target 011.
Run 010 was the preceding weaker common-interface draft; final 011 is the one copied
into the official source. These probes have no official receipts.

`dev/probe/runs/012-BetaChecks/log.txt` reports the three accepted axioms only
(`propext`, `Classical.choice`, `Quot.sound`) for ALL six proved lemmas and prints
the three main target types. This is a probe check, not an independent review.
Comment-stripped frozen sources contain no forbidden proof/axiom tokens.

## Prepared dependency limitation

The environment selects an older `PlacementGeometry` object in the skeleton
object directory. Its SHA256 is
`1c3d3b6975c2a47da8ade7cb7f637e12f4348258e3b8f3057f9fe0e84e5339a2`;
its original snapshot SHA256 is
`0ec8d8127187badc30ba158e5847fbf56ddcc830fa2380a21d35faf39d03ffa4`.
SPEC gives exact paths and the complete field diff. K/q/retained formulas are
unchanged, but this input lacks later spine-edge/full-torus calibration fields.
No claim is made that the beta freeze already uses current R1 or R2 types.
Do not consume it as that stronger contract. Review/refresh the prepared dependency
and rebuild before geometric use; no outside-scope repair or environment edit was
attempted. Frozen beta sources were not edited after the freeze.

## Three points for an independent reviewer

1. Check actual-design provenance and the SAME chosen S/theta: `g` is an OUTPUT of
   the whole-design identification target, and its representative equation holds
   on ALL Phi_S. No arbitrary closed subset or 3D root/end quotient certifies it.
   The concurrent alpha SPEC was read after it appeared, before our freeze; the
   read snapshot SHA is in SPEC. Cross-overlay instantiation remains open.
2. Check topology and strength: the relation is by components of the entire union
   of closed gaps and transported disks; K-frontier singletons are distinct from
   the one-point interior compactification. Properness, Hausdorff metric realization,
   sphere comparison, nowhere density and relative arbitrary-majorant localization
   are NOT inferred from the six sanity lemmas or uniform sphere approximation.
   Exact full-collar matching for P is an output, not arbitrary normalization.
3. Check the selected archived PlacementGeometry dependency against its pinned
   snapshot, not only the current source. Its weaker ancestor calibration must be
   addressed before reuse with the R2 placement or any actual geometric producer.

No network, subagents, installs, Git state changes, configuration/environment edits,
or writes outside the designated beta scope were used. No additional task started.
