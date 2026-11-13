# REPORT — LEAD-CL-H3-DESIGN, revision 2 (answer to review R1–R8)

The original theorem is INCOMPLETE. Design package: statements, elementary reductions, rejected variants. No geometric producer.
Revision 1 report: `REPORT_R1.md`. Details per item: `SPEC_R2.md`.

## 1. Status per review item

| Item | Status | Where | Limit |
|---|---|---|---|
| R2 signs oriented | DONE with limits | `OrientedSheets` (no sign field), `AugmentedOrientation.Agrees`, `G0pass`; `resign_rejected` | Orientation data are certificate data, not derived from `W`. Agreement with `honest_block` is reduced (`honest_block_iff_entry`), not proved. |
| R3 disjointness | DONE | `towers_off_sheets`, `CleanAttachment`, `copies_disjoint`, `X_off_*`, `Xshadow_*`, `*shadows_disjoint` | Bridge `PostPassTowers` not revised; conditions sit beside it. |
| R1 frozen provenance | DONE with limits | `G0middle`, `G0pass`, `PackageR2.prov`, `H3TargetR2` | `KIsSurgery` is necessary-only (tubes and spines not described). |
| R4 `K⁻` copies | DONE on the H3 side | `MinusThreads`, `XFlow.threadMinus`, `minusRequest`, `minus_attachment`, `minus_pushed`, `BsupportR2`, `bsupportR2_of_port` | `RawMiddle`, `RequestFamily`, `H4TargetR3`, `WhitneyActionR3` are not mine and are unchanged. |
| R5 even `i` | DONE as a hypothesis | `dir`, `EvenConvention` (inside `G0middle`) | Not proved for the H2 export; belongs in H2. |
| R6 | DONE | `casson_support`, `slab_injective`, `m8_subset_m2`, `SlabLevelsR2.M8_in` | `1/7` fraction not expressible; level disjointness not stated. |
| R7 | PARTIAL | `ExchangedChain`, `Identified`, `Excision`, `exchangedChainTarget`, `h3b_of_exchangedChain` | Q3(1), Q3(3) are enforced. Q3(2) is frozen only as its conclusion, NOT as a derivation from `(W,V)` data. |
| R8 citations | DONE | `SPEC.md`, `PROOF_DAG.md` corrected in place; `SPEC_R2.md` §0 | Docstrings of the frozen `H3Target.lean` keep the old numbers. |
| Assembly, consumers | DONE | `h3_assemblyR2`, `h3TargetR2_of_subtargets`, `PackageR2.*` | — |
| Sanity | DONE | `H3SanityR2`: empty oriented instance; sign flip, tower on sheet, shadow on sheet rejected | No blueprint-dependent instance (no `BlueprintR21` instance exists). |
| Audit | DONE | `H3AuditR2`: 895 owned declarations, closure 65692 constants, three standard axioms | — |

## 2. Official builds

| Module | Receipts | Exit |
|---|---|---|
| `H3TargetR2` | `-001` (superseded), `-002` | 0, 0 |
| `H3AssemblyR2` | `-001` (superseded), `-002` | 0, 0 |
| `H3SanityR2` | `-001` (superseded), `-002` | 0, 0 |
| `H3AuditR2` | `-001` (superseded), `-002` | 0, 0 |

The `-001` receipts belong to a first freeze of `H3TargetR2`; I then added `Xshadows_disjoint`, `minus_shadows_disjoint`, `B_flow`,
`X_flow`, `minus_flow` and rebuilt all four. Current `H3TargetR2.lean` sha256 `00bddfb059d4…`. No failed official build in revision 2.
Revision 1 files and receipts are untouched (`H3Target.lean` sha256 `93c7e29798b2…`).

## 3. What the lead should check

1. **R7 is not finished.** `Excision` is a conclusion, not a derivation. Nothing in the environment is a cellular complex of `(W,V)`.
   `SPEC_R2.md` §7 has a question: under the parity convention the `K⁻` columns may be ordinary cellular incidences (F:3889–3890, 3898),
   which would contradict review Q3 item 3 and make B1 much smaller. I did not act on it.
2. **Orientation data are free data.** The sign-flip rejection is for fixed orientation data. That other data flip only whole sheets
   is ARGUED. That a convention satisfying `honest_block` exists needs oriented signs in H2 (`MiddleLevelRegular.sign` is a free label).
3. **Tower images are assumed disjoint from the sheets** (joined to the Whitney loop by the shadow). This follows the bridge's
   `WhitneyAttachment`; if the supplier's towers contain their Whitney circle, `towers_off_sheets` and `X_off_*` are false.
4. **`EvenConvention` reading:** odd `i` upright, own lower→upper direction against the flow for even `i`.
5. **Owner edits still needed:** bridge (`K⁻` slot in `RawMiddle`/`RequestFamily`), H4 (return `MinusReturned`), H5 (adopt `BsupportR2`,
   cover the `K⁻` charts in `Bcoordinate_action`), H2 (`EvenConvention`, oriented signs).
6. **`eSlab = eSlab'`** is now committed by the injective `slab : Fin 5 → …`.

## 4. Not done

- No instance of `PackageR2` or of any blueprint-dependent certificate.
- Still not stated: Lemma 10.2, group-ring pairings, the tubes and spines of `K`, the `1/7` mini-slabs, Whitney framings, that `a.flow`
  is the flow of the chunk Morse functions.
- `PROOF_DAG.md` is the revision-1 DAG with corrected citations; the changed leaves are in `SPEC_R2.md` §9.
- Revision 2 has not been reviewed.

## 5. Attempts

Official: 8 builds, all exit 0. Probes 015–022: failed 017 (`H3AssemblyR2`, an unbound variable) and 019 (`H3SanityR2`, missing
instance); the audit probe 021 passed on the first run, so its throw paths were exercised only in revision 1 (probe 013).
