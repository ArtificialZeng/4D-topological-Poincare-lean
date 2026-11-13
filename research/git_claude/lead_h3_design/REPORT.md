# REPORT — LEAD-CL-H3-DESIGN, revision 3 (re-review RR1–RR5, decisions D-RR1..D-RR5)

The original theorem is INCOMPLETE. Design package: statements, elementary reductions, compiled checks. No geometric producer.
Earlier reports: `REPORT_R1.md`, `REPORT_R2.md`. Per item: `SPEC_R3.md`. Owner edits: `OWNER_EDITS_R3.md`.

## 1. Deliverables

| # | Deliverable | State | Evidence |
|---|---|---|---|
| 1 | `SPEC_R3.md` | done | §0 decisions (none overridden), §1–5 per RR item with `F:` lines |
| 2 | `source/H3TargetR3.lean` (frozen) | done | `H3TargetR3-002` exit 0; `STATEMENT_FREEZE_R3.sha256` (`66f417801a12…`) |
| 2 | `source/H3AssemblyR3.lean` (138 lines) | done | `H3AssemblyR3-001` exit 0 |
| 2 | `source/H3SanityR3.lean` | done | `H3SanityR3-001` exit 0 |
| 3 | `OWNER_EDITS_R3.md` | done | H2 (5), bridge (5), H4 (2), H5 (6), H6 (none of content) |
| 4 | `PROOF_DAG.md` (revision 3 section appended), `source/H3AuditR3.lean`, this report, `HANDOFF.md` | done | `H3AuditR3-001` exit 0: 1147 owned declarations, closure 65945 constants, three standard axioms |

`H3TargetR3-001` (exit 0) is superseded: I renamed the top statement to `H3StatementR3`, because `H2R5Port.H3TargetR3` is the skeleton's
target and both namespaces are opened together. No failed official build in revision 3. `H3Target.lean` (`93c7e29798b2…`) and
`H3TargetR2.lean` (`00bddfb059d4…`) are unchanged.

## 2. Decisions

None overridden. Applied:

| Decision | Result |
|---|---|
| D-RR1 | `FlowExportR3 B` (flow, heights affine in the chunk heights with sign `dir i`, stationary exactly at chunk critical points, strictly increasing height elsewhere, `EvenConvention` as a field). Every target takes `F`. `H3aCertificateR3` has no flow field. COMPILED `zeroFlow_not_export`, `zeroFlow_no_package`. |
| D-RR2 | Searched: no cellular complex of `(W,V)` exists. `CellularExportR3` defined; exchanged blocks DEFINED from it, transposed for even `i`; `Identified` (flow lemma) and `Excision` are Props, pinned by the audit as non-fields. COMPILED `h3b_of_cellular`, `hB3_succ_not_is3` (the K⁻ columns are two-cells in the direction of chunk `i`). |
| D-RR3 | `XDisjointR3`, `CollarOff`, `plus_collar_off`, `minus_collar_off`. Shadows not put into the K cores. |
| D-RR4a | `OneMoveActionR3`: one formula per tower on the K⁻ returned chart; `plus_transport`. COMPILED `oneMove_trivial`, `two_returns_same_towerR3`. |
| D-RR4b | `half_casson`, `half_whitney`; the coordinate action is on `whitney`. |
| D-RR5 | leaf T-shrink in `PROOF_DAG.md`. |

## 3. What the lead should check

1. **`plus_transport` (D-RR4a) may not be satisfiable for a real Whitney motion.** Freedman says only that the K⁻ columns are moved by
   ℓ (F:3898–3899). After the move the K⁺ column should be the honest push of `a_j`; `Bmove₁` of the old column is `Bmove₁` of a tubed
   complex. I froze the field as decided and did not find a compiled counter-check. `oneMove_trivial` covers the no-tower case only.
2. **Chunk `0`.** There is no `K⁻_0` copy in use, so the towers of `B_0` are moved by the K⁺ handle (`formula0`). The decision did not
   say this. Also the three-handles of `B_0` belong to no exchanged block.
3. **`excisionTargetR3` is not derived, and the frozen hypotheses may be insufficient.** `tail_surj`, `tail_ker` are my chain-level
   rendering of Spec #3 (F:3633–3636). A triangularity field is probably needed. I did not write a paper proof.
4. **`CellularExportR3.inc` is tied to geometry only on the diagonal blocks.** `Identified` is true only for the genuine complex of the
   exported flow. That tie is an H2 obligation that cannot be stated with existing objects (`OWNER_EDITS_R3.md` H2-5).
5. **Transposition for even `i` carries no duality sign.** A0′ must fix it together with the orientation convention.
6. **`FlowExportR3` is topological**: no derivative of the height along the field; heights are controlled on the canonical cores only.

## 4. Not done

- No instance of `PackageR3`, `FlowExportR3`, `CellularExportR3` (no `BlueprintR21` instance exists). All compiled checks are conditional.
- No owner edit is applied. H6 was not compiled against an edited H5.
- Still not stated: Lemma 10.2, group-ring pairings, tubes and spines of `K`, the `1/7` mini-slabs, Whitney framings.
- `PROOF_DAG.md`: the revision-1 tables remain above the new revision-3 section; where they disagree, the revision-3 section holds.
- Revision 3 has not been reviewed.

## 5. Attempts

Official: `H3TargetR3` 2 (both exit 0), `H3AssemblyR3` 1, `H3SanityR3` 1, `H3AuditR3` 1; all exit 0. Probes 023–031: failed 023 (a
`#check` of a wrong name), 027 (`H3AssemblyR3`, unbound variable), 030 (`H3AuditR3` threw on a pin that I had written wrongly; the pin
was replaced by `PackageR3.toR2` uses `PackageR2.mk`).
