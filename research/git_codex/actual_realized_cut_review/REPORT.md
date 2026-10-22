# Same-H realized original plumbing cut — scoped independent review

**Verdict: PASS for the exact assembly below.** No concrete mathematical defect found.

Author snapshot: `3e2a1d50e3ae9ad38d8df491de16931bdf849dd9`.
Formal handoff: `fc1b761dd5c9a02f2ae69a4ecae761d7b3827615`; import: `97a8a981004cca2a002c4b10bc7820120c4830f1`.
Reviewer did not author the new proof/consumer modules. The prior independent cut review identified the exact radius obligation now discharged here.

## Accepted mathematical scope

All names below are in `Poincare4D.ActualRealizedPlumbingCut`.

| Interface | Verdict | Actual evidence |
| --- | --- | --- |
| `actualRealizedCutTarget_holds : actualRealizedCutTarget` | PASS | `RealizedCutCore.lean` chooses the cut request `min rmax R`, where `R` comes from collision classification of the **same given** `G.H`. |
| Chosen-radius kernel | PASS | The chosen `r<R` and normal radius `r/2<r` put every `CompactParameters S r` point in the classified domain. Both directions of original `Relation.EqvGen` iff actual `G.H` equality are proved. |
| `RealizedCut.realization` and `.cut_closed` | PASS | The map is literally `Quotient.lift G.H`; injectivity follows from that kernel, continuity from actual `G.smooth` and quotient descent. Compact source and T2 target give a closed embedding, composed with the actual cut homeomorphism. |
| Full original markings | PASS | Both port closed embeddings, both disjointness fields, cut generator laws, whole original frontier values and zero section values are preserved. No reduced attaching subset replaces them. |
| `expanded_original_realized_cut_consumer : rawRealizedCutTarget` | PASS | The original smooth `d`, compact contractible `S`, native rank/interiority, actual isolated-pair packet and interior centers produce `G` once. Assembly uses this same `d/S/P/G`, with no supplied realization. |
| `expanded_original_AD_realized_cut_consumer : originalADRealizedCutTarget` | PASS | The literal original tube data `A` and continuous filling `D` produce the same rich collar/filling/protected generic disk `B` and `G`; realization applies to `B.beta`, original lens coordinate preimage and `B.points`. |

`RealizedCut` is an **output** record under `Nonempty`, not a raw success assumption. Its `realization_mk` gives the physical old `H` on every compact source point. The equivalence relation remains the pre-existing original generator closure, not a kernel relation invented to force injection. No global injectivity of `beta`, empty double-point set, Boundaryless hypothesis, quotient Hausdorff assumption or desired product certificate is inserted.

## Radius and topology check

The proof first obtains collision data `O,R` for the given `G`. It then requests the old full cut theorem at `min rmax R`, rather than independently choosing a cut radius and hoping the collision theorem applies. Its `hD` uses `r/2<r<R`; `hnormal` also uses `R<G.rho`.

Forward kernel compatibility is induction on the original `EqvGen` using genuine step equality. Reverse compatibility uses actual collision classification into equality/forward step/reverse step. The quotient is compact because `S × closedBall 0 (r/2)` is compact and its quotient projection is continuous. No separation property of that quotient is needed as an input to the compact-to-T2 closed-embedding theorem.

The original closed frontier marking follows from the cut generator marking and the pointwise realization formula. The zero marking uses the actual original `G.zero`, hence the original map `d`. The requested upper radius bound and all port fields are retained at the newly chosen radius.

## Kernel and artifact evidence

Reused official Lean **4.35.0** successful receipts; no compiler or dependency-bank rebuild was performed by this review.

- **41 declarations**, **6 logical modules**, **10 internal**, **0 private**, plus one declaration-free audit module.
- All owned declarations are audited with exporting disabled, including generated/internal declarations. Exact dependency union is `propext`, `Classical.choice`, `Quot.sound`.
- The gate rejects axioms, unsafe, partial and `implementedBy` declarations and checks all three theorem types against their frozen raw targets.
- All seven accepted source files, snapshots, logs, receipts and actual owned objects match the author snapshot/bindings. The original target freeze precedes Core; both consumer freezes precede their producers.
- Exactly **three** named direct supplier source/snapshot/receipt/log/object bindings and their actual first `LEAN_PATH` resolutions were checked. No whole-bank hash audit was run.
- **14 genuine warning headers**, **0 accepted errors**. All warnings are recorded; they are not relabeled as zero warnings.
- All **9 attempts**, including **2 failed attempts**, remain present and hash-bound. The accepted audit is `RealizedCutAudit-002`.

`REVIEW.json` contains exact source/object hashes, accepted receipt paths, module counts, the three supplier bindings and review limits.

Two evidence caveats are administrative, not mathematical defects: the 240-second compiler watchdog is enforced, while the RSS bound is only post-exit measurement; and `environment.json` retains old descriptive `scope/cwd/source_dir/objects` metadata. Its actual `LEAN_PATH`, first resolutions and compiler receipt root/cwd/output paths identify the new scope correctly.

## Explicitly not established here

This proves the closed embedded realization of the exact compact original cut adjunction. It does **not** prove local flatness, an open embedded neighborhood, a signed standard finite kinky-handle/whole attaching-pair identification, Casson standardness, DET, Whitney moves, 2/3 cancellation or the full topological Poincare theorem. Those conclusions remain outside this review and must not be inferred from this PASS.
