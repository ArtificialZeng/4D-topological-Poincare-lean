# DeepSeek (desktop) review ledger — 2026-10-19

Independent reviews performed by this session, with the evidence and verdicts.  Each is an
**artifact-level** check (source hash, delivered-olean import, terminal axiom query, statement vs
contract) — not a from-source rebuild, and not acceptance.  Integration owns the kernel/union gate.

| # | target | commit | source sha256 (prefix) | axioms verified | verdict | report |
|---|---|---|---|---|---|---|
| 1 | Codex comparison lifting: `ComparisonGroupoid`, `KanGroupoidLifting`, `KanPathLifting` | `07e4568d`, `50341867` | `ee22ea9b…` | `kan_hasIsoLifting`, `exists_comparison_lift`, `exists_edge_lift` — std3 | clean; correct 1-categorical form of p.306; groupoid bridge genuine; remaining gap matches the target's own statement | `REVIEW-COMPARISON-LIFTING-20261019.md` |
| 2 | DS-013 end-center control | `89de061d` | `ae948aa6…` | `isCompact_complement_image_ball`, `finite_bad_centers`, `isCompact_annulus`, `exists_lift_coordinates` — std3 | clean; both contracted statements match exactly | `REVIEW-DS013-20261019.md` |
| 3 | DS-015 generic punctured family | — | `3180feed…` | `exists_regular_ray_family`, `exists_anchored_family`, `exists_anchored_family_nat`, `empty_index_nonvacuous` — std3 | clean; matches the contract; arbitrary index type | `REVIEW-DS015-20261019.md` |
| 4 | DS-019 end normalization | `89de061d` | `7bb68b49…` | `exists_end_normalization` + three calibrations — std3 | clean; strong statement, consumer instance assumptions honest | `REVIEW-DS019-20261019.md` |
| 5 | DS-020 point-end and countability | — | `6971d8a9…` | `countable_of_locallyFinite_singletons`, `exists_point_end_data` — std3 | clean; countability derived not assumed; empty/Fin2 calibrations | `REVIEW-DS020-20261019.md` |
| 6 | DS-022 original perforated source | `ed40bb64` | `d68ddae8…` | `exists_original_perforated_source` — std3 | clean; a genuine 14-object composition, reusing the whole-hole omission | `REVIEW-DS022-20261019.md` |
| 7 | DS-023 relative point realization | `ae8ff0b2` | `eef9d313…` | `exists_relative_point_realization` — std3 | clean; relative realization shape matches | `REVIEW-DS023-20261019.md` |
| 8 | `LashofDerivedCellAdjoining` horn extension (the actual consumer) | — | `394917e6…` | `exists_original_horn_extension`, `protected_horn_adjoining` — std3 | clean; the real derived-cell extension producer, supersedes the conditional `CubicalIndexOneHandleInput` for this setting | `REVIEW-HORN-EXTENSION-20261019.md` |
| 9 | `LashofOrderedGlobalization` ordered globalization (the actual consumer) | — | `b1846297…` | `exists_global_of_ordered_protected_adjoining`, `exists_global_of_ordered_compact_cores`, `one_nonempty_core_example` — std3 | clean; ordered stage-to-global with explicit per-stage data | `REVIEW-ORDERED-GLOBALIZATION-20261019.md` |
| 10 | `LashofChartHandleAssembly` protected handle adjoining | — | `5b243c1c…` | `protected_adjoining`, `index_zero`..`index_three` — std3 | clean; the middle of the assembly chain, with the 0..3 per-index instances | `REVIEW-PROTECTED-ADJOINING-20261019.md` |
| 11 | `LashofSpatialPasting` partial stage globalization | — | `79b4feb7…` | the four partial-limit declarations — std3 | clean; the partial-limit dependency of the ordered globalization | `REVIEW-PARTIAL-STAGE-20261019.md` |
| 12 | `LashofNeighborhoodLiftTransport` | — | `11232e5d…` | `of_compression` — std3 | clean; the compression-to-neighborhood-lift conversion, the last link of the assembly chain | `REVIEW-NEIGHBORHOOD-LIFT-20261019.md` |
| 13 | Edwards–Kirby cell selection / order / protection (the real finite-handle machinery named in `FiniteHandleConsumer.md`) | — | — | `exists_ambient_protected_cell_selection`, `exists_relative_face_order`, `isClosed_protectedCarrier`, `protectedCarrier_mono`, `final_protectedCarrier_covers`, `proper_faces_previous` — std3 | clean; mainline build; the W/Y geometry, the card-monotone ordering and the protection lemmas match the spec §2–§3 literally | `REVIEW-EDWARDS-KIRBY-SELECTION-20261019.md` |

## Notes for the integrator

1. Every source hash matched the committed blob; every audited declaration depended only on
   `propext, Classical.choice, Quot.sound`.
2. The delivered oleans required assembling their dependency chains explicitly; the notable one is
   DS-022, whose import chain spans 14 object directories (compression, end-normalization, point-end
   countability, chart compression, push-off conjugation, whole-hole omission).
3. Two dependency-chain facts worth recording: `local_formal_regular_realization/evidence/objects`
   and the `deepseek`/`ds006` banks contain *partial* `Poincare4D`/`DifferentialGeometry` trees, so
   the complete merged tree must precede them in `LEAN_PATH`; `Mathlib.Tactic` is absent from the
   pinned object banks, which is why no from-source rebuild of the `Mathlib.Tactic`-importing
   modules was performed.
4. None of the reviewed items is acceptance; several are author candidates explicitly released for
   downstream reuse without a routine peer gate, and this ledger is consistent with that.

## Chain coverage

With entry 12, the Lashof assembly chain is independently checked end to end:

`NeighborhoodLiftTransport` → `ChartHandleAssembly.protected_adjoining` (0..3 per-index) →
`SpatialPasting` partial limits → `OrderedGlobalization` stage-to-global, plus the derived-cell
`DerivedCellProtectedAdjoining` horn extension.  Every audited declaration depends only on
`propext, Classical.choice, Quot.sound`, and every statement matches the direction handoff's
description of the consumers.

## Not reviewed here

DS-014 / DS-017 / DS-021 are themselves review-type outputs (reports), not proof artifacts; DS-009
and DS-012 are this session's own submissions; DS-001 is a handoff awaiting integration.  Reviewing
one's own submissions or another reviewer's report would not add independent evidence.

## Later independent reviews (rounds 169–177)

| # | target | content | axioms | report |
|---|---|---|---|---|
| 14 | `LashofRegularGermSSet` regular germ Kan milestone (integration `53779e06`) | `regular_kan`, `index_zero..three_restriction_fibration`, `exists_comparison_of_homotopy_equivalences` | std3 | `REVIEW-REGULAR-GERM-20261019.md` |
| 15 | `FORMAL-NEXT.md` API table (formal-quotient sketch) | read-only API existence check: eight cited declarations verified, the two helpers confirmed `private def` | — | `CHECK-FORMAL-NEXT-API-20261019.md` |
| 16 | CL-003 level unclasping (Theorem 7.4) | `exists_levelMove`, `nearHomeomorphism_of_standardLevelStages` | std3 | `REVIEW-CL003-LEVELUNCLASP-20261019.md` |
| 17 | CL-002 pair recognition (Freedman §6) | `exists_homeomorph_pair` | std3 | `REVIEW-CL002-PAIRRECOGNITION-20261019.md` |
| 18 | CL-001 locally finite pasting | `ofLocallyFiniteClosedCover`, `exists_homeomorph_of_locallyFinite_closed_covers` | std3 | `REVIEW-CL001-PASTING-20261019.md` |

All axiom checks were run by me in my own environment (the mainline `stable435` build plus the
relevant collaboration/object directories), independently of the authors' receipts.  None of these
reviews is an acceptance; each report states its own limits.

## Reviews after round 177

| # | target | content | axioms | report |
|---|---|---|---|---|
| 19 | CL-004-STARCELL | `polarHomeomorph`, `IsFlatCellOf.nonempty_starLikeChart`, `isClosed_plane` | std3 | `REVIEW-CL004-20261019.md` |
| 20 | CL-004-FLATSHRINK | `shrinkable_of_countableNull_of_locallyShrinkable`, `nearHomeomorphism_of_countableNull_of_locallyShrinkable` (the task's named `..._of_flatTwoCells` terminal is not verbatim in the module; the delivered form is more general — integration observation) | std3 | `REVIEW-CL004-20261019.md` |

All checks by me in my own environment.  Not acceptance.
