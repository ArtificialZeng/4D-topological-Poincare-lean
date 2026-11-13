# REVIEW — LEAD-CL-REVIEW-S10R4: §10 H2 export rebased on triad R4

Reviewer: Claude (Opus 5.5), 2026-11-13. Package reviewed: `research/git_claude/lead_section10_export_r4` at `8f96f299d`
(author Claude Fable 5.2). The target freeze and `FILES.sha256` match the files on disk (checked with `shasum`). **The original
theorem `poincare_4d_topological` is INCOMPLETE.** This review proves nothing about it.

Abbreviations: `T` = `source/S10R4ExportTarget.lean` (reviewed), `C3` = `codex-4/…/lead_section10_skeleton/source/Section10CanonicalR3.lean`,
`G` = `codex-4/…/lead_section10_skeleton/source/Section10Geometry.lean`, `CTG` = `codex-4/…/lead_triad_interface/source/CompactTriadGeometry.lean`,
`R3C` = `codex-4/…/lead_triad_contract_r3/source/TriadContractR3Target.lean`, `R4C` = `codex-3/…/lead_triad_contract_r4/source/TriadContractR4Target.lean`,
`H6` = `claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean`, `F:n` = line n of `research/sources/freedman1982.txt`.

## Verdict table

| # | Question | Verdict |
|---|---|---|
| 1 | Faithfulness of `CanonicalPresentationR4` to the old export | **MAJOR.** Two things are dropped besides the corner tangents. (a) Ambient smoothness: the old `inclusion_smooth`/`inclusion_tangent` are dropped without mention, and R4 does not force this drop. (b) Side support: the old `side`/`side_product`/`side_eq` become `side_empty`. No Lean consumer reads (a) or (b) through the export. (b) is read through the legacy `RelTriad.side` by H6. Its consequence is the blocker under Q2. |
| 2 | Honesty and non-vacuity of the open Props; the three Diagram-10.6 readings | **BLOCKER.** The statements are honest and not vacuous (COMPILED). But `emptySideTarget` and the side-free export are, on the surrounding text, false for Freedman's B/X chunks (ARGUED). That makes `chunkExportTarget` for an honest chunk and `H2ExportTargetR4` unsatisfiable. `classToTailTarget` uses the right subspace but demands a literal map of pairs (risk). `in_tail` and `slab_faces` are at risk. `in_stage` is automatic (COMPILED). Morse provenance is absent. |
| 3 | The conditional obstruction `CornerGerm` | **PASS_WITH_SCOPE.** `CornerGerm` is a reasonable chart-level hypothesis that an honest old record satisfies (ARGUED). The obstruction is in fact broader than cancelling pairs. Leaving the old export is justified even without the unconditional transfer. Moving to *side-free* R4 is justified only for the corner half (see Q2). |
| 4 | Re-indexing claims | **PASS_WITH_SCOPE.** The core claim is confirmed by grep: only `Section10CanonicalR3.lean` reads inside the old export. The PLAN §4 list is incomplete: it misses audits, the R4 adapter target, two declarations in `Section10SkeletonR3`, and the `integration/` mirrors. The full list is below. |

**Overall: BLOCKER for adopting `S10R4ExportTarget` as THE H2 port.** It is not a blocker for the decision to leave the old export.
Both ports fail Freedman's chunks, for complementary reasons. The old export fails at handle corners. Side-free R4 fails at the chunks' sides/corners
(F:3568–3570, F:3637–3639, Spec 2 at F:3611–3613). The required fix is a side-boundary extension of R4 before H2 is frozen on it.

## Compiled evidence

| Claim | Receipt / run |
|---|---|
| `export_faces_disjoint`: every `PresentationExportR4 Q` forces `Disjoint Z.lower Z.upper` | official `build/RevS10Checks-001.json` (exit 0) |
| `chunkExportTarget_false_of_meet`: if the legacy faces meet or the side is nonempty, `¬ chunkExportTarget Q` (the target has bite) | same |
| `classToTail_in_tail`: `classToTailTarget B` alone forces every B carrier into `E.raw.tail (B.raw.tailIndex i)` | same |
| `in_stage_free`: for every `R` and every `CanonicalPresentationR4`, some `R.exhaustion n` contains the carrier (`R.exhaustion` is a `CompactExhaustion`, and X is compact) | same |
| `SmoothRealizationR4`: `ContMDiff Model nativeModel ∞ C.final` and an injective `mfderiv` are statable on R4 | same |
| Axioms of the three theorems: `propext`, `Classical.choice`, `Quot.sound` only | probe run 005 |
| `W U = CappedCylinder U = {z : P × I | z.2 < 1 ∨ z.1 ∈ U}`; `top : C(U, W U)` | probe run 007 (`#print`) |

Probes 002–004 are the drafts of the official module. Run 006 failed on a namespace typo, the only failed probe. No `sorry`, `admit` or axiom
appears in `source/RevS10Checks.lean`.

## Findings

### F1 (Q1, MAJOR) — ambient smoothness silently dropped
- Old: `CompactTriad.inclusion_smooth` and `inclusion_tangent` (CTG:49–52) make every stage a smoothly immersed (by `⊆`, embedded) codimension-0
  piece of `W U`. New: `final : C(spaces.X, W U)` plus `IsClosedEmbedding` only (T:49–50). `middleMap`/`initialMap` inherit just continuity (T:59–61).
- This drop is NOT forced by the corner problem. That problem concerns handle cells at `Foot ∩ FreeFace`. R4's X has model `(𝓡 4).prod (𝓡∂ 1)`
  with no corners (R3C:12, R4C:30). The field is statable (COMPILED, `SmoothRealizationR4`).
- PLAN §2 and REPORT §2 never mention the drop. ADAPTER_GAPS.md (row 1) lists these fields as old data beyond R4.
- No Lean consumer reads them through the export (grep, Q4). Semantically they are needed: Freedman stays "in the smooth category on which we
  depend for the final construction" (F:3557). Without them a three-handle trace `BhandleTrace4` is only a topological embedding in `W U`.
  The middle level's smoothness comes only from the unrelated `Relative23.smooth` charts (G:129).
  ARGUED.
- Required: add `final_smooth`/`final_tangent` (as in `RevS10Checks.SmoothRealizationR4`) to `CanonicalPresentationR4`. Alternatively, list the drop
  explicitly as a deferred obligation.

### F2 (Q1, recorded; consequence in F3) — side support removed
- Old: `CompactTriad.side`, `side_closed`, `side_face`, `side_product`, `side_lower`, `side_upper` (CTG:55–71). `face_normal_form` places corners
  only at side ∩ face (CTG:61–65). `PresentationExportR3.side_eq` reads them (C3:49).
- New: `side_empty : Z.side = ∅` (T:104). R4 faces are disjoint and closed (R3C:15–20). Each face is the image of a compact *boundaryless*
  four-manifold through `EndCollar` (R4C:31–36, R3C:111–122).
- This is explicit, not silent: PLAN §2 row 2 and the `emptySideTarget` docstring (T:171–172) say so. PLAN calls it a field rename, however,
  and it is a loss of capability.
- Downstream, chunk sides are read through the legacy `RelTriad.side`: H6:29 (incidence via `A.side ∩ B.side`), H6:43, H6:100 (`side_agree`), and
  H6:165–167 (`ExchangedChunk.side_eq`/`side_chart_eq`).

Other old fields are derivable or have R4 analogues, and are not regressions (ARGUED). These are `compact`, `lower_upper`, `lower/upper_face`
(R4 `EndCollar`), `handle_smooth` (per-label `twoSmooth`/`threeSmooth`), and `quotient`/`old_eq`/`cell_eq`/`seam`/`lower_eq`/`upper_eq` (R3C:25–39).
`attach_interior` is moot without a side. The marks, sphere and tube equations match the old ones exactly: `ascending_eq` at `zeroDisk 2` equals
the old `RevisedSphereRecord.ascending` (TriadPresentationTarget.lean:105–108). `incidence_eq` and `ExchangedBoundaryIdentificationTargetR4`
(T:156–164) are the R3 statements (C3:90–98) moved to the new type.

### F3 (Q2, BLOCKER) — `emptySideTarget` and the side-free export are false for Freedman's chunks (ARGUED)
- Text: `z_n = W_n \ W_{n+1}`. For one parity, `∂⁺z_n = z_n ∩` (one boundary end) and `∂⁻z_n = ∂z_n \ ∂⁺z_n`, with the roles swapped for
  the other parity (F:3568–3570; the OCR garbles which end goes with which parity). These are complementary parts of one boundary, so their
  closures meet along a 3-manifold.
  For the block approximations: `∂⁻Y = V'_n \ V'_{n+k} ∪ Fr W_n`, `∂⁺Y = V_n \ V_{n+k} ∪ Fr W_{n+k}` (F:3637–3639). Spec 2 (F:3611–3613) and
  Diagram 10.5 ("vertical boundary represents (3-manifold) × interval", F:3584) describe vertical sides.
- In this formalization `W U = P × [0,1) ∪ U × {1}` (COMPILED run 007), and U is noncompact. Any neighbourhood of infinity `W_m` meets the cap
  `U × {1}`, and its frontier meets that cap in a nonempty compact 3-manifold. Hence `Fr W_{n+k} ∩ cap ⊆ ∂⁻Y ∩ ∂⁺Y ≠ ∅`.
  Equivalently, `∂⁻B_i` is a compact four-manifold WITH boundary. B_i ⊂ Y⁺ keeps this through the slab additions (F:3652–3662, 3669–3672).
- R4 cannot represent this. Its faces are disjoint closed sets covering the boundary, and each is a boundaryless compact 4-manifold (F2).
  With the old side mechanism removed, `chunkExportTarget Q` is false for such a chunk whichever legacy convention is used: faces meeting, or a
  nonempty side (COMPILED `chunkExportTarget_false_of_meet`). So `BlueprintR4` (T:137–146) and therefore `H2ExportTargetR4` (T:198–200) are
  unsatisfiable by honest data. `emptySideTarget` (T:173–175) is false, or true only by an encoding that the export then rejects.
- H6's design assumes sided chunks (F2 list). The author's own caveat (T:171–172, PLAN §3.3) is honest. But the frozen H2 target conjoins it,
  and the text available locally already decides it negatively.
- Required: a reviewed side-boundary extension of R4 before H2 is frozen on R4. It must keep the R4 corner relaxation, add a side face with
  product collar and corners only at side ∩ face, make the faces compact four-manifolds with boundary, and require attachment away from the side.
  Until then, `H2ExportTargetR4` must be marked "conditional on side-free chunks, believed false".

### F4 (Q2, MAJOR) — the three Diagram-10.6 readings and the provenance record
1. **Subspace in `classToTailTarget` (T:183–188): correct.** It is forced by the legacy type of `Blueprint.homology_basis` (G, the
   `homology_basis` field), not chosen freely. It matches Spec 3, "represent a basis for H3(W_i, ∂⁻W_i)" (F:3620–3621), with
   `∂⁻ = Fr W_n ∪ cap part` (F:3637). The *form* is brittle, though. The statement demands a literal map of pairs `g` with `g = final`.
   That forces `carrier ⊆ tail` (COMPILED `classToTail_in_tail`) and `final '' ∂⁻B ⊆ frontier ∪ cap`. B ⊂ Y⁺ includes slabs glued "toward and
   away from ∞" (F:3652–3653). These are only collar-equivalent, and the slab faces of `∂⁻Y⁺` need not lie in `Fr W_n ∪ cap`. Freedman's
   "represent" is up to that equivalence (ARGUED).
   Required: weaken to a comparison through a pair inclusion that is a homology isomorphism (or a homotopy of pairs). Or prove separately
   that Freedman's B_i fits inside the tail with `∂⁻B_i ⊆ ∂⁻W`.
2. **`in_tail` (T:131): risk.** For B it is redundant given `classToTailTarget` (COMPILED). For X: X is built inside
   `Z = W_n \ W_{n+k+l} ∪ (slabs so far constructed)` (F:3711–3712). Slab material can lie outside `W_n` (ARGUED).
3. **`slab_faces` (T:132–133): unverifiable, at risk.** It is consistent with `S³_i = (∂⁻B_i \ ∂⁺Z_{i−1}) × [0,1]` (F:3727). Slabs away from ∞ are
   products over `(V_p \ V_p') × interval` along the boundary (F:3728–3731). These can meet chunks along vertical sides, which this field
   forbids (and with F3, sides exist). The Diagram-10.7 slabs are absorbed into Y⁺ ⊇ B (F:3652–3672). If such a slab is a `raw.slabs i s`,
   it meets B in a full slab.
4. **`in_stage` (T:129) is automatic** (COMPILED `in_stage_free`) and carries no provenance. `ChunkProvenanceR4` is therefore set containment
   only. Review obligation 2 (triad R3 review §3 item 2) asks for "provenance from the chosen `OriginalRealization U`, selected tails and
   original Morse/slab data". Nothing ties the R4 triad's handles or `Regular.height` to `R.function`. Compare the old
   `RelativeModification.comparison/fixed/toOriginal/same_point` (TriadPresentationTarget.lean:157–167). PLAN §3.2's "the provenance half of
   item 2" overstates this.
5. REPORT §2 says a wrong reading makes `classToTailTarget` "unsatisfiable, not false". For an existential target the two are the same. A
   wrong reading makes `H2ExportTargetR4` false for honest data.

Not vacuous (COMPILED): `chunkExportTarget` has bite. `classToTailTarget` constrains the carrier. `ExchangedBoundaryIdentificationTargetR4` is a
nontrivial equation inherited unchanged from R3. None of the open Props is a disguised hypothesis. All are definitions with no `_holds` proof
(author audit, `build/S10R4Audit-001.log`; not re-run by me).

### F5 (Q3, PASS_WITH_SCOPE) — `CornerGerm`
- Content (S10R4OldExportObstruction.lean:158–173):
  - a linear frame of the corner quadrant into the final chart, and the upper normal functional `ν`;
  - a differentiable patch of the old (middle-stage) face with `ν` minimal at the corner;
  - the free direction keeps `ν` constant, and the four foot directions follow the patch.
  Then every derivative direction lies in `ker ν`, which contradicts `cells_tangent` (injective into five dimensions).
- An honest old record satisfies it (ARGUED):
  - `face_normal_form` makes the old upper face a smooth hypersurface `{ν = 0}` without ridges (CTG:61–65).
  - The corner of a three-handle maps into that face, since the free face lies in `upper` (author's compiled `old_free_face_upper`).
  - Near it, the middle stage's upper face outside the foot is still part of the final upper face.
  - The patch exists because both stages are immersed codimension-0 in `W U` (CTG:49–52), so the stage inclusion is smooth by the inverse
    function theorem in charts.
  This is the classical "straightening the angle" obstruction. It needs only one three-handle with this local picture, not a cancelling pair.
  So the obstruction is BROADER than PLAN §1 says.
- The move away from the old export is justified even without the unconditional transfer. The supplier's compiled
  `old_export_requires_corner_tangent` (Section10AdapterTarget.lean:34–37) plus the local model refutation make the old record unusable for
  any honest handle (ARGUED). Scope: the destination must not be side-free (F3).

### F6 (Q4, PASS_WITH_SCOPE) — re-indexing list (textual grep over every `*/research/git_*/*/source`; ARGUED)
Confirmed: `.Bexport`, `.Xexport` and `.canonical` occur only in C3. The consumers read only `B.raw` (44×), `B.BhandleTrace` (2×),
`B.selectedIndex` and `B.index_eq` (1× each). Every file and line that must change:

| File (`codex-4/research/git_codex/…` unless stated) | Lines | Change |
|---|---|---|
| `lead_section10_skeleton/source/Section10CanonicalR3.lean` | 24–28, 30–40, 42–57, 60–61, 71–77, 81–85, 90–98 | superseded by T (or retired) |
| `lead_section10_skeleton/source/Section10SkeletonR3.lean` | 17–18, 20–23, 25–28 (author lists these); **36–38 `nonsingular_of_normalizationR3`, 63–66 `action_moves_intersectionR3`** (missed) | re-index `B` |
| `lead_section10_skeleton/source/Section10PhasesR3.lean` | 24, 55, 61, 89, 98, 107 | re-index |
| `lead_section10_skeleton/source/Section10ActionR3.lean` | 20, 32, 64, 84; **68 `B.BhandleTrace` → `BhandleTrace4`** | re-index + rename |
| `lead_section10_skeleton/source/Section10SkeletonTargetR3.lean` | 21–35 (`RemainingGeometryR3`: 25, 28, 29, 31, 33), 41–43, 47, 52, 58, 62, 67 | restate |
| `lead_section10_skeleton/source/Section10SkeletonAuditR3.lean` | **60, 68–69** (name pins `BlueprintR3.BhandleTrace` ↦ `CompactTriadInterface.RelativeLayer.cells`) | re-pin to `BhandleTrace4` ↦ `TriadContractR3.Layer.cells` (missed) |
| `lead_section10_request_bridge/source/PostPassRawTarget.lean` | 18, 51, 62 | re-index |
| `lead_section10_request_bridge/source/PostPassTowerTarget.lean` | 16 | re-index |
| `lead_section10_request_bridge/source/RequestBridge.lean` | 14 | re-index |
| `lead_section10_request_bridge/source/RequestBridgeTarget.lean` | 16 | re-index |
| `lead_section10_request_bridge/source/RequestTransport.lean` | 15 | re-index |
| `lead_section10_request_bridge/source/RequestBridgeAudit.lean` | 33–61 (name-based) | re-run only (missed) |
| `claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean` | 131 (variable line; `ExchangedChunk` 160–175 etc. follow) | re-index |
| `claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkReductions.lean` | 18 | re-index |
| `codex-3/research/git_codex/lead_triad_contract_r4/source/Section10AdapterTarget.lean` | 17–22, 24–37, 47–64 (pins old types) | mark superseded (missed) |
| `integration/research/git_{codex,claude}/…` mirrors of the four packages above (7 + 5 + 2 + 1 files) | same lines | re-sync (missed) |

The `dev/probe/*.lean` copies in the request bridge and H6 packages are archives and need no change. Re-indexing is mechanical (ARGUED): no
body reads beyond the four fields above, and Prop-valued fields over a `Type 1` `BlueprintR4` are fine. But F3 means the re-indexing should
target the side-extended R4, not this one. Otherwise it would have to be done twice. Suggestion: re-index the consumers by a minimal
interface (`raw`, `selectedIndex`, `index_eq`, a trace function) to avoid a second churn.

## Required changes (summary)
1. (BLOCKER, F3) Design and review a side-boundary extension of R4. Restate `CanonicalPresentationR4`/`PresentationExportR4` with `side_eq`
   instead of `side_empty`. Retire or re-label `emptySideTarget` and `H2ExportTargetR4`.
2. (MAJOR, F1) Add the ambient smooth-immersion fields for `final`, or record their omission as an explicit deferred obligation.
3. (MAJOR, F4) Weaken `classToTailTarget` to a homology comparison through a collar/slab-equivalent pair. Move `in_tail` and `slab_faces` out
   of the load-bearing `BlueprintR4` into separately open, source-checked Props. Drop `in_stage` or replace it with real relative-Morse
   provenance. Correct REPORT §2 ("unsatisfiable, not false").
4. (Minor, F5) PLAN §1: the obstruction applies to any honest three-handle corner, not only to cancelling pairs.
5. (Minor, F6) Complete PLAN §4 with the missed files and lines.

## Scope and conduct
Read-only outside this directory; no Git state change, install, network or sub-agent. Lean was used only through `dev/probe/run.py` (runs 002–007)
and `environment/build.py RevS10Checks` (receipt 001, exit 0). Diagram 10.6 is absent from the local text, so every claim about it is ARGUED from
the cited surrounding lines.
