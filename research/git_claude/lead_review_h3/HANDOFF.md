# HANDOFF — LEAD-CL-REVIEW-H3 (reviewer: Claude Opus 5.5)

Status: **COMPLETE** (2026-11-13). Overall verdict: **MAJOR**.
Reviewed package: `research/git_claude/lead_h3_design` (`a70ac1aa80`). Nothing was edited outside this directory.

## Read
`REVIEW.md` starts with the verdict table, then the findings (file:line, each labelled COMPILED or ARGUED), then the required changes R1–R8.

## Verdicts in one line each
1. **Faithfulness: MAJOR.** Nothing is false for honest data, but three things H5 needs are missing:
   - M1: signs are free; COMPILED with `certResign`;
   - M2: towers and shadows are never required to miss the sheets;
   - M3: K and the pushes are not tied to the B system.

   Two points remain undecided (M5): the even-`i` convention and the orientation convention.
2. **D3: MAJOR.** Freedman threads and uses the K⁻ copies (F:3875–3881, 3898). The H5 and H6 ports move the K⁻_{i+1} columns by
   `Bmove (i+1)`, and under K⁺-only certification nothing supports that motion in `M¹_i`. K⁻-copy slots and requests are needed.
3. **D4: PASS_WITH_SCOPE.** A chain-level supplier is enough for every consumer, provided its boundary is the oriented matrix,
   acyclicity is derived, and the K⁻ identification is proved.
4. **D1: MAJOR.** The slot is not part of `Package`/`H3Target`, so it is decorative for the deliverable. `G₀` needs oriented signs plus
   K provenance; a sketch is in REVIEW §Q4.
5. **Consumers: PASS (COMPILED).** The bridge, H4 and H5 targets and H6's `oneChunkExchangeTarget` all typecheck on `Package`.

Extra: **D2: PASS_WITH_SCOPE.** Enlarge `Bsupport`, and localise `casson.support`.

## Evidence
- `source/RevH3Check.lean`, official build `build/RevH3Check-003.json`: exit 0, no `sorry`, standard axioms only.
- `-001` and `-002` failed (exit 1: a name clash, then structure-eta) and are superseded.
- Probes 002–009 in `dev/probe/runs/` are not evidence.

## Not done / open
- No explicit counterexample to "H3b with a signs-only slot"; it is ARGUED as not derivable.
- The even-`i` convention was not settled, because the blueprint has no B/X seam field.
