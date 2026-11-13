# REPORT — LEAD-CL-H1-HANDLE: the one-handle neat-frontier sub-leaf and the I2–I5 sub-statements

Claude (Opus 5.5), 2026-11-13. Design and freeze; review requirement R2. **The original theorem is INCOMPLETE.**
No handle move is constructed. None of I2–I5 is proved.

## Official builds (Lean 4.35.0, `environment/build.py`)

| Module | Receipt | Exit | Content |
|---|---|---|---|
| `H1HandleTarget` | `build/H1HandleTarget-001.json` | 0 | FROZEN definitions only (220 lines) |
| `H1HandleReduce` | `build/H1HandleReduce-001.json` | 0 | proved reductions (325 lines) |
| `H1HandleSanity` | `build/H1HandleSanity-001.json` | 0 | honest empty instance, rejected variant (95 lines) |
| `H1HandleAudit` | `build/H1HandleAudit-001.json` | 0 | throwing audit: EXACT_TYPES, FROZEN_DEFINITIONS_AND_OPEN_STATUS, closure walk (59047 constants, 202 owned roots), axioms exactly `propext`, `Classical.choice`, `Quot.sound` |

Every official attempt passed on its first try (no strikes). There is no `sorry`, `admit`, `unsafe`, `partial`,
`implemented_by`, `native_decide`, and no new axiom. Probe runs 002–017 are under `dev/probe/runs`. They are not
evidence. Run 015 was killed by the tool timeout during a name search and has no effect.

## What is proved (exactly)

- `handleNeatTarget_subtract_of_attach : handleNeatTarget U .attach → handleNeatTarget U .subtract`.
  Subtracting a batch from `X = {c ≤ ρ}` is the same as attaching the batch to `{ρ ≤ c}` with `(−ρ, −c)`.
  The proof uses `neatLevelTarget_holds` (frontier = level), shrinks the support with
  `exists_open_between_and_isCompact_closure`, and transfers every field: the outside equality via closures
  on an open set, `nested`, `core_done`, the trace, the frontiers, the cocores, and both retractions.
- `negNeat`, `neat_interior_eq` (`interior X = {c < ρ}`), `neat_closure_compl_eq`, `neat_frontier_le_eq`,
  `neat_closure_compl_le_eq`, `critical_neg_iff`.
- `run_batch`: a batch with support `O ⊆ B` gives a closed neat tail with `Y \ B = X \ B`.
  `runs_trade` does the same for an attach batch followed by a subtract batch.
- `improveTarget_of_geometry R k prog`: if `Runs prog` and `improvementGeometry R k prog` hold, then
  `improveTarget R k`. The proof sets `sel n = n + 2d` (parity kept), uses floors `lo (sel n) − d`
  (unbounded), and uses `InvUpTo.congr_parity`.
- `improveTarget_one_of` / `two_of` / `three_of` / `four_of`: `handleNeatTarget U .attach` plus
  `i2Geometry R` / `i3Geometry R` / `i4Geometry R` / `i5Geometry R` gives `improveTarget R 1/2/3/4`.
  `improveTargets_of_handle` gives all five leaves, taking I1 as a hypothesis (I1 is proved elsewhere as
  `improveTarget_zero_holds`; this packet does not import it).
- Sanity:
  - `handleNeatTarget_empty` (honest instance): the empty batch has a result for every neat tail, mode and
    support.
  - `core_mem_support`: any result forces every point of the open core into the support.
  - `noSupportVariant_false`: the leaf without the hypothesis "support ⊇ cores" is false whenever a single
    site exists. This rejection is CONDITIONAL, because no `HandleSite` is constructed here.

## Consequence for the H1 DAG

Combined with the accepted results (`h1Target_of_leaves`, `neatLevelTarget_holds`, `improveTarget_zero_holds`),
H1 now reduces to five open statements:

`handleNeatTarget U .attach`, `i2Geometry R`, `i3Geometry R`, `i4Geometry R`, `i5Geometry R`.

I did not write the final composition `H1Target R ⇐ these five` as one theorem, because it needs imports from the
I1 packet. It is a three-line corollary of `improveTargets_of_handle` and `h1Target_of_leaves`.

## Leaves for Codex workers (sizes: S < 100 lines, M 100–400, L 400–1500, XL more)

| Leaf | Statement | Size | Weaker prover? | Notes |
|---|---|---|---|---|
| HA | `handleNeatTarget U .attach` | XL | split first (below) | The smooth handle-and-smoothing theorem with the trace retractions. |
| HA1 | neat part: exists `Y` with `NeatFrontier`, `Y \ O = X \ O`, `X ⊆ Y`, cores ⊆ `interior Y` | L | YES | Differential topology: tubular neighbourhood of the core, bump `ρ + Σ M_i·χ_i ∘ (radial)`, regularity at the new level. The cut-off method of I1 (`ρ − M·χ`) is the model. Three cases: interior, bottom half, top half. |
| HA2 | the two `StratRetract`s and the cocores for the `Y` of HA1 | L–XL | YES, if HA1 builds `Y` from explicit local coordinates | Needs a standard model of the handle and a collar of the frontier near the attaching region. |
| I2 | `i2Geometry R` | L | NO (Freedman) | arcs `r_1(γ) ⊂ V_{n−1}`, finitely many components (compact frontier), π0 from `retract_core` |
| I3 | `i3Geometry R` | XL | NO | DESIGN-OPEN internally: transversality of Δ in dimension 5; the pieces of Δ outside `W_n` are planar surfaces, not disks |
| I4 | `i4Geometry R` | XL | NO | CANDIDATE only (SPEC §4.3): the incidence of handles with V' is unresolved; no excision or LES supplier |
| I5 | `i5Geometry R` | XL | NO | uses y3; F:3532 ("will not affect the first four") is unproved by Freedman |

Recommended order: HA1, then HA2, then I2. Do not assign I4 until §4.3 is decided against the text.

## Design decisions to check (for the lead)

1. **Framing is existential.** The prover of HA chooses it. None of the five invariants depends on it.
   If H2 needs a specific framing, add a field.
2. **Batches, not single handles.** Transversality is measured with `N.ρ`. A later single move would need
   transversality for a new defining function, whereas Freedman attaches all handles of one improvement at
   once.
3. **The trace retractions are part of the leaf.** Without them a "result" is any neat set equal to `X`
   outside `O`, and no invariant can be read off. They are strata-preserving, which is the content needed for
   π0 and π1 of `V_n` and `V'_n`.
4. **Half-handles along V and V'** are included because I2's arcs lie in `V_{n−1}` (F:3481). Handles whose
   attaching sphere lies in `V'` but not in the frontier are NOT included (SPEC §4.3).
5. **Stage-free geometry with a level margin `d`.** This follows REVIEW Q1-a. The input tail is any closed
   neat tail with the first k invariants. `R` (with y1–y4) is available.

## Limits and honesty

- `freedman1982.txt` was not readable in this run. Page and line references come from the reviewed frozen SPEC.
- The truth of `handleNeatTarget` is ARGUED (standard handle attachment and corner smoothing), not checked.
- The truth of `i2`–`i5Geometry` is Freedman's argument, unverified. `i4Geometry` may be too narrow.
- No H2 consumer design was available. Review R5 (does H2 need the handles in `H1Output`?) remains open.
- Boundary slip: one probe output was redirected once to `/tmp/r1.txt` and deleted immediately. Nothing else
  outside this directory was written.


---------------------------------------------------------------------------------------------------------------
# REVISION 2 (answers review R1–R5) — see SPEC_R2.md

| Module | Receipt | Exit |
|---|---|---|
| `H1HandleTargetR2` (FROZEN, 333 lines) | `build/H1HandleTargetR2-002.json` | 0 (001 also 0; 002 only marks `iterProg` `noncomputable` so the audit sees no compiler `_unsafe_rec`) |
| `H1HandleReduceR2` (284) | `build/H1HandleReduceR2-002.json` | 0 |
| `H1HandleSanityR2` (119) | `build/H1HandleSanityR2-002.json` | 0 |
| `H1HandleAuditR2` (133) | `build/H1HandleAuditR2-001.json` | 0: EXACT_TYPES, FROZEN_DEFINITIONS_AND_OPEN_STATUS, closure 59190 constants / 289 roots, axioms std3 |

No strikes. r1 files untouched.

## Proved in r2 (exactly)
- `handleNeatTargetR2_subtract_of_attach` (all placements incl. mixed; cocore transfer per placement).
- `handleNeatTargetR2_attach_of_split`: HA0 ∧ HA1 ∧ HA2a ∧ HA2b ⇒ attaching leaf.
- `runs_seqR2` (no hypothesis), `afterBatchR2_nonvacuous`, `improveTarget_{one..four}_of_R2`, `improveTargets_of_R2`.
- `improveTarget_{one..four}_of_W`, `improveTargets_of_split` (I1 + HA0–HA2b + four weak geometries ⇒ all five leaves).
- Sanity: empty batch result (R2); R1 shape checks (`finrank (CD k) = 5 − k`, half cocore domain, face in `V_s`);
  `noSupportVariantR2_false` (conditional on one site); `not_afterBatchR2_of_isEmpty`; `afterBatchW_of_isEmpty`.
- Still NOT done: no `HandleSiteR2` constructed; no singular-homology check of the R1 fix (ARGUED only).

## Leaves for workers (r2)
| Leaf | Prop | Size | Weaker prover? |
|---|---|---|---|
| HA0 | `handleModelExistsTarget U` | XL (no tubular-neighbourhood theorem in Mathlib) | partly: split by placement |
| HA1 | `handleNeatModelTarget U` | L | YES (gluing of two defining functions near the chart edge; regularity of μ₁ is a 1-variable estimate on `smoothTransition'`) |
| HA2a | `modelRetractTarget` | M–L | YES (pure Euclidean; 3 placements × k = 1, 2) |
| HA2b | `handleGlueTarget U` | L | YES (pasting lemma; cocore parametrisation by `CD k`) |
| I2 | `i2GeometryW R` | L | NO |
| I3 | `i3GeometryW R` | XL | NO (transversality of Δ in dim 5) |
| I4 | `i4GeometryW R` | XL | NO (finiteness of H₂, Hurewicz; ≥ 4 corner crossings DESIGN-OPEN) |
| I5 | `i5GeometryW R` | XL | NO |
Order: HA2a and HA1 first (self-contained), then HA2b, HA0; then I2.

## Truth checks (ARGUED, not compiled)
- Half placements, R1: model `D^k × D^(4−k) × [0,1)`; trace retracts onto `fY ∪ ({0} × D^(4−k) × [0,1))` strata-wise
  (review F1.3); the Lefschetz obstruction of review F1.2 disappears since the half-cocore is not a cycle rel `fY`.
- Mixed placements: the model handle is `D^k_+ × D^(5−k)`; `(D^k_+ × D^(5−k), D^k_+ × S^(4−k) ∪ {0} × D^(5−k))` with
  `0` on the face is a contractible CW pair, and the face slice is the 4-dimensional (k−1)-handle pair, so a
  face-preserving strong deformation retraction exists; cocore inside `V_s` as frozen.
- μ₁ regularity: see SPEC_R2 §R4. If the bound `sup smoothTransition' < 999/2` failed, HA1 would be false; it holds by a
  wide margin (smoothTransition' is bounded by a small constant), but this is not compiled.

---------------------------------------------------------------------------------------------------------------
# REVISION 2.1 (re-review REVIEW_R2.md, changes C1 and C2)

| Module | Receipt | Exit |
|---|---|---|
| `H1HandleTargetR21` (FROZEN, 186 lines) | `build/H1HandleTargetR21-001.json` | 0 |
| `H1HandleReduceR21` (133) | `build/H1HandleReduceR21-001.json` | 0 |
| `H1HandleAuditR21` | `build/H1HandleAuditR21-001.json` | 0: EXACT_TYPES, FROZEN_DEFINITIONS_AND_OPEN_STATUS, closure 59160 / 118 roots, axioms std3 |
No strikes; R2 files untouched.

- C1: `HandleModelR21 extends HandleModel` with `inv i`, `ContMDiffOn nativeModel 𝓘(ℝ, MS k)` on `chart i '' modelOpen`
  (includes points of `V`/`V'`), `inv ∘ chart = id` on `modelRegion`. HA1 restated as `handleNeatModelTargetR21` (same
  content; PROVED `handleNeatModelTargetR21_of_R2`, so it is no harder than the r2 HA1).
- C2: HA0 = HA0a `handleCollarTarget` (`CollarData`: relatively compact open `G ⊆ O` around the cores; frontier collar
  flow `fflow` with `ρ(fflow(w,s)) = ρ w + s`, strata-preserving, near the level; collars `bflow`/`tflow` of `V`/`V'`
  preserving `ρ`, injective, leaving the stratum) → HA0b `handleTubularTarget` (`TubeData`: model-region tubes with
  smooth inverses, extending the cores, face ↔ `V_s`, disjoint, in `G`, normal slices over the attaching arc inside
  `Fr X`) → HA0c `handleNormalFormTarget` (models with inverses in the normal form). PROVED:
  `handleModelExistsTargetR21_of_split`, `handleNeatTargetR2_attach_of_splitR21`.
- Q4 condition: `ComponentsMeetFrontier U s X`, side `minusSide n` (V' for n odd). It is a hypothesis of `i4GeometryR21`
  / `i4GeometryWR21` (PROVED weaker than the r2 I4: `i4GeometryR21_of_R2`) and, as `stagesMeetFrontier R`, of the I4
  reductions `improveTarget_three_of_R21`, `_of_WR21` (via the new generic `improveTarget_of_geometryIf`).
  `stagesMeetFrontier R` is NOT proved and NOT an H1 leaf of Freedman's; it is an assumption on `R` (ARGUED true when
  `V`, `V'` are connected and not contained in a deep tail). If the lead wants no assumption, use the r2 `i4GeometryR2`.
- Slope: the reviewer's `RevHHSlope.mu1_partials` is NOT on this LEAN_PATH (probe run 023: unknown module). It is
  recorded as the cited definition `muSlopeCited` (reviewer receipt `RevHHR2Checks-002.json`, exit 0); no statement
  here assumes it; HA1's statement is unchanged.
- Re-export: `improveTargets_of_splitR21` (I1 + HA0a + HA0b + HA0c + HA1r2.1 + HA2a + HA2b + weak I2, I3, I5 + weak
  r2.1 I4 + `stagesMeetFrontier R` ⇒ all five `improveTarget R k`).

## Leaves (r2.1 sizes)
| Leaf | Prop | Size | Weaker prover? |
|---|---|---|---|
| HA0a | `handleCollarTarget U` | L–XL (flows of a gradient-like field on a manifold with boundary; Mathlib flows are boundaryless) | partly |
| HA0b | `handleTubularTarget U` | XL (tubular neighbourhood of an embedded disk, face cases, boundary inverse) | no |
| HA0c | `handleNormalFormTarget U` | L–XL (straighten `Fr X` to the hyperboloid in the tube using the collar) | no |
| HA1 | `handleNeatModelTargetR21 U` | L (inverse supplied) | YES |
| HA2a | `modelRetractTarget` | M | YES |
| HA2b | `handleGlueTarget U` | L | YES |
| I2, I3, I4 (r2.1), I5 | weak geometry | L, XL, XL, XL | NO |
| — | `stagesMeetFrontier R` (assumption) | M if `V'` connected | YES given the connectivity |
Gate rule C3 (reviewer) applies unchanged.
