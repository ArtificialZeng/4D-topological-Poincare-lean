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
