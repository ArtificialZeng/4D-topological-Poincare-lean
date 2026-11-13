# SPEC — §10 H1: the one-handle neat-frontier sub-leaf and the I2–I5 sub-statements

LEAD-CL-H1-HANDLE, 2026-11-13. Design and statement freeze (review requirement R2 of
`lead_review_h1/REVIEW.md`). The original theorem is INCOMPLETE. Nothing in this packet proves that a
handle move, or any of the improvements 2–5, exists.

Sources. `F:n` = line n of `freedman1982.txt`. That file was NOT readable in this run (searched; not found
in the readable trees). The page/line references and paraphrases below are those of the frozen
`lead_h1_exchanges/SPEC.md` §1, which the reviewer checked against the text (REVIEW Q1). Every statement about
what Freedman does that goes beyond those paraphrases is marked ARGUED and is my reading, not a quotation.

## 1. The handle operations of I2–I5 and the one common sub-statement

| Imp. | Freedman | Operation (as paraphrased in the frozen SPEC) | Kind used here |
|---|---|---|---|
| I2 | pp. 440–441, F:3476–3500 | π0(V_n)→π0(W_n), π0(V'_n)→π0(W_n) isomorphisms; "back-and-forth 1-handle exchanges along r_1(γ) ⊂ V_{n−1}"; "handle pairs in (W,V) of index 1" | ATTACH 1-handles; half-handles along `V` (core arc in `V_{n−1}`) and along `V'`, also interior ones |
| I3 | p. 441, F:3501–3509 | π1(W_n,V_n) = 0 = π1(W_n,V'_n); 2-handle exchanges along sub-disks of the homotopy Δ; finitely many by compactness of Fr W_n | ATTACH interior 2-handles |
| I4 | pp. 441–442, F:3514–3529 | H2(W_n, ∂⁻W_n; ℤ) = 0, ∂⁻ = Fr ∪ V'_n (n odd), Fr ∪ V_n (n even), "by subtracting finitely many 2-handles" | SUBTRACT 2-handles (any stratum); incidence with V' DESIGN-OPEN (§4.3) |
| I5 | p. 442, F:3530–3536 | π1 of each component of Fr W_n = 0, "trading 2-handles in int(W) attached in Fr(W_n)"; "This will not affect the first four improvements" | ATTACH interior 2-handles, then SUBTRACT interior 2-handles |

The ONE common sub-statement (`handleNeatTarget U mode`, module `H1HandleTarget`): for a neat closed tail
`X = {c ≤ ρ}` (`N : NeatFrontier U X`), a finite batch of PAIRWISE DISJOINT k-handle sites (k = 1, 2) and ANY
open set `O` containing their cores, there is a new closed tail `Y` with a new `NeatFrontier` (a new defining
function), `Y \ O = X \ O`, and the homotopy type of the handle move. The band enters through `O ⊆ band R a b`
(proved: then `Y \ band = X \ band`, `H1HandleReduce.run_batch`). Subtraction is attachment to the closed
complement (§3, PROVED reduction), so the only open handle leaf is `handleNeatTarget U .attach`.

## 2. Frozen definitions (module `H1HandleTarget`, official build `build/H1HandleTarget-001.json`, exit 0)

`HandleSite X N mode` (the explicit hypotheses):
- `k ∈ {1,2}`; `stratum ∈ {interior, bottom, top}`; `stratumSet`: interior = complement of
  `range bottom ∪ range top` (the interior of `W U`, away from the bottom AND from the cap), bottom = `V`,
  top = `V'`.
- smooth embedded attaching data: `core : ℝ^k → W U`, `ContMDiff 𝓘(ℝ,ℝ^k) nativeModel ∞`, injective on the
  closed unit disk, immersion (`mfderiv` injective) at every point of the closed disk; the closed disk lies in
  the stratum.
- attaching sphere `core '' sphere 0 1 ⊆ frontier X`; open core in `Xᶜ` (attach) / `interior X` (subtract).
- transversality, measured with `N.ρ`: `0 < fderiv ℝ (N.ρ ∘ core) x x` (attach), `< 0` (subtract), at
  every `x` of the unit sphere (the radial derivative; for a half-handle this is transversality inside the
  stratum, where `N.bottom_regular` / `N.top_regular` apply).
- FRAMING is NOT a hypothesis: it is chosen by the prover of the leaf (existential). None of the five
  invariants (π0, relative π1, relative H2, π1 of the frontier) depends on the framing of a 1- or 2-handle,
  and Freedman never fixes one. A consumer therefore needs none. (If H2 later needs a specific framing, add a
  framing field to `HandleSite` and quantify it universally; the reductions below are unaffected.)

`HandleResult X N mode S O` (the conclusion): `tail`, `closed`, `neat : NeatFrontier U tail`,
`outside : tail \ O = X \ O`, `nested` (`X ⊆ tail` / `tail ⊆ X`), `core_done` (each core ⊆ `interior tail` /
disjoint from `tail`), and, with `trace` = `tail \ interior X` (attach) / `X \ interior tail` (subtract):
- `cocore i`: a topologically embedded closed disk of dimension `5 − k` (interior handle) or `4 − k`
  (half-handle, inside the stratum), boundary sphere in `frontier tail`, interior in `trace \ frontier tail`,
  inside the support `O`;
- `retract_core : StratRetract (trace) (frontier X ∪ ⋃ cores)` and
  `retract_cocore : StratRetract (trace) (frontier tail ∪ ⋃ cocores)`, where `StratRetract T S` is a strong
  deformation retraction of `T` onto `S` that keeps points of `V` in `V` and points of `V'` in `V'`.

Why these two retractions (ARGUED): they are the whole homotopy content of a handle move.
`tail = X ∪ trace`, `X ∩ trace = frontier X` (attach) gives `tail ≃ X ∪ cores` rel `X`, strata-wise (π0, π1 for
I2, I3); `X = tail ∪ trace` (subtract) gives `X ≃ tail ∪ cocores` rel `tail` (H2 for I4); and
`frontier X ∪ cores ≃ trace ≃ frontier tail ∪ cocores` is surgery on the frontier (π1 of the frontier, I5).
Without them a "result" could be any neat set agreeing with `X` outside `O`, and no invariant could be read off.

`handleNeatTarget U mode` — FROZEN, OPEN. `∀ X N j (S : Fin j → HandleSite X N mode)`, pairwise disjoint
cores, `∀ O` open containing the cores, `Nonempty (HandleResult X N mode S O)`.
Batches rather than single handles: sequential single moves would need the transversality of a later site
with respect to the NEW defining function, which differs from `N.ρ` near earlier handles; Freedman attaches
the finitely many handles of one improvement at once (F:3507–3509, F:3535).

## 3. Proved reductions (module `H1HandleReduce`)

- `negNeat`: `{ρ ≤ c}` is neat with `(−ρ, −c)`; with `neatLevelTarget_holds`:
  `interior X = {c < ρ}`, `closure Xᶜ = {ρ ≤ c}`, `frontier X = {ρ = c}`.
- `handleNeatTarget_subtract_of_attach`: subtracting a batch from `X` = attaching it to `closure Xᶜ`.
- `run_batch`, `run_trade`: a program with support in `B` yields a closed neat tail equal to `X` outside `B`.
- `improveTarget_of_geometry`: `improvementGeometry R k prog` + "the program runs" ⇒ `improveTarget R k`
  (selection `sel n = n + 2d`, floors `lo (sel n) − d`, parity preserved).
- `improveTarget_one_of` … `improveTarget_four_of`: `handleNeatTarget U .attach` + `iℓGeometry R` ⇒
  `improveTarget R (ℓ−1)` for ℓ = 2, 3, 4, 5.

## 4. The I2–I5 sub-statements

All four are instances of `improvementGeometry R k prog`: ∃ margin `d`, ∀ `m n` (n > 0), ∀ closed neat `X`
with `InvUpTo k n X`, `X ⊆ {f > level (m+d)}`, `{f ≥ level h} ⊆ X`: ∃ `b ≥ h` such that the program, run in
`band R m b`, ends (for EVERY result of every batch) at a tail with `InvUpTo (k+1) n`. The margin `d` is
Freedman's "one level shallower" (arcs in `V_{n−1}`, y1–y4 = `R.control`). The input is stage-free (cf.
REVIEW Q1-a); `R` (with `R.control`, `R.bottom_deformation`, `R.top_deformation`) is available to the prover.

| Leaf | Program | Status | DESIGN-OPEN inside |
|---|---|---|---|
| `i2Geometry` | one batch, attach, k = 1, any stratum | FROZEN, OPEN | none at statement level; internal: choice of arcs r_1(γ) ⊂ V_{n−1}, finiteness from compact frontier |
| `i3Geometry` | one batch, attach, interior, k = 2 | FROZEN, OPEN | I3b: making Δ embedded and transverse to Fr W_n in dimension 5; whether the pieces of Δ outside W_n are disks (they are planar surfaces in general; ARGUED: an extra argument is needed) |
| `i4Geometry` | one batch, subtract, k = 2, any stratum | CANDIDATE, DESIGN-OPEN | §4.3 (incidence with V'); I4a: H2(W_n,∂⁻) finitely generated (no excision / long exact sequence supplier for `integralRelativeHomology` found); I4b: Hurewicz + embedding of the generators |
| `i5Geometry` | attach batch (interior, k = 2), then a subtract batch chosen after the result | FROZEN, OPEN | I5b: each generator of π1(Fr) bounds an embedded disk on one side (y3); I5d: "does not affect the first four" (F:3532, asserted by Freedman without proof) |

### 4.3 The I4 incidence question (unchanged from `lead_h1_exchanges` SPEC §5, now precise)
A `HandleSite` has its attaching sphere in `frontier X`. A 2-handle of the relative handle structure of
`(W_n, Fr ∪ V'_n)` may have its attaching circle in `V'_n` (inside `X`, away from the frontier); removing it
cuts `S¹ × D³` out of `V'_n`. That move is NOT a `HandleSite` of any stratum. If Freedman's I4 needs it,
`i4Geometry` as frozen may be unprovable, and a fourth site kind must be added:
"relative site": `core : ℝ² → W U`, closed disk in `X`, `core '' sphere ⊆ V' ∩ (X \ frontier X)`, open core in
`interior X` ∩ interior stratum, transverse to `V'`. Its `HandleResult` changes `X ∩ V'`. I did not freeze it,
because the text was not available to me to decide. `i4Geometry` is therefore a CANDIDATE.

## 5. What is not frozen / not done
- No consumer (H2) design was available; the review asks to design the handle leaf "together with H2". The
  frozen record carries the cores, cocores and retractions; whether H2 needs them in `H1Output` is open.
- No `HandleSite` is constructed (no inhabitant of the hypotheses); the sanity checks are the empty batch
  (proved) and conditional rejections (§ REPORT).
