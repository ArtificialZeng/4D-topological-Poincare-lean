# REVIEW: LEAD-CL-REVIEW-H1, frozen §10 H1 targets (`lead_h1_exchanges`, commit 143a28da6)

Reviewer: Claude (Opus 5.5), 2026-11-13. I review this package and do not repair it. The original theorem is INCOMPLETE.
Labels: **COMPILED** means checked by Lean 4.35.0 in this directory's official build `RevH1Checks` (receipt
`build/RevH1Checks-002.json`, exit 0, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `sorry`).
**ARGUED** means reasoned by hand and not checked by Lean.
File references: `T:` is `source/H1Target.lean`, `NP:` is `H1NeatPiece.lean`, `TH:` is `H1Thinning.lean`, `AS:` is
`H1Assembly.lean`, `C:` is my `source/RevH1Checks.lean`, and `F:` is a line of `freedman1982.txt`.

## Verdict table

| # | Question | Verdict |
|---|---|---|
| 1 | Are the five `improveTarget R k` faithful to Freedman? Are they too strong, too weak, or trivially true or false? | **PASS_WITH_SCOPE** |
| 2 | Is `neatLevelTarget` true, including the bottom and top strata? | **PASS** (true. Bottom and top strata COMPILED; interior stratum ARGUED) |
| 3 | Is `H1Output R` what H2 and H6 T2 consume, and does band provenance tie the tails to the same `R`? | **PASS_WITH_SCOPE** |
| 4 | Is protection without a handle-level exchange a legitimate H1 interface? | **PASS_WITH_SCOPE** |
| **Overall** | | **PASS_WITH_SCOPE**. There is no BLOCKER and no MAJOR. Required changes R1–R5 are below. |

The strongest new fact is this. **COMPILED** `C:164 improveTarget_of_h1Target`: `H1Target R → ∀ k ≤ 4, improveTarget R k`.
The author proved `AS:88`/`NP:55` (leaves ⇒ `H1Target`). So, given `neatLevelTarget U` (true, Q2), the following holds:
**`H1Target R ↔ ∀ k < 5, improveTarget R k`**. The decomposition is therefore exact. No leaf is stronger than H1 itself, so no unusual
stage can make a leaf false. This removes the risk the author raised in REPORT.md item 2.

## Q1: the five improvements (PASS_WITH_SCOPE)

**Page and line references (ARGUED, checked against the text).** The references are correct:
- F:3462–3473: progressive improvements, "use up neighborhoods", "indexing the indexes … We will not do this".
- F:3474: improvement 1. F:3476: improvement 2. F:3501: improvement 3. F:3510: the asymmetry. F:3514: improvement 4.
- F:3530–3536: improvement 5, "will not affect the first four".
- F:3560: "first five improvements" as the starting point.

**Faithfulness of `Inv1`–`Inv5` (T:70–99) (ARGUED).**
- They are literally the `ImprovedEnds` fields (the author proved this as `AS:24`, `AS:62`).
- Each matches one of Freedman's conditions on a single tail:
  - π0 is read through `Joined`. This is correct because a neat tail is a manifold with corners, so it is locally path-connected.
  - `RelativePi1Zero` is π1(W_n, V_n) = 0 at every basepoint.
  - H2(W_n, Fr ∪ V'_n) is used for odd n, with V' = `range top` (F:3510: ∂⁻W_n = Fr(W_n) ∪ V'_n for n odd).
  - π1 of the frontier is trivial on each component.
- The parity convention is the same one the consumer `Blueprint.homology_basis` uses (Section10Geometry.lean:173–176).
- Freedman's y1–y4 "still hold" (F:3471–3473) is not a leaf. **COMPILED** by the author: `H1Band.lean:126 control`.

**Too strong? No.**
- **COMPILED** `C:164`: every leaf follows from `H1Target R`. So each leaf is true exactly when H1 is (given Q2).
- Each leaf requires the new tails to re-establish all earlier invariants. That is where Freedman's unproved claim "This will not
  affect the first four improvements" (F:3532) now sits. This is correct placement, not overreach.

**Too weak or trivially true? No (ARGUED).**
- A leaf's output must be closed and neat, must equal a deep original superlevel set outside a band, and must satisfy
  `InvUpTo (k+1)` at every positive index.
- No choice of `sel`, `a` or `b` avoids that work.

**Finding Q1-a (INFO, COMPILED).** The input stage is bookkeeping only.
- `C:108 ofSandwich` and `C:136 improveTarget_of_stageFree` show this: any closed neat sets sandwiched as
  `{f ≥ level b} ⊆ A ⊆ {f > level (lo n)}` with `InvUpTo (k+1)` give the leaf. This holds with `sel = id`, whatever `T.tail` is.
  The `Cumulative k` hypothesis is therefore permission to use earlier work, not something the statement enforces.
- "Nothing gained will later be given up" is enforced only because the leaf output must carry all k+1 invariants. That is
  sufficient, since every invariant is a property of a single tail.

**Finding Q1-b (MINOR, doc; the subsequence correction).**
- `sel` is in Freedman's text (F:3465–3467), so it is not an author correction of Freedman.
- The justification in SPEC §4 and REPORT item 2 is wrong: "the first tail has no predecessor to contain its exchanges".
  - **COMPILED**: `C:164` proves every leaf from `H1Target` with `sel = id` and `a = T.provenance.lo`.
  - **ARGUED**: there is room below tail 1, because `tail 0 = univ` and `lo 1 ≥ 1` (`H1Band.lean:58 le_lo`).
- `sel` is harmless extra freedom.

**Parity correction: genuine (COMPILED by the author).**
- Inv4 depends on `n % 2` (T:88–91).
- `thin` reindexes through `idx`, which preserves parity (`TH:80 idx_parity`). `thin_cumulative` (`TH:120`) needs exactly that.
- A reindexing that does not preserve parity would put ∂⁻ on the wrong side.

**Scope.**
- The truth of I2–I5 is Freedman's argument and is unverified.
- I3–I5 are XL leaves whose internal sub-leaves are DESIGN-OPEN (PROOF_DAG.md). They are not ready to assign.

## Q2: `neatLevelTarget` (PASS: true)

Setting: `W U = CappedCylinder U = {(p,t) | t < 1 ∨ p ∈ U} ⊆ P × [0,1]`, modelled on `Euclidean4 × half-space(1)`.
It has three strata: t = 0 (`range bottom`, all of P), t = 1 (`range top`, U), and 0 < t < 1. There are no corners.
This was checked by `#print` in probe runs 002–003.

**Bottom and top strata (COMPILED).** `C:43 bottom_mem_frontier` and `C:57 top_mem_frontier`.
- If `ρ(bottom p) = c`, then `bottom p ∈ frontier A`. The proof assumes `bottom p ∈ interior A`.
- Then `q ↦ ρ(bottom q)` has a local minimum at p. By `C:19 mfderiv_eq_zero_of_isLocalMin`, which holds on any manifold modelled
  on `Euclidean4`, p is then critical. That contradicts `bottom_regular`.
- So the boundary regularity field does give a descending direction inside `W U`: it runs along the boundary stratum itself,
  because `bottom q ∈ W U` for every q. The top case is the same.
- The interior regularity field `regular` is not needed at boundary points. A function whose only nonzero derivative there is
  normal (for example ρ = t with c = 0) is excluded by `bottom_regular`, as it should be.

**Interior stratum (ARGUED).**
- At a point with 0 < t < 1, a chart sends x to the interior of the model half-space (invariance of domain). There `mfderiv`
  equals the ordinary `fderiv` of ρ in the chart.
- A nonzero derivative means x is not a local minimum, so points with ρ < c accumulate at x.
- Size M, with no Freedman content. The PROOF_DAG description of N1/N2 is accurate.

No counterexample exists. The easy inclusion is **COMPILED** by the author (`NP:32`).

## Q3: `H1Output` for consumers (PASS_WITH_SCOPE)

**H6 T2 (COMPILED by the author).** `AS:110 H1Output.cofinal` is `ImprovedEnds.cofinal`, unchanged. PASS.

**H2.**
- The R3 skeleton's `H2TargetR3 R D E` (Section10SkeletonTargetR3.lean:41) takes an arbitrary `E : ImprovedEndsR2 R` and the
  free relation `D.protected_exchanges` (line 22). `protectedExchanges R E := ∃ O, O.ends = E` (T:162) is a Prop.
  - A consumer that needs `provenance` or `neat` must therefore extract `O` by choice and transport along `O.ends = E`. This works.
  - But a revised H2 should take `O : H1Output R` directly (R1).
- I could not find `BlueprintR4` or `ChunkProvenanceR4` anywhere in the readable trees (grep over `*.lean`/`*.md`). Fit with the
  R4 definitions is therefore **UNVERIFIED**.
- Against what the R4 triad needs (ARGUED):
  - Disjoint frontiers follow from `nested`.
  - `NeatFrontier` on both ends of a chunk gives a neat corner where Fr W_n meets V and V'. This is enough for a compact smooth
    triad with sides. The chunk is `{ρ_n ≥ c_n} ∩ {ρ_{n+1} ≤ c_{n+1}}`.
  - `AS:116 chunk_between` (COMPILED by the author) places the chunk between `level (lo m)` and `level (hi n)`.

**Same `R`, not a conclusion in disguise (COMPILED).** `C:72 outside_iff`:
- Under `lo < s < hi`, `BandProvenance.outside` holds exactly when `T n ⊆ {f > level lo} ∧ {f ≥ level hi} ⊆ T n`.
- So `src` is decorative, and provenance is exactly a sandwich between two levels of `R.function` of the same `R`.
- It is a genuine tie to `R`: the constant and `univ` variants are refuted in `H1Sanity`, and the tails must move off along R's
  levels. It is not a hidden conclusion.
- But it is weak. ARGUED: any `ImprovedEnds R` acquires band provenance after a parity-preserving thinning, using
  `compact_complement` for the ceiling and `cofinal` for the floor.

**Finding Q3-a (MINOR, the claim in SPEC G2 is overstated).**
- Inside its band, a tail is arbitrary. So band provenance does not let H2 "read the chunks' handle structure from the Morse
  realization" `R.realization`.
- H2 must build its own relative Morse function on each chunk. This is what Freedman does: "a single 'level' (of some handle
  structure soon to be determined)" (F:3577–3579).
- If `ChunkProvenanceR4` asks for anything beyond the level sandwich (for example that the chunk's handles are R's critical
  points), H1 does not supply it.

## Q4: protection without a handle-level exchange (PASS_WITH_SCOPE)

**Legitimate as the H1 output interface (ARGUED).**
- No consumer reads exchange handles. The blueprint chooses a fresh handle structure on the chunks (see above), and H6 reads only
  `cofinal`.
- The exchange content is not hidden from the leaves. A prover of I2–I5 must still construct the new neat tails.
  - By Q1-a, the leaf cannot be met by bookkeeping. It requires `InvUpTo (k+1)` on actual sets.
  - The disjoint-band protection is a proved reindexing (`TH:101 thin`). It is not an assumption.

**Scope, not hidden.**
- The "one handle keeps a `NeatFrontier`" sub-leaf is exactly where the handle content lives. It is shared by I2c, I3c, I4c and
  I5c, and it is **not frozen**.
- The author says so plainly (SPEC §5, PROOF_DAG "Common DESIGN-OPEN sub-leaf", REPORT item 1).
- Until it is frozen, I2–I5 are monolithic XL leaves that cannot be assigned to a weaker prover. This is a planning limit, not
  a flaw in the frozen statements, which stay valid whatever handle interface is chosen later.
- The open question about how a handle meets V' in improvement 4 (SPEC §5) is real. ARGUED: in improvement 4 the subtracted
  2-handles are relative to ∂⁻ = Fr ∪ V'_n, so their attaching regions may meet V'_n.

## Required changes

| ID | Severity | Change |
|---|---|---|
| R1 | Integration | Set `RemainingGeometryR3.protected_exchanges := H1.protectedExchanges R` in the skeleton, or state the revised H2 over `O : H1Output R` (data) instead of `E` plus a Prop, so that `provenance` and `neat` are usable without choice-and-cast. |
| R2 | Before assigning I2–I5 | Freeze the common "one handle keeps a `NeatFrontier`, unchanged outside a compact neighbourhood" sub-leaf, together with H2 (as the author recommends). |
| R3 | Doc | Correct the justification of `sel` in SPEC §4 and REPORT item 2. `sel` is Freedman's own (F:3465–3467) and is not needed (`C:164` uses `sel = id`). |
| R4 | Doc | Correct SPEC G2: band provenance is a level sandwich (`C:72`), not access to R's handle structure. H2 must not assume more. |
| R5 | Check | When `ChunkProvenanceR4` and the triad-with-sides H2 are published, check that they need only `chunk_between`, `nested` and the two `NeatFrontier`s. Otherwise H1Output needs a new field. |

Optionally adopt `C:136`/`C:164` as recorded facts: the leaves are exact (`H1Target ↔ ∀ k < 5, improveTarget`, given N).

## Evidence

- Official build: `build/RevH1Checks-002.json`, exit 0. Attempt `-001` failed (exit 1) because I made a cosmetic rename that broke
  the file. It is not evidence and was replaced by the probe-verified source.
- Probe runs 001–008 are in `dev/probe/runs`.
- Nothing outside `lead_review_h1` was modified.
