# REVIEW — LEAD-CL-REVIEW-H1-HANDLE: the frozen H1 handle sub-leaf and the I2–I5 geometry statements

Reviewer: Claude (Opus 5.5), independent; 2026-11-13. Reviewed package: `research/git_claude/lead_h1_handle_leaf`
(`be2972f3d`), mainly `source/H1HandleTarget.lean` (cited as `T:line`), `SPEC.md`, `REPORT.md`.
Freedman's text: `freedman1982.txt` (cited as `F:line`). I read it for this review. The author could not.
Labels: **COMPILED** means checked by Lean 4.35.0 in `source/RevHHChecks.lean`
(`build/RevHHChecks-003.json`, exit 0; axioms only `propext`, `Classical.choice`, `Quot.sound`, probe run 005).
**ARGUED** means a mathematical argument written here and not checked by Lean.

## Verdicts

| Q | Subject | Verdict |
|---|---|---|
| 1 | `handleNeatTarget` true as stated? | **BLOCKER.** Interior placement: PASS (ARGUED). Half-handle placements (along `V` and along `V'`), both modes: `retract_cocore` cannot hold, because the frozen cocore is a (4−k)-disk *inside the stratum* (F1). So the leaf is false as soon as one half-handle site exists. No COMPILED counterexample (F1.4). |
| 2 | `iℓGeometry` faithful and sufficient? | **MAJOR.** The reductions are sound (they are compiled implications). i2 is faithful: PASS_WITH_SCOPE. i5: PASS_WITH_SCOPE. i3 is too narrow (F3). i4 is too narrow (Q3). Because of F1 the geometry leaves can be discharged VACUOUSLY (F2, COMPILED). |
| 3 | I4: may the subtracted 2-handles attach along `V'`? | **MAJOR.** Yes. The text allows it (F:3510–3515 against F:3531–3532), so `i4Geometry` is too narrow. The fix needs MIXED sites (attaching circle in `Fr ∪ V'`, crossing the corner), not only the "relative site" of SPEC §4.3. |
| 4 | Is the HA1/HA2 split precise enough for a Codex worker? | **MAJOR.** No. "HA2 for the `Y` of HA1" has no type: an arbitrary `Y` that meets HA1 does not admit the retractions. Freeze list in F5. |
| **Overall** | | **BLOCKER.** Correct `HandleResult` for half-handles (R1), then re-freeze. The proved reductions survive with small edits. HA, I3 and I4 must not be assigned before R1–R4. |

## F1 (Q1). Truth of `handleNeatTarget`

**F1.0 Setting (COMPILED by probe, not evidence).** `W U = CappedCylinder U = {(p,t) | t < 1 ∨ p ∈ U}`.
`bottom p = (p,0)`, `top u = (u,1)`, and `nativeModel` is `Euclidean4 × half-space(1)`. `W U` is a 5-manifold
whose boundary is the disjoint union `V ⊔ V'`. It has no corners.

**F1.1 Interior placement: PASS (ARGUED).** Take a smooth, embedded, transverse core whose closed disk lies in the
open interior stratum. A tubular neighbourhood gives the standard handle `D^k × D^{5−k}` inside `O` and away from
`V ∪ V'`. Attach it and smooth the corners, for example with `ρ' = ρ + bump`, as the author suggests.
- `trace = Y \ int X` is `frontier X` together with an elementary cobordism inside `O`. This cobordism is
  pinched to zero thickness at the edge of the modification.
- The trace strongly deformation retracts onto `fX ∪ core` and onto `fY ∪ {0}×D^{5−k}`. The second retraction is
  the dual handle.
- No point of `V` or `V'` moves, so both retractions are strata-preserving.
- The field checks hold (T:146–155):
  - `fX ∪ cores ⊆ trace`, because the open core lies in `Xᶜ` (T:93).
  - `fY ⊆ trace`, because `int X ⊆ int Y`.
  - `trace \ O = fX \ O`.

Batches: the closed cores are compact and pairwise disjoint, so disjoint tubular neighbourhoods exist. A support
`O` that is open and contains the cores is enough. Framing is existential, which agrees with the lead decision.

**F1.2 Half-handle placements: FALSE (ARGUED).** `cocoreDim .bottom k = .top k = 4 − k` (T:63–66), and the
cocore must lie in the stratum (T:140). Both facts are COMPILED as C3 and C4.

*Standard model.* Use `ℝ⁴ × [0,∞)` with `V = {t = 0}`, and write `Q = D^{4−k} × [0,1]`.
- The half-handle is `H = D^k × Q`.
- It is attached along `A = S^{k−1} × Q ⊆ fX`.
- Its new frontier part is `D^k × Q₊`, where `Q₊ = S^{3−k}×[0,1] ∪ D^{4−k}×{1}`.
- The in-stratum cocore is `C = {0} × D^{4−k} × {0}`. Its boundary lies in `{0} × Q₊ ⊆ fY`.

Put `S = fY ∪ C` and let `Σ = C ∪ {0}×Q₊`, a (4−k)-sphere.
- Σ ≠ 0 in `H_{4−k}(S)`. It maps to the generator of `H_{4−k}(S, fY) ≅ H_{4−k}(C, ∂C) = ℤ`. The pair is good
  because `∂C` has a collar in `C`.
- `Σ = ∂({0} × Q)` with `{0} × Q ⊆ H ⊆ trace`, so Σ = 0 in `H_{4−k}(trace)`.

A retraction `r : trace → S` gives `r ∘ i = id`, so `i_*` is injective. That is a contradiction. So
`retract_cocore` (T:154) fails for the standard `Y` and every in-stratum cocore. This holds for k = 1 and k = 2,
along `V` and along `V'`, in attach mode and, through the proved subtract⇐attach reduction, in subtract mode.

*Any `Y` (ARGUED, sketch).* Let `T` be the trace. `retract_cocore` gives `H_*(T, S) = 0`, so
`H_*(T, fY) ≅ H_*(S, fY) ≅ ℤ` in degree `4−k`. On the other hand, the strata-preserving `retract_core` restricts
to `T ∩ V`, so `fX ∪ (T∩V) ↪ T` is a homotopy equivalence. Lefschetz duality for the compact part of the trace
(excise the region where `T = fX = fY`) then gives `H_*(T, fY) ≅ H^{5−*}(T, fX ∪ T_V) = 0`. The two computations
contradict each other. So no choice of `Y` and cocore helps the prover.

The geometric reason: the dual of a half-handle `D^k × Q` is the (5−k)-dimensional HALF-disk `{0} × Q`. Its face
`{0} × Q₀` lies in the stratum and its curved boundary lies in `fY`. The in-stratum (4−k)-disk is only the dual of
the 4-dimensional handle inside `V`.

**F1.3 What is right for half-handles (ARGUED).**
- `retract_core` holds and is strata-preserving. In the model, contract `Q` linearly to a point of `Q₀`; this
  keeps `t = 0` fixed.
- The trace retracts onto `fY ∪ Ĉ`, where `Ĉ = {0} × Q` is the half-cocore. The retraction can be made
  strata-preserving because it restricts on `V` to the 4-dimensional dual-handle retraction.

**F1.4 Why there is no COMPILED counterexample.** A counterexample needs:
- a constructed `HandleSite`, that is, a smooth immersed disk into `W U` through the capped charts;
- singular homology of subspaces of `W U`.

Neither is available in this environment, and the author did not construct a site either (SPEC §5). I compiled
the inputs that are cheap:
- C6 and C7: neat tails exist, namely `univ` and `∅` with constant defining functions.
- C1 and C2: the consequence for the DAG (F2).

## F2. Consequence for the DAG: vacuous geometry (COMPILED)

`afterBatch_of_isEmpty` (C1): `AfterBatch mode allowed B X N Q` holds for EVERY goal `Q` once the chosen batch has
no `HandleResult` (T:182 quantifies over all results). `not_handleNeatTarget_of_isEmpty` (C2): such a batch
refutes `handleNeatTarget`.

Under F1 the following are both true (ARGUED):
- `i2Geometry` (and `i4Geometry`, whose allowed predicate admits any stratum, T:210; C5 is COMPILED) can be
  "proved" by choosing a batch that contains one half-handle.
- `handleNeatTarget U .attach` is unprovable.

The DAG would then show two closed leaves and one false leaf. R1 removes this.

## F3 (Q2). Faithfulness of `iℓGeometry`, with page and line

| Leaf | Freedman | Frozen program | Verdict |
|---|---|---|---|
| i2 (T:197) | pp. 440–441, F:3476–3500. The arc `r₁(γ) ⊂ V_{n−1}` (F:3479). "handle pairs lying in (W,V) of index = 1 and dimension = (5,4)" (F:3495–3496). "Similarly for V′n" (F:3483–3484). One exchange per arc suffices (F:3497). | one attach batch, k = 1, any stratum | PASS_WITH_SCOPE. (5,4) pairs are exactly bottom/top half-handles. Usable only after R1. |
| i3 (T:202) | p. 441, F:3501–3509. A "back and forth" argument (F:3502). Δ is the homotopy of `(γ,∂)` in `(W_n,V_n)` to `(γ′,∂) ⊂ (V_{n−1},V_n)` (F:3504–3505). Exchanges along ALL sub-disks bounded by `(Δ∩Fr) ∪ ∂Δ` (F:3506). | one attach batch, interior, k = 2 | **MAJOR.** See (a) and (b) below. |
| i4 (T:209) | pp. 441–442, F:3510–3529 | one subtract batch, k = 2, sites attached in `Fr` | **MAJOR.** See Q3. |
| i5 (T:215) | p. 442, F:3530–3536. "back and forth trading of 5-dimensional 2-handles in interior (W) and with attaching region in Fr(Wn)" (F:3531–3532). Diagram 10.3 is captioned a "Back and forth" 2-handle trade (F:3537). | attach batch (interior, k = 2), then a subtract batch | PASS_WITH_SCOPE. Matches the text's interior/`Fr` restriction. One attach batch plus one subtract batch is the author's reading of "trade". Allowing a finite sequence (R3) costs nothing. |

Why i3 is MAJOR:
- (a) `γ′ ⊂ V_{n−1}` leaves `V_n`, so the regions of Δ outside `W_n` meet `V` along arcs of `γ′`. They are not
  disks attached in `Fr` and away from `V`. They need either mixed 2-sites (boundary partly in `Fr`, partly in
  `V`) or a preceding batch of (5,4) 1-handle pairs along `γ′ \ V_n`.
- (b) The outside regions are planar surfaces in general (SPEC's I3b). "Back and forth" means alternating subtract
  batches (inner regions inside `W_n`) and attach batches, to a depth equal to the nesting. A single interior
  attach batch is not Freedman's construction, and nobody has argued that it suffices.

Sufficiency (COMPILED by the author, re-imported in probe 001): `improveTarget_one_of` … `four_of` and
`improveTargets_of_handle`. Non-vacuity:
- neat inputs exist (C6 and C7, COMPILED);
- the `∀ Res` form (T:182) is robust: no result can be chosen to cheat;
- but it is vacuous for batches without a result (F2).

No inhabitant of `HandleSite`, and no input that satisfies `InvUpTo k n` together with the level bounds, is
compiled by anyone.

## Q3. I4 incidence, decided from the text

The text defines `∂⁻W_n = Fr(W_n) ∪ V′_n` (F:3510, n odd). It then kills `H₂(W_n, ∂⁻W_n)` "by subtracting
2-handles representing a generating set" (F:3515). These are 2-handles of the pair `(W_n, ∂⁻W_n)`, so their
attaching circles lie in `∂⁻W_n`. That set includes `V′_n`, and a circle can cross the corner `Fr ∩ V′`.

In I5, by contrast, Freedman explicitly restricts to "attaching region in Fr(Wn)" (F:3531–3532). He imposes no such
restriction in I4.

A generator's boundary loop in `V′_n` need not be homotopic in `∂⁻` into `Fr` (ARGUED: `π₁(V′_n)` is not generated
by frontier loops in general). So `i4Geometry`, whose sites have their attaching sphere in `frontier X` (T:92), is
**too narrow**. It may be unprovable.

The SPEC §4.3 "relative site" (circle inside `V′ \ Fr`) is also not enough. The general site is a 2-disk in `X`
whose boundary circle lies in `Fr X ∪ (X ∩ V′)`, is transverse to the corner, and whose open core lies in
`int X \ (V ∪ V′)`. Subtracting it changes `X ∩ V′`. For n even the same holds with `V` in place of `V′`.

## F5 (Q4). The HA1/HA2 split

As written in REPORT:59–60, HA1 ("∃ neat `Y`, `Y\O = X\O`, `X ⊆ Y`, cores ⊆ int `Y`") does not determine `Y` up to
anything. A blob-shaped `Y` satisfies HA1 and admits neither retraction. So "HA2 for the `Y` of HA1" is not a
statement.

Freeze, in this order:
1. R1: the corrected `HandleResult` (half-cocores).
2. A `HandleModel` structure. For each site it gives a smooth embedding `φᵢ` of the explicit model (interior:
   `closedBall` in `ℝ^k × ℝ^{5−k}`; half-handle: the same with a `[0,1)` factor whose face goes to the stratum). It
   satisfies:
   - `φᵢ(x,0) = core x`;
   - the images are pairwise disjoint and contained in `O`;
   - a normal form of `X` in the chart, `φᵢ⁻¹(X) = {model condition}`.

   Its existence (HA0: a tubular neighbourhood plus a collar of `fX` in the capped charts) is a separate leaf.
   Mathlib has no tubular neighbourhood theorem, so the "L" estimate for HA1 is optimistic (ARGUED).
3. HA1 = HA0 + "`Y` is in normal form": `Y` equals `X` outside `⋃ φᵢ(model)`, and `φᵢ⁻¹(Y)` is a FIXED explicit
   model set (for example, defined by one explicit smooth function μ), with a `NeatFrontier`.
4. HA2a: Euclidean lemmas. The model trace strongly deformation retracts onto (model `fX` ∪ core) and onto
   (model `fY` ∪ half/full cocore), strata-preserving, rel the edge of the model.
5. HA2b: gluing through `φᵢ` with the identity on `fX` outside. This includes continuity at the pinch locus where
   the trace has zero thickness.

Once items 1–3 are frozen, HA2a and HA2b are worker-sized (L each). HA0 is the real XL item.

## Required changes

| # | When | Change |
|---|---|---|
| R1 | Before any HA work (BLOCKER) | Replace the half-handle cocore. Either make it a (5−k)-dimensional half-disk whose flat face lies in the stratum and whose curved boundary lies in `fY`, or remove half-handle cocores from the target set of `retract_cocore`. The in-stratum (4−k)-disk may stay as extra data, but not in the retraction target. Re-check `Cocore.transfer` and `handleNeatTarget_subtract_of_attach` (H1HandleReduce:105, 199–221). |
| R2 | Before assigning I4 | Add mixed/relative site kinds: attaching circle in `Fr X ∪ (X ∩ V′)` (n odd; `V` for n even), transverse to the corner. Re-state `i4Geometry`. |
| R3 | Before assigning I3/I5 | Replace the single-batch programs by finite sequences of batches, each chosen after the previous result. The nested `AfterBatch` pattern of `i5Geometry` already shows how. Allow k = 1 bottom/top batches (or mixed 2-sites along `V`) in I3. |
| R4 | Before assigning HA | Freeze `HandleModel`, the HA0/HA1/HA2a/HA2b split (F5) and the model sets. |
| R5 | Check | After R1, re-run the author's audit. Confirm that no `iℓGeometry` can be discharged through an empty-result batch (F2). |
