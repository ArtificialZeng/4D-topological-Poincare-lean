# Independent pre-proof review: `idealHoleETarget`, `idealHoleCTarget`, `idealHoleMTarget`, `idealStepThreeTarget` (2026-11-10)

Reviewer: a fresh-context independent agent (task `af99c9e28e563e8d2`), launched by the lead at commit `1c8e366d7`.
The reviewer did not read the lead's drafts or scratchpad. Part I is the lead's dispositions. Part II is the
reviewer's report, verbatim. The original theorem is INCOMPLETE. Nothing in this record is a proof of Step 3.

## Part I. Dispositions of the lead

| Finding | Disposition |
|---|---|
| Verdicts: PASS for all four targets; no BLOCKER, MAJOR or MINOR | ACCEPTED. `IdealStepThreeTarget.lean` stays frozen unchanged (hash `4674be04…0506`). The proofs of (E′) and of the conditional reduction may now be officially compiled. |
| NOTE 1 ((E′) needs less than the route says; the reviewer proved (E′) in scratch, 732 lines, without `pieceSmall_holds`, `branchWh_holds` or H3) | Recorded. The lead's own proof (`IdealHoleE.lean`, written before this report and without knowledge of the reviewer's proof) is the one officially compiled; it uses `face_small_branch` (`pieceSmall_holds`, `branchWh_holds`). The reviewer's proof is kept in `dev/review-scratch-step3/` as an independent second derivation of the same frozen type; it is not project evidence. No rewrite for economy now. |
| NOTE 2 ((C′): the canonical map of pairs exists; `frontier (qc '' holeSet) ⊆ qc '' (frontier holeSet ∪ disk)`; the level criterion for pairs gives the frozen conclusion) | Agreed; it confirms the plan of `SPEC.md` §10. The lead's proof of (C′) uses `A = frontier (qc '' holeSet)` and shows the disjointness directly (inside tori in an open set of singleton classes inside the hole; outside tori off the closed image). |
| NOTE 3 ((C′) can stay inside the open frame of `p`; thresholds for the taper beyond `lam₁`) | ADOPTED: all ratios of the charts stay below `(lam₁ + Λ₀) / 2`, with `Λ₀` the bound of H3 (frame margin, hatch clearance, `2`). |
| NOTE 4 ((M): the chart induced by a cone map needs an openness step) | ADOPTED for the plan of (M): closed star with continuous radius, a continuous injection of a compact space into a Hausdorff space, then the open star. |
| NOTE 5 (the consumer needs only the composite of (C′) and (M)) | Recorded. If (C′) or (M) has to change during its proof, the composite ("for every `qc`, a star-like chart of `qc '' holeSet e p` in `Xc`") is frozen instead of patching both. |
| NOTE 6 (doc comment accurate now that H3 is official) | No action. |

Scratch files of the reviewer (not project evidence) are copied to `dev/review-scratch-step3/` (sources as
`*.scratch.txt`, the runner, and the reviewer's logs) with the hashes of Part II.

## Part II. The reviewer's report (verbatim)

# Independent pre-proof review: (E′), (C′), (M) and Step 3 (`IdealStepThreeTarget.lean`)

All four targets pass, and (E′) is no longer only believed: I proved it in scratch against the exact frozen type. (C′) and (M) remain unproved; my support for them is mathematical argument plus a few compiled necessary conditions. The original theorem is INCOMPLETE; nothing here proves Step 3.

I was read-only on the repository, with scratch Lean only in `/private/tmp/claude-502/review-step3-targets/`. I did not open `dev/drafts/`, `dev/probe-runs/` or the lead's scratchpad. I did read one earlier reviewer scratch file (`dev/review-scratch-h1h2/ReviewSanity.lean.scratch.txt`) for lemma names.

**State change during the review.** HEAD went from `1c8e366d7` to `6937bcf97`.
- `source/IdealStepThreeTarget.lean` is unchanged: sha256 `4674be04…0506`, equal to `TARGET_FREEZE.sha256`; object `648e28e7…c3fe`, equal to receipt `-001`. Re-checked at the end.
- New during the review: official `quotientShrink_holds` (my (E′) proof uses it; receipt checked), SPEC §10, `REVIEW-H3-20261110.md`, official `idealHoleCone_holds`.
- I read SPEC §10 and the H3 record after forming my own arguments. The official H3 theorem is used only in my last two reduction files.

## Verdicts

| Target | Verdict |
|---|---|
| `idealHoleETarget` (E′) | **PASS.** True as stated: `ReviewE.idealHoleE_review : idealHoleETarget` compiles (exit 0; `propext`, `Classical.choice`, `Quot.sound`). It uses only officially compiled modules, and not `idealHoleConeTarget`. |
| `idealHoleCTarget` (C′) | **PASS.** Well-formed and adequate; I believe it true for all ratios close to 1. Not proved; argument only. |
| `idealHoleMTarget` (M) | **PASS.** Well-formed and adequate; I believe it true. Not proved; argument only. |
| `idealStepThreeTarget` | **PASS.** It is definitionally the hypothesis `hstar` of the assembly. It follows from (C′) and (M) given the official H3 and my scratch (E′) (compiled). Not proved. |

No BLOCKER, no MAJOR, no MINOR. Six NOTES.

## Findings

**NOTE 1 — (E′) needs less than the route says.**
- The smallness of the pieces meeting the hole follows by compactness from the definition of `𝒢_c` alone (`straddle_small`, about 50 lines). It needs neither `pieceSmall_holds` nor `branchWh_holds`.
- The depth condition `1.2·3^{-n₀} < δ_i` of SPEC §8 is not needed: a hair in a piece meeting the hole is small with that piece.
- (E′) does not depend on H3 or on the model decomposition.
- Fix: none required. My proof is 732 lines in three files and can be adopted with roles exchanged, as was done for `relLevelPair`.

**NOTE 2 — (C′): the non-saturated hole causes no problem.** Compiled, for ratios below the `Λ₀` of H3:
- `hole_pair_canonical`: the canonical `a : Xc → Xm` exists, `a '' (qc '' holeSet) = qm '' holeSet`, and `a ⁻¹' (qm '' holeSet) = qc '' holeSet`. The last is the necessary condition for a homeomorphism of pairs near `a`.
- `frontier_hole_image`: `qc '' holeSet` is closed, and its frontier lies in `qc '' (frontier (holeSet e p) ∪ disk)`. This needs no hypothesis on the design.
- `holeC_of_levelCharts`: `relLevelPair_holds` with `C = qc '' holeSet` and that set as `A` gives exactly the frozen conclusion. What remains for (C′) is the family of charted tori and nothing else.
- Fix: none. SPEC §10's choice `A = frontier C` also works, by the same disjointness argument.

**NOTE 3 — (C′) can stay inside the open frame of `p`.** If `(lam₁ + γ − 1)·4 < 2 − r₀`, the radial copies of every tube of depth ≥ 1 below `p` stay at model norm `< 2`, including the taper range beyond `lam₁`. So only the proved facts on `pathMap` (injective and open on the open tube) are needed. If also `(lam₁ + γ − 1)·gapHalfWidth e < δ` (hatch clearance), the copies beyond a face miss the disk. Argued, not compiled.

**NOTE 4 — (M): the induced chart needs an openness step.** `coneMapTarget` explicitly does not claim that the cone map is closed or a quotient map. The chart of `Xm` induced by a cone map must be shown to be an open embedding. Fix: restrict to a closed star with continuous radius (`isCompact_closedStar`), use "continuous injection of a compact space into a Hausdorff space", then `isOpen_openStar`.

**NOTE 5 — interface.** The consumer needs only the composite of (C′) and (M): for every `qc`, a star-like chart of `qc '' holeSet e p` in `Xc`. Compiled: `CM_of_C_M` and `stepThree_of_E_CM`. Fix: none now. If (C′) or (M) has to change during its proof, freeze this composite instead of patching both.

**NOTE 6 — doc comment.** "Step 3 … follows from them" also uses H3 (existence of both quotients at a common ratio), `idealCore_holds` and `starLikeSubtype_holds` clause 2. H3 is now official, so the sentence is accurate. Everything else in the doc comment matches the formal text.

## Answers

**(a) Shape and sufficiency.** Compiled:
```lean
theorem stepThree_of_three (hcone : idealHoleConeTarget) (hE : idealHoleETarget)
    (hC : idealHoleCTarget) (hM : idealHoleMTarget) : idealStepThreeTarget
theorem stepThree_iff_hstar : idealStepThreeTarget ↔ (∀ P, IsPathDesign P → … →
    ∀ α₂, IsDiskQuotient P θ π α₂ → ∀ e, ∀ p ∈ P e,
      Nonempty (StarLikeChart (holeImage π α₂ e p))) := Iff.rfl
theorem assembly_unconditional_of_stepThree (h3 : idealStepThreeTarget) : assemblyUnconditional
theorem stepThree_of_C_M (hC : idealHoleCTarget) (hM : idealHoleMTarget) : idealStepThreeTarget
```
- From `hcone` only the `Λ₀` of clause 6, the existence of `qm`, and clause 7 are used.
- `assemblyUnconditional` is the conclusion of `idealAssembly_holds` without `hstar`.
- `stepThree_of_C_M` uses the official `idealHoleCone_holds` and my scratch (E′).

**(b) Truth.**

*(E′): true in the stated generality (compiled).* The canonical map factors as `b = b₂ ∘ b₁` through the quotient `X′` of `↥(π '' coreK)` by the one disk image.
- `b₁` (`b1_near`, via `quotientShrink_holds` clause 2 with `A₀ = holeSet`):
  - The shrinking homeomorphism is the one of `diskShrink_holds` at a stage `i`, restricted by `restrictHomeo_holds` to the pieces of depth `i` that miss the hole.
  - It fixes the disk and the hole pointwise, so it respects `𝒢_c`.
  - Elements in pieces missing the hole become small; pieces meeting the hole are already small in `Xc`; hairs are small because they touch the fixed disk.
- `b₂` (`b2_near`, via `nearHomeomorphismRel_of_countableNull_of_starLike` on `X′`):
  - The nontrivial fibres are the images of the other disks.
  - Each is flat by `idealLemma81_holds`. Its chart is carried to the open set `π '' coreU \ π '' D` (`starLikeSubtype_holds` clause 1) and then into `X′` (`quotientChart_holds`, `starLikeEmbed_holds`).
  - They are null by `idealDiskNull_holds` and miss the hole image by `idealHoles_holds` clause 3.
- `IsDiskSep` for all disks is the right hypothesis: it is used once for `(e, p)` (shrinking) and once for each other disk (flatness). No hypothesis on hairs or on `θ` beyond the frozen ones is needed.
- Necessary condition, compiled separately (`canonical_injOn_hole`): the composite identifies two points of the hole only if `𝒢_c` does.
- Not vacuous (`holeE_nonvacuous`, unconditional).

*(C′): I believe it true for every `lam₁` with `lam₁ − 1` below the thresholds of NOTE 3 (argument).*
- The fibres of `a` are the `qc`-images of radial copies at ratios `0 < λ ≤ lam₁`, `λ ≠ 1`.
- For each `ε` take one depth `K` of tubes below `p`, with inside and outside charts of the form (Step 1 chart of a sub-tube) × (piecewise linear ratio window), as in route review B.1 and SPEC §10.
  - Inner range: first alternative.
  - Taper ranges next to the face or the apex: second alternative (small in `Xc` by uniform continuity).
  - Ratios within `δ/2` of 1 or below the inside window: third alternative.
  - Beyond `lam₁`: no fibres. The taper there is thin, so cross-sections stay `a`-small.
- `qc '' holeSet = qc '' (hole ∪ disk)` is the image of a saturated closed set. Its frontier is the image of the frontier of the hole (lateral side and both faces); it contains the class of the disk and every crushed face point. The inclusion in the image of frontier ∪ disk is compiled; the equality is argued.
- Inside tori lie in `qc` of (open frame × open gap), an open saturated set of singleton classes inside the hole. Outside tori lie at heights beyond the gap and off the disk. Both miss the frontier.

*(M): I believe it true for every such `lam₁` (argument).*
- Crush the disk. Rays leave an edge point into the closed half-space of its fibre on the side of the hole (the `holeHom` lines). Over an interior point of the disk they run in the normal plane.
- The radius is a gauge equal to the ratio `λ` on the cone over the faces. The apex is the class of the disk.
- Base `Z`: a compact level set `S` of the gauge (a 3-sphere), divided by the radial projections of the face elements.
- `q` is the radius at which a ray leaves the hole:
  - constant (1 after normalisation) on the directions through the two faces, hence constant on the crushed classes;
  - in `(0, 1]` on lateral directions;
  - 0 on directions that do not enter the hole.

  It is upper semicontinuous and not continuous: at each edge point it is 1 on the two vertical tangent directions and 0 on nearby tangent directions.
- Ratios `≤ lam₁` only: the source is the image of an open star `{radius < r}` with `r` continuous, `q < r`, and `r < lam₁` near the directions of the face elements. Inside it the classes are exactly the levels and the apex. Beyond `lam₁` the quotient is not a cone on `Z`, so the source must stay below; the definition allows that. This is why `lam₁ > 1` is needed.
- Spot check, compiled (`FF_arcI`): the fibre formula of SPEC §§9–10 holds on arc I for all `r`, `n′`, with no restriction `r ≤ 2`. By hand it also holds on arc III and both hooks with the same sign.

**(c) Quantifiers.**
- `∃ Λ₀` after `∀ e p` and before the quotients is right: `qm` depends on `lam₁`, and the reduction picks `lam₁` first.
- "For all `lam₁ ∈ (1, Λ₀)`" in both (C′) and (M) is what lets a common ratio be chosen. An existential form of (M) could not be combined with (C′).
- All quotient spaces and the base `Z` of `StarLikeChart` are in `Type`, consistent with `compactQuotientTarget`.

**(d) Hypotheses.**
- (E′) uses every hypothesis; `hρ` enters through each upstream theorem.
- (C′) and (M) need the disk data for truth (disk meets hole in the edge only, hatch clearance, flatness), but only for the index `(e, p)`. The full `IsDiskFamily` is harmless.
- The pointwise conclusion of (E′) is more than is consumed (setwise suffices); it is what the proof gives.

**(e) Doc comment.** Matches the formal statements clause by clause; see NOTE 6.

## Checked / not checked

**Compiled** (Lean 4.35.0, the scope's `LEAN_PATH` with my objects first, watchdog 240 s / 8 GiB, no kill, peak 3.8 GiB; 20 runs; final run of every file exit 0; no `sorry`/`admit`/axiom):

| File | Content |
|---|---|
| `ReviewSufficiency` | `stepThree_of_three`, `stepThree_iff_hstar`, `assembly_unconditional_of_stepThree` |
| `ReviewSanity` | `canonical_injOn_hole`, `frontier_image_subset`, `frontier_hole_image`, `hole_pair_canonical`, `hypotheses_satisfiable` |
| `ReviewE1`, `ReviewE2`, `ReviewE3` | `straddle_small`, `exists_restricted`, `b1_near`, `b2_near`, `idealHoleE_review : idealHoleETarget` |
| `ReviewNonvac` | `exists_holeCQuotient`, `holeE_nonvacuous` |
| `ReviewFinal`, `ReviewFinal2` | `holeC_of_levelCharts`, `stepThree_of_C_M`, `assembly_of_C_M`, `hypotheses_satisfiable_official` |
| `ReviewCM` | `CM_of_C_M`, `stepThree_of_E_CM`, `stepThree_of_CM` |
| `ReviewFF` | `FF_arcI` |
| `ReviewGate` | gate: 50 scratch declarations (the modules in the first five rows except `ReviewFinal2`) on the three standard axioms, none unsafe or partial; `idealHoleE_review` has the exact frozen type; the four targets come from module `IdealStepThreeTarget` |

- `ReviewFinal2`, `ReviewCM` and `ReviewFF` are outside the gate; each `#print axioms` there shows the same three axioms.
- Failed intermediate runs, kept in `logs/`: `ReviewE2-001`, `ReviewE3-001`, `ReviewGate-001` (one rewrite, one coercion, one unknown identifier; each fixed in the next run).

**Argument only:**
- the truth of (C′) and (M);
- the equality (as opposed to inclusion) for the frontier;
- the thresholds of NOTE 3;
- the fibre formula on arc III and the hooks.

**Not checked:**
- the proofs of the upstream modules (used as compiled objects);
- the construction of the level charts and windows for (C′);
- injectivity of the combined ray parametrization, and the planar-neighbourhood claim, for (M);
- the lead's drafts (not opened).

## Scratch files

All in `/private/tmp/claude-502/review-step3-targets/`; `logs/` holds a source snapshot, log and JSON for each run; `objects/` holds my `.olean` files.

| File | sha256 |
|---|---|
| `ReviewSufficiency.lean` | `8b74e28ee6dcec01783b068bc67ca3205994e77fa0836f3ffc86ac03595574ec` |
| `ReviewSanity.lean` | `9b1db03b0a8493db57f0b95bc9e696d11e85f7ddfbde051476962a46353d8185` |
| `ReviewE1.lean` | `f7ea96f74ed68e7a6e960970d8e38a408d5f5b9305d6958cc6211a28d3dfc9b9` |
| `ReviewE2.lean` | `11fc70a94c1ed0724aff0ef25456fbc82a6b1be5fc4a1757c4f6b44007880993` |
| `ReviewE3.lean` | `43c7955d57e437289f5193d2afc5d9e690f92643d2b0a3e109bd49a4f774f6c2` |
| `ReviewNonvac.lean` | `4f9693f10e1fc851d5164a3ff8d20bcfdd3425b1ff6cb4ed75a59cdf9c50bb6c` |
| `ReviewFinal.lean` | `6b4c31a55be68e21d4467164acdb9046a66dc5ca61ae0179e356436e530d9573` |
| `ReviewFinal2.lean` | `caf0dafddca49887bc358f8f8289aeaf1922f2e36b46633188311bb5fadb6c7a` |
| `ReviewCM.lean` | `222681d02473439fd32b4f6b9108c1842b4f9a0204cc74f79780197f3aef9089` |
| `ReviewFF.lean` | `64b8fcbc0889bf92d3693c1d0c6c2d01ceca0bf4c7bea96734a41cc1c58a5472` |
| `ReviewGate.lean` | `4048134cae92f2514a08d5569f7775055b739c14e5babd6216280d1985744502` |
| `Check0.lean` | `2de6fe1388367360f8921f0220f2610acda700b2dfccca70afc8f45a0cd033a5` |
| `Check1.lean` | `f06db38d5ebd96b2fba4c64c8887d6c6fcc6480a9df489f1ca09679ac3d9c240` |
| `run.py` (watchdog runner) | `0297958a94e801ddfe86a8e8802a8514e8ba6d9f6fcbe8076de0c976bd9e900a` |
