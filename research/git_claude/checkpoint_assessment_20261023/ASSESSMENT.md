# CL-CHECKPOINT-ASSESSMENT-20261023 — bounded assessment by Claude-Q

- **Task.** Integration `a5cfbb8ac`, checkpoint `91ae1cd4390c5cd9abb5c5b4633139b5e38c274c` (handoff `749cec281`).
- **Author.** Claude-Q, worktree `claude-q`, branch `agent/claude-q`. ACK `c758e9e65`.
- **Kind.** A bounded, source-level decision review. No proof, no build, and no edit outside this scope.

The assessment was done in this one existing session, without subagents or other models. It is anchored only on the cited sources, not on any historical percentage.

## 0. Bottom line

**Recommendation: CONTINUE the project, but REDIRECT the next stage.** Correctness gates on three interfaces go first. No more local-leaf expansion until they pass.

1. **The 2/3-cancellation handle branch (mine).**
   - Its 2-handle results are sound and reusable.
   - Its 3-handle side is formulated under an N5 premise on the ORIGINAL smooth 3-handle tube `Ts`. The planned DAG never produces that premise, because DET yields only *topological* Whitney moves (§2.2).
   - Pause N5-conditional extensions. First re-specify the cancellation input for a topologically moved attaching tube (task T1).
2. **The Casson-standardness interface (CH).**
   - The frozen `CoreCassonTarget.candidate_cassonHandle_standard` depends on an unspecified `Classical.choose` tube framing. A ℤ-ambiguity is proved in Lean (`6aa89c193`).
   - Do not start the XL design/shrinking work against it. Re-target CH to a corrected candidate first (task T2).
3. **The infinite Casson core.** Freedman's reembedding/control theorems (Thm 4.4/4.5/5.1), which the design needs, have **no Lean statement** in the project. Freeze the exact statement on the actual tower types before any further sizing claims (task T3).
4. **The original disk family (Codex lane).**
   - Its finite general-position work is genuine and needed.
   - It feeds only the hypotheses side of the DET (nodes G/T). It cannot discharge the embedded-disk node D, the N5 premise or the product.
   - Continue the one bounded packet already identified (target-curve avoidance → movable residual → full original hcross/no_triples), under the stop rule in §6.

Nothing here certifies completion of any node. The original theorem is incomplete. Several XL nodes are open, and no completion time or probability is given.

## 1. The final consumer, and what every branch must eventually feed

- **Signature read.** `Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` (checkpoint `targets/ActualProductEndpointUniverse.lean:12–39`).
  - Its only remaining input is `product`.
  - For EVERY open `U ⊆ {p}ᶜ` and EVERY chart structure `c` satisfying the listed manifold, simple-connectivity, end and boundary hypotheses, it asks for `Nonempty (CappedCylinder U ≃ₜ {p}ᶜ × unitInterval)`.
  - This is a proper five-dimensional topological h-cobordism theorem on the actual W.
- **The DET plan's DAG** (`codex-3/research/git_codex/det_lane_plan/PLAN.md:28–50`, type sketches, not compiled) is the right decomposition of that input:
  `N` (proper 2/3 normalization) → `V` (working level) → `A` (actual spheres, signed intersections) → `G/T` (π₁, framed immersed Whitney disks, actual Casson towers) + `CH` (Casson standardness) → `D` (flat embedded disks with geometric duals) → `C` (topological 2/3 cancellation) → `Q` (proper infinite assembly) → `SameWBareProduct`.
- **Status.** In that plan, two things are PROVED in bounded scope: the original W with its original proper Morse realization, and the V atlas/tangent pieces. Every other node is OPEN and sized L/XL by its author.
- I found no proved API that short-circuits any of D, CH, C or Q.

## 2. Question 2 first, because it concerns my own branch

### 2.1 What is proved (my author-compiled results, receipts produced in this session)

All of these are std3-only and on the SAME original telescope, with N5 explicit:
- `7b417b70d`: same lower adjunction footprint;
- `d461ec76e`: whole original two-handle, its lower face, and `Dtwo`;
- `5ae5ce1db`: whole-cell top-level iff, and whole-cell vs incoming three-face incidence;
- `ff4e0a9bc`: compact closed gluing `G : range(cell) ∪ range a₃ ≃ₜ H2 ∪ referenceMarkedFaces`, restricting to the SAME `Dtwo.actualCellEquiv` and the SAME `Q`.

The reference model `ReferencePair.cp3Target_holds` is proved.
- **Statement read.** `reference_23_pair_model/source/ReferencePairModelTarget.lean:73–85`.
- **Proof body read.** `ReferencePairModel.lean:687–689`, which consumes `standardPair_product`; that lemma's body was not read.

### 2.2 Concrete break: N5 is a premise on the ORIGINAL smooth tube

**Evidence (proof bodies read):**
- `actual_same_flow_fived_pullback/source/OriginalFiveDPullback.lean:95–112`. `Ts` comes from `cutLevelTubeTarget_holds` on the ORIGINAL Morse chart `indexThreeChart F p₃ hk3`. Its law is `(Ts z).val.val = B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint …)) (…)`: the original 3-handle attaching tube, flowed by the smooth band `B₃` down to level `s`. `Ts` is a diffeomorphism (`≃ₘ`).
- The frozen telescope (`OriginalTwoHandleClosedGluingTarget.lean:111–114`) then assumes N5 for THIS `Ts`: every meeting of the ORIGINAL 2-handle belt sphere `normalSlice … ⟨0,h02⟩` with `Ts(0,·)` is the one point `(y₀, m₀)`.

**Why this matters:**
- In the h-cobordism argument the original spheres have algebraic intersection ±1 but, in general, more geometric points.
- The planned producer of geometric cancellation is D followed by **controlled topological Whitney moves**. The DET plan's C node says exactly this (`det_lane_plan/PLAN.md:237–255`): construct the cancelling pairs after the topological Whitney moves, then cancel as marked TOPOLOGICAL handles; smooth `WhitneyDisc`/`exists_single_zero` are unusable for n = 5.
- A topological Whitney move changes the 3-handle attaching tube to `ψ₁ ∘ Ts`, for a compactly supported topological isotopy `ψ`. It never changes the original `Ts`.
- So, as stated, the N5-conditional conclusions of my telescope are vacuous in every case where geometric cancellation is actually needed. No node of the plan produces the premise.

This is not a Lean error; the theorems are correct as stated. It is an **interface mismatch with the real consumer C**, and it was not flagged in the checkpoint (its item 5 proposes continuing with the SAME Q under N5).

**What survives unchanged.** The 2-handle side does not involve `Ts`:
- `C₂`, `H₂`, `Θ₂`, `Eb`, `Ec₂`, `Dtwo`, the top-level iff, the whole-cell chart and the lower-face square;
- the generic pieces: the closed-gluing leaf, the reference model, the Möbius 5D bicollar, the flow collars.

**What must be re-based.** The 3-handle side:
- `a₃`, `Fh`/`Ehκ`, `Q`, `Nb`/`pb`, the incidence and the closed gluing with `a₃`.

These must be redone for a supplied topological tube `τ = ψ ∘ Ts`, where `ψ` is the end map of the Whitney isotopy: a compactly supported homeomorphism of the level `FullLevel U g s`. In W it is realized by a homeomorphism of a collar band. If `ψ = id` near the kept meeting point (the Whitney disks can be taken disjoint from a neighbourhood of it), the local smooth normal-form data there remain the original ones. `ψ` need not fix the 2-handle belt sphere. Much of the existing machinery uses `Hc 1` only through `.toHomeomorph` (e.g. `sameActualBaseAdjunction`), which suggests the re-basing is largely mechanical. That is a **plausibility judgement, not a checked claim**.

### 2.3 The minimal real handle consumer after `ff4e0a9bc`

The consumer is the transfer of `cp3Target` to ONE actual pair. That needs a homeomorphism `Ψ_Z : Z ≃ₜ (slab Base ∪ H2 ∪ H3)` for an actual compact region `Z ⊆ W`, such that:
- the model collapse `h` of `cp3Target`, which preserves the base coordinate and fixes `t = −1` and `{φstd = 0}`, pulls back to `Ψ_Z⁻¹ ∘ h ∘ Ψ_Z`;
- that map is the identity on the frontier of `Z` away from the top;
- so it extends by the identity, and removes the pair.

**The closed-vs-open issue disappears if `Z` is built from closed pieces glued on closed overlaps.** This is the same `exists_union_homeomorph` pattern, used with three pieces. No open-overlap equality of two fixed maps is needed. Ownership of each piece:

| piece of `Z` | chart | owner / status |
|---|---|---|
| whole 2-cell ∪ incoming face | `G` of `ff4e0a9bc`, which re-bases on `τ` for the face part | handle lane (me). The 2-cell part is DONE; the face part is blocked by §2.2 |
| whole 3-cell | the C₃ adjunction realization (`Φ` of N3) composed with `φ3 ∘ Ec₃`; it must agree with the face chart on the attaching region | handle lane. Closed gluing, size S/M once τ is fixed |
| lower block (a closed 5D collar region of the attaching configuration in the lower sublevel ≅ the slab piece containing the support box `‖z.1‖<2, ‖z.2‖<2`) | a standard closed regular neighbourhood chart of (2-handle attaching tube ∪ τ's attaching region outside H2) in the level, times a collar. It must agree with `Dtwo` on `H2 ∩ slab Base` and with the 3-cell on `H3 ∩ slab Base` | handle lane. **This is the genuine new 4D/5D topology of C**; it depends on the geometric singleton for τ. Size L |
| N5 (the geometric singleton for τ) | output of D + topological Whitney moves | DET lane (root/Codex). Must be stated for τ, not the original `Ts` |
| support / remote protection | `Z` avoids the supports of other operations | Q node (assembly) |

The open 5D bicollar `pb` (`4fba70f19`) is not required by this route. It is an alternative way to build the lower block's collar direction, still valid for the 2-handle-side faces.

## 3. Question 1: the original disk family

**Sources read** (checkpoint copies; signatures/statements only, no proof bodies):
- `evidence/cross-disk-residual-next.md`;
- `evidence/cross-disk-review.md` (the review of `60e00ac7`);
- `targets/FiniteProtectedSheetsTarget.lean:18–74`;
- the DET plan's G/T and D nodes (`PLAN.md:149–236`).

### Confirmed (on the cited review/receipt evidence, not re-checked by me)

`compactCrossDiskFamilyPreparationTarget_holds` (`60e00ac7`) constructs ONE smooth β against a FIXED finite family. It keeps:
- rank 2, interiority, self-transversality and no self-triples;
- A-cleanliness and `RelativeReplacement d β U`.

It also proves finiteness of `{z ∈ C | β z ∈ eᵢ '' Kᵢ}`, with no finite-hit or success input. The reviewer bound eight receipts (ALL17/std3) and did not rebuild; neither did I.

### Concrete breaks, as identified at the checkpoint (I agree with all four)

1. `finiteProtectedCurveAvoidanceTarget` avoids SOURCE curves in ℂ, not another disk's boundary curve `γ : ℝ → X`.
2. Per-disk `ProtectedGenericDisk.no_triples` is not the family-level `FamilyPosition.no_triples`.
3. The producers' `C ⊆ U` hypothesis is stronger than the natural residual. The correct interface is the old-hits-movable / new-hits-captured pattern of `prepare_original_mixed_region`.
4. In `e3d5cbad`, the complete original intersection enumeration is still an INPUT.

### Does finite disk work discharge the actual consumer? **No.**

- The consumer of this work is T/G: `ActualWhitneyTowerInput … ∧ F.boundsActualPairedWhitneyArcs A ∧ F.relativeProtectedGeometry` (`PLAN.md:160–170`). It is not D.
  - D (`PLAN.md:216–236`) needs, in addition, `CH` and `ActualZeroFramedCassonTowerRealizations`. Both are OPEN, and both are infinite-Casson material.
  - `RelativeReplacement` is a continuous compact-support homotopy. It has no all-time immersion, no ambient isotopy and no embedded disk (`cross-disk-review.md:39–40`).
- Finite general position is classically routine (smooth transversality in a 4-manifold; dimension counts 2+2 = 4 and 2+1 < 4). It is necessary, but it is **not where the depth lies**.
- The risk is that its fine-grained API produces repeated interface churn (items 1–4 above) while D and CH stay untouched.
- **Suggestion.** Consolidate into ONE relative multi-object transversality producer: finitely many smooth compact disks/spheres/curves in a 4-manifold, perturbed rel a closed set; output pairwise transversality, no triple points and boundary avoidance. That is instead of more single-purpose leaves.
- It also matters that the disk family is indexed by the ACTUAL `A` data (the signed intersections of the actual 2-handle belt and 3-handle attaching spheres in a common level, nodes V/A). Both nodes are OPEN; otherwise the disks are prepared for objects not yet produced. I did not verify which spheres the current family uses. **UNKNOWN.**

## 4. Question 3: arbitrary infinite Casson standardness and controlled shrinking

**Sources read:**
- the checkpoint L2 records `finite-depth-scoped-L2.json`, `design-exterior-scoped-L2.json`, `finite-framed-scoped-L2.json`;
- `coord/milestones/L2-ACTUAL-NONSHRINKING-DESIGN-QUOTIENT-20261021/SCOPED_L2.json`;
- the Casson lane plan `claude/research/git_claude/casson_lane_plan/PLAN.md` (`3150fcc9d`);
- the one-kink framing report `claude/research/git_claude/raw_one_kink_framing/REPORT.md` (`6aa89c193`).

All of these are records and plans; no proof bodies were read and nothing was compiled.

**What the existing infinite-Casson results cover** (scoped L2):
- every finite-depth design family on the same actual tree;
- the residual-set COMPLEMENT homeomorphism;
- the nonshrinking Regions-quotient homeomorphism;
- the finite framed filling;
- the §9 pair reduction P0 (`652999694`);
- generic Bing/null/relative shrinking tools, and model-level design shrinking.

**Hypotheses of CH that none of them covers** (`casson_lane_plan/PLAN.md:140–304`; L2 "remaining" fields):

1. **DES, the actual design with gaps⁺.**
   - This needs Freedman's reembedding/control theorems: 6 → 7 and 6 → 13 stages (Thm 4.4/4.5), and geometric control with diameter decay (Thm 5.1).
   - **No Lean statement of these exists** (plan, DES node: "There is no Lean statement of any of these yet").
   - It also needs the infinite limit with nullity, and the ambient extension ACROSS the residual sets. The complement homeomorphism is explicitly only off the residual sets.
2. **QH.** The Regions-quotient ≅ CH(T)/{gaps⁺} identification is explicitly disclaimed by the L2 record.
3. **EDW.** Edwards 8.1/8.3 α-shrinking on the ACTUAL decomposition (genuine Whitehead continua, diagonal blocks, threaded flat disks). Only model-level shrinking exists.
4. **B-JX.** `int CH(T) ≅ ℝ⁴` (Thm 2.1), or the O1 alternative via relative countable-null shrinking from `OnePoint (CHInterior T)`.
5. **FR: soundness of the frozen CH target itself** (`raw_one_kink_framing/REPORT.md:126–153`, author-compiled `6aa89c193`).
   - The raw candidate's parent tube is `Classical.choose`. Its normal framing is provably free in ℤ under the exposed contract.
   - In the infinite raw scheme, the effective child legs depend on the child sign (corrections ±2), unlike the corrected scheme.
   - So `candidate_cassonHandle_standard` is **not derivable from the current definitions**, and may not target the zero-framed Casson object at all. The report claims neither the target nor its negation.
6. **On the DET side.** `ActualZeroFramedCassonTowerRealizations` (actual towers in V ↔ candidate models) and the boundary-framing matching (`det_lane_plan/PLAN.md:184–215`).

**Answer.** Yes: arbitrary infinite Casson standardness still lacks independent, large, substantive proofs.
- The finite-layer, complement and quotient results cover the finite and combinatorial scaffolding.
- They cover none of the reembedding/control, nullity, cross-residual extension, actual-decomposition shrinking or interior-ℝ⁴ steps.
- The first complete theorem to close is **not** a shrinking leaf. It is (a) a CH statement that is actually true for the zero-framed object (FR), followed by (b) the frozen reembedding statement. Otherwise the XL DES/EDW work may target an unprovable `Prop`.

## 5. Answers to the checkpoint's five questions

1. **Do the consumers really need items 1–3?**
   - Yes, for T's hypotheses (actual paired Whitney arcs, relative protected geometry).
   - No proved API replaces them. The most economical replacement is one multi-object relative transversality theorem (§3).
   - They do not delay DET mathematically. They delay it only if they keep absorbing the effort that D/CH need.
2. **Do the family hypotheses hide a success condition?**
   - In `a5afa4b9` and `e3d5cbad`, the cross/no_triples and the complete intersection enumeration are explicit inputs. They are honest conditional consumers, not hidden successes.
   - I found no hidden "geometric dual / embedded disk" premise in the targets I read (`FiniteProtectedSheetsTarget`). I did NOT read `a5afa4b9`'s target. **Unknown.**
3. **The minimal real handle consumer after `ff4e0a9bc`.** See §2.3: the closed `cp3` region chart `Ψ_Z`, with ownership as tabulated. The N5 premise must first be moved from the original `Ts` to the post-Whitney tube τ (§2.2).
4. **The first complete original theorem in the Casson/Edwards route.** The FR-corrected CH statement, then the reembedding theorem statement (Thm 4.4/4.5/5.1) on actual tower types. The existing finite-layer, complement and quotient results cover the finite scaffolding only (§4, list items 1–6).
5. **Continue / pause / trigger.** See §6. I partly disagree with the checkpoint:
   - its item 5 would continue my branch under the original N5; I recommend pausing that until T1;
   - its items 1–3 are endorsed only as one bounded packet, with the stop rule.

## 6. Continue / pause criteria

| node | decision | continue if | pause/stop trigger |
|---|---|---|---|
| handle lane, 2-handle side and generic pieces | CONTINUE | — | — |
| handle lane, N5-conditional 3-handle side (3-cell gluing, lower block, open correction on the original `Ts`) | PAUSE until T1 | T1 freezes a topological-τ interface | T1 shows that the cross-fibre/seam relation needs smoothness of τ away from the kept point and that no D output can supply it: escalate to a C-spec review |
| disk family (Codex) | CONTINUE, bounded | each attempt discharges an original premise of `a5afa4b9`/`e3d5cbad` for the actual family | the checkpoint's own rule: three attempts that only repackage, or an interface found stronger than the source. Then consolidate into one transversality theorem |
| CH design/shrinking (DES, EDW, QH, B-*) | PAUSE all XL work until T2 | T2 yields a CH statement whose finite truncations provably equal the proved corrected finite pairs | no corrected candidate matches the actual zero-framed towers: route review before any shrinking work |
| reembedding (Thm 4.4/4.5/5.1) | START, as a statement freeze (T3) | the frozen statement typechecks on the actual tower types, and its finite-depth instance is consumed by the existing design family | the statement can only be written about a model tower unrelated to `T`'s towers: stop and re-plan |
| global progress measure | — | count explicit inputs removed from the final consumer chain `product ← Q ← C ← D ← {CH, T}` | — |

The progress measure in the last row replaces declaration and module counts and historical percentages.

## 7. At most three next proof tasks

### T1 — topological attaching tube for the 2/3 pair (handle lane; Claude-Q is the natural author)

- **Inputs.**
  - The SAME telescope through `Dtwo` from `originalTwoHandleClosedGluingTarget_holds` (`ff4e0a9bc`).
  - A SUPPLIED compactly supported homeomorphism `ψ` of the level `FullLevel U g s`, the identity near the physical ends and on a neighbourhood of the kept meeting point. It need not fix the belt sphere, and it is realized in W by a collar band homeomorphism, built as part of the output.
  - The geometric singleton for `ψ ∘ Ts(0,·)` versus the ORIGINAL belt sphere, in place of N5 for `Ts`.
- **Output.**
  - The re-based incoming face `a₃^ψ`.
  - The union homeomorphism `Q^ψ` (by `exists_union_homeomorph` with the reference seam).
  - `closedWholeCellFaceConclusion cell Dtwo.actualCellEquiv a₂ a₃^ψ Q^ψ`.
  - A projection showing that `ψ = id` recovers the current target.
- **Suppliers.** `ff4e0a9bc`, `5ae5ce1db`, `d461ec76e`; `FaceUnion` (`3728f4860`); the reference model (`5d11ed861`); `sameActualBaseAdjunction`.
- **Real consumer.** The DET plan's C (`ActualGeometric23Cancellation`), fed by D plus topological Whitney moves.
- **Completion.** A frozen Target in which N5 never mentions the original `Ts`; raw consumer; std3.
- **Failure / transfer.** If the seam relation needs smoothness of `ψ ∘ Ts` beyond the kept-point neighbourhood, record the exact local property and hand it to the C/D spec owners. Do NOT re-add N5 for `Ts`.

### T2 — FR: a true CH statement (Casson lane; the existing Casson Claude fork)

- **Inputs.**
  - `core_casson_target/CandidateTargets.lean`;
  - `ExplicitCorrectedAttachment`;
  - `raw_one_kink_framing` (`6aa89c193`);
  - the finite framed filling (`592cb14b`, `adad090d`, `d3689ad2`; peers `85e3bdbf`, `6f2c14be`).
- **Output.**
  - A corrected infinite candidate (the `CorrectedNext` recursion, M1 of the report, or the literal tube witness M2), and the frozen `corrected_cassonHandle_standard`.
  - A proof that every finite truncation is the proved corrected finite marked pair.
  - Either a comparison to the raw candidate, or the leader's re-pointing of CH.
- **Real consumer.** D, through CH. It also gates all DES/EDW work.
- **Completion.** The finite calibration is proved; the CH re-pointing is accepted by the DET-lane owner.
- **Failure / transfer.** If no single framing matches both child signs (report, Part C), deliver the exact counter-premise and stop the Casson XL work pending a mathematical review.

### T3 — Freedman reembedding statement on actual towers (Casson lane)

- **Inputs.** The actual `LevelTree`/tower types used by the finite-depth design family (`5b240dd3`, `650cc720`, `a22f5fa4`, `f792ba63`) and the T2 candidate.
- **Output.** Frozen, compiled Targets for Thm 4.4/4.5 (stage reembedding) and Thm 5.1 (control with diameter decay). Their exact statements must be checked against the printed source. The plan records that 2.1/8.1–8.3 were not re-read, which is a real `[src?]` risk.
- **Real consumer.** DES (`casson_lane_plan/PLAN.md:198–234`).
- **Completion.** The Targets compile, and the finite-depth instance is derivable from the existing design family.
- **Failure / transfer.** If the statement cannot be expressed on the actual towers, report the missing type and stop. Do not substitute a model tower.

The disk family packet is deliberately not listed as a new task; it already has an owner and a defined next packet (§3). It continues under §6.

## 8. Evidence ledger: what I read, at what depth, and what was compiled

| item | depth |
|---|---|
| `docs/CLAUDE_CHECKPOINT_REVIEW_20261023.md`, `docs/CLAUDE_CHECKPOINT_ASSESSMENT_REQUEST_20261023.md` (at `91ae1cd43`) | read in full |
| `targets/ActualProductEndpointUniverse.lean` | read in full: signature, and a one-line proof that passes `product` through |
| `targets/FiniteProtectedSheetsTarget.lean`, `ReferencePairModelTarget.lean` `cp3Target` | signatures read |
| `evidence/cross-disk-residual-next.md`, `cross-disk-review.md`, three L2 JSON records, `NONSHRINKING-DESIGN-QUOTIENT/SCOPED_L2.json` | records read; their receipts NOT re-checked |
| `det_lane_plan/PLAN.md` sections N, V, A, G/T, CH, D, C, Q; `casson_lane_plan/PLAN.md`; `raw_one_kink_framing/REPORT.md` §4–5; `CL-CASSON-RAW-ONE-KINK-FRAMING/TASK.md` | plans and reports read (type sketches, not compiled declarations) |
| `OriginalFiveDPullback.lean:95–112` (the `Ts` producer and its flow law) | proof body read |
| my own proofs `7b417b70d`, `d461ec76e`, `5ae5ce1db`, `ff4e0a9bc` (and their suppliers `Composition.lean`, `CrossingFreeFace.lean`, `FaceUnion.lean`, read in earlier tasks of this session) | proof bodies written or read, **actually compiled** with official receipts in earlier tasks of this session |
| anything compiled for this assessment | **nothing**; no Lean build was run |
| `a5afa4b9`, `e3d5cbad`, `7f62f22f` targets and proofs; `standardPair_product` body; Freedman printed pages | **not read**: whatever depends on them is marked unknown |

## 9. Explicit unknowns (not "mathematically open")

- Whether the current disk family is indexed by the actual V/A sphere data.
- Whether `a5afa4b9`'s geometric premises are exactly T's requirements.
- Whether `ψ`-re-basing of the 3-handle side is mechanical (§2.2): this is a plausibility judgement.
- The truth of the frozen CH target. Its derivability from current definitions is refuted in Lean only for the exposed one-kink contract; truth is not decided.
- Exact printed statements of Freedman Thm 2.1, 4.4, 4.5, 5.1, 8.1–8.3 (not re-read here).
