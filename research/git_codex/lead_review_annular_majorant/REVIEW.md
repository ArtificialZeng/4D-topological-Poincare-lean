# LEAD-CX-REVIEW-ANNULAR — independent review, 2026-11-11

| Frozen statement | Verdict | Meaning |
|---|---|---|
| `annularMajorantTarget` | **PASS_WITH_SCOPE** | Correct old-call output; mathematically true for this ideal decomposition, conditional on Step 3. No counterexample found at either deleted end, the spatial boundary, or a nonproper compatible metric. Truth is **ARGUED**, not a compiled proof of the target. |
| `idealTheorem81ReductionR2Target` | **PASS_WITH_SCOPE** | Exactly premise 8 changes; the eleven premises imply the literal old conclusion. The reduction is **ARGUED**; the collar calculation and relative-set weakening are **COMPILED**. |

No MAJOR or BLOCKER defect was found in either frozen statement. The replacement proof route is viable after the small repairs below. Neither frozen target was proved in this review. This is an ideal-model review; it supplies no actual Casson-design comparison, β theorem, or original Poincaré theorem.

## Scope, references, and evidence convention

Writes were confined to this review directory. No Git commands, installs, sub-agents, reviewed-file edits, or official builds were used. `dev/probe/run.py` was the only Lean invocation mechanism. The prescribed first fresh Lean invocation was `dev/probe/Imp.lean` (run 002, exit 0); run 001 was already present and was preserved. Project leadership documents and the current lead status were read; this review makes no allocation or acceptance decision for the lead.

Reference abbreviations below are absolute:

- **A**: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant`.
- **H**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model`.
- **HR**: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_handle_model/REVIEW.md`.
- **P**: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_annular_majorant_proof`.
- **W**, **WP**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model`, and its sibling `lead_ideal_whole_model_proofs`.
- **L**: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude`.
- **S**: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_saturation`.
- **T**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_handle_majorant_gluing`.

A `source/` prefix is explicit when relevant. **COMPILED** means a named review lemma passed the supplied scratch runner; it is not an official receipt, imported-module rebuild, or whole-project axiom audit. **ARGUED** means a mathematical/source argument, including conclusions obtained by inspecting existing proofs without reproducing them in scratch. A compiled proposition signature establishes only elaboration, not truth. The original mathematical review was formed from A/H/HR before reading P's proposed replacement route.

## (a) Annular statement: fidelity, truth, ends, and metrics

**ARGUED — exact old-call output.** Compare H/source/IdealHandleTargets.lean:68–74,111–115; H/SPEC.md §4; H/PROOF_DAG.md:25–36,68; and A/source/AnnularMajorantTarget.lean:18–27. The one intended old restriction call had:

| Slot | Value retained by the new output |
|---|---|
| Source | `Ambient = Real.Angle × ℝ × ℂ` |
| Map | The same `qa : Ambient → Z`, with `IsAmbientMinusQuotient P θ qa` |
| Open domain | `D = annularDomain = {X | 0 < t ∧ t < 1 ∧ ‖w‖ < 4}` |
| Relative set before restriction | `coreUᶜ`, where `coreU = {X | -1 < t ∧ t < 2 ∧ ‖w‖ < 3}` |
| Restricted function and codomain | `imageRestriction qa D : Annular → ↥(qa '' D)` |
| Relative set after restriction | `(Subtype.val ⁻¹' coreUᶜ : Set Annular)` |
| Metric presentations | Every `Z : Type` with `[MetricSpace Z]` realizing the same quotient topology and relation |

The OUTPUT is exactly the old specialization. The new proposition is not equivalent to the full generic MSP proposition: it packages the specialized construction from Step 3 and admissibility, leaving out generic restriction hypotheses that existing ideal suppliers establish. It does not replace `qa` by a convenient fixed metric presentation or merely ask for unmarked recognition.

**COMPILED — fixed set and collar transport.** `Review.fixed_set` proves, for every `x : Annular`,

```lean
(x : Ambient) ∉ coreU ↔ 3 ≤ ‖(x : Ambient).2.2‖
```

`Review.protected_fixed` proves `chart x ∈ protectedCollar → (x : Ambient) ∉ coreU`. This uses the literal chart's base coordinate `w` and `7/2 > 3`. `Review.relative_weaken` proves monotonicity when the prescribed fixed set is reduced. Thus the frozen relative set is sufficient for the later protected collar; it is stronger than only fixing the annular part of the 7/2 collar. It is not excessive: c1 gives singleton fibres on it. The remaining nonannular collar is handled by the unchanged gluing premise.

**ARGUED — truth and the deleted ends.** The constructive argument is the repaired layer route in (c). Its Step 1 pieces have compact closure inside `0<t<1`; their only height accumulation is at the deleted endpoints. Steps 2/3 use compact layers whose local finiteness is in their open domains, not in the whole compact core. Therefore an arbitrary continuous positive annular majorant may tend to zero independently at either end: each compact piece/layer gets its own positive constant. Both pasting directions are continuous on the open domain. No continuity or equality at a removed point is imposed.

The attempted shortcut using one global core minimum fails: `η(X)=t(1-t)` is positive on D and tends to zero at both deleted ends. No continuous Ambient function positive at a frontier point with height 0 can lie below it nearby. This is a counterexample to that shortcut, not to the frozen target. At height 0 or 1 there can be nontrivial Wh fibres, so one must not insert those frontier faces into a global fixed set. Inner-end completion in the HANDLE is a separate unchanged premise.

**ARGUED — `‖w‖→4`.** On the entire annular region `3≤‖w‖<4`, the constructed approximation is exactly `qa`. The outer spatial boundary causes no loss of control or new class. Nontrivial generated classes are strictly inside `coreU`, by c1. The two closed relative pieces used at the last paste are `D∩coreK` and `D∩coreUᶜ`, overlapping at `‖w‖=3`; they cover D. Their images are closed relative to `qa(D)`, by closedness/properness of the restricted quotient, and agreement on the overlap is literal.

**ARGUED — nonproper metrics are allowed and harmless.** `IsProperMap qa` is a topological assertion; it does not assert `[ProperSpace Z]`. For a concrete admissible nonproper metric presentation, start with the metric quotient supplied by c2 (with Step 3), and replace its metric `d` by `min d 1`. This is a compatible metric. The whole noncompact quotient is a closed bounded ball of radius 1, so the metric is not proper. Noncompactness follows also from c2's Ambient recognition. The quotient property and map properness survive this change of metric.

No route step needs bounded closed balls of Z to be compact. Compactness comes from images of compact source pieces, compact cores/layers, or proper preimages of compact sets. Change-of-presentation control uses continuity and the graph-distance error lemma, not uniform continuity on a noncompact space. Thus this metric does not produce a counterexample. Distances in the target are exactly those of the specified image subtype.

**ARGUED — nonvacuity.** `IsAmbientMinusQuotient` requires a surjective quotient map and the exact kernel (W/source/IdealAmbientRelationTarget.lean:48–51). It cannot describe an arbitrary successful approximation. For each admissible design, c2 with Step 3 supplies an actual metric quotient, and its universal part applies to every other realization. The annular domain and its fixed region are nonempty. The standalone new target deliberately does not repeat an existence clause; R2 retains c2. The antecedent `idealStepThreeTarget` is explicit mathematical input, not a new success record. No whole-handle conclusion is smuggled into `AdmissibleDesign`.

## (b) R2: unchanged premises and implication sketch

**ARGUED — literal comparison.** H/source/IdealHandleTargets.lean:111–115 and A/source/IdealTheorem81ReductionR2Target.lean:15–19 have the same eleven-arrow chain, except for slot 8:

| Slot | Premise |
|---|---|
| 1 | `idealStepThreeTarget` |
| 2 | `idealAmbientRelationTarget` |
| 3 | `idealAmbientLocalizationTarget` |
| 4 | `annularSaturationTarget` |
| 5 | `typeIIIFlatTarget` |
| 6 | `handleQuotientTopologyTarget` |
| 7 | `ambientManifoldTarget` |
| 8 | `majorantOpenRestrictionTarget` → **`annularMajorantTarget`** |
| 9 | `majorantTransportTarget` |
| 10 | `annularCollarGluingTarget` |
| 11 | `singleFlatCellCompletionTarget` |

The conclusion remains `idealTheorem81Target`. The occurrence of Step 3 inside premise 8 is supplied by slot 1. Retaining a redundant source-manifold premise does not obstruct the implication.

The following implication argument is **ARGUED**, except where marked:

1. Unpack the SAME admissibility witnesses. c2 supplies a metric Ambient quotient `qa`. Its empty-extra-relative-set clause supplies properness/global approximation if needed; no general MSP use remains.
2. Apply slot 8 to slot 1, the same design and this same `qa`. Obtain exactly the restricted annular majorant approximation from (a).
3. Slot 6, using c1, supplies metric handle quotients, properness, the exact central fibre, open/saturated annular image, singleton collar data, and the commuting homeomorphism `qa(D) ≃ₜ q(annularImage)`. The proved continuous open injective literal chart gives `Annular ≃ₜ annularImage`. Apply slot 9 to these source/target coordinate changes.
4. Weaken the transported fixed set to the annular protected collar. The coordinate inclusion and generic weakening are **COMPILED** in `RelativeAndComposition.lean`. This is the correct direction of weakening.
5. Slot 10 supplies majorant approximation on the complement of the central cell, relative to the protected collar. Slot 5 gives flatness; the protected collar is closed and disjoint from the central cell. Handle is locally compact (closed base disk times open normal disk). Slot 11 completes across that cell and supplies the universal majorant clause on H.
6. Properness and metric quotient existence came from slot 6. For one such quotient take the approximating homeomorphism for constant majorant 1. Quotient uniqueness compares its target to the canonical `HandleAlphaQuotient`, commuting with projections. Compose to get the canonical recognition clause and its collar equation. This yields all clauses of the unchanged ideal theorem.

No additional shrinking, properness-of-metric, or actual-model premise is required by this sketch. This review has not proved the frozen reduction.

## (c) Review of the replacement route

| Claim | Assessment | Evidence and scope |
|---|---|---|
| 1. A depth-m piece frontier misses stage m+1 | **TRUE** | **COMPILED**: `Review.frontier_misses_next`, with the necessary `IsPathDesign P`, `p ∈ P e`, `m=e.length`. Strict child containment is also compiled. The unconditional reading for arbitrary unrelated p is not being asserted. |
| 2. The two selected padded-cell families lie inside (0,1), are disjoint across depths and cover the interior Cantor levels | **TRUE** | Overall **ARGUED**, with explicit bounds below. `Review.left_word`, both depth-2 cells, and strict child-height nesting are **COMPILED**. Full Cantor coding/coverage and local finiteness were not compiled. |
| 3. D∩coreK is saturated separately at all three steps | **TRUE** | **COMPILED**: composite saturation on the core, a generic factor/image saturation lemma, and the formula for D∩coreK. The repeated application to all three factors is **ARGUED** from their surjectivity and the exact composite kernel. |
| 4. α₂/α₃ have countably many nontrivial fibres, with compact null/star-like hypotheses available | **TRUE** | Concrete supplier identification below is **ARGUED** from the existing proof terms. Generic finite-large-fibre ⇒ countable-nontrivial-values is **COMPILED**. No named fully bundled α₂/α₃ hypothesis export was assumed. |
| 5. G2 localization, subtype charts, and continuous inverse after pasting | **REPAIRED** | G2's conclusion is **ARGUED TRUE**; its literal level-selection recipe has the counterexample below. The star-like chart transfer for a fibre in a strict band and the missing-top obstruction are **COMPILED**. Pasting/inverse continuity are **ARGUED**. |
| 6. G4 composition and its minorant hypothesis | **TRUE** | The full composition lemma is **COMPILED** for arbitrary metric spaces, WITHOUT local compactness or properness. The source needs only the stated continuity (also implied by majorant approximation). |

### 1–2. Stage walls and the cell schedule

**COMPILED — frontier.** `Cells.lean` proves strict inclusion of the padded child height interval in the parent's open padded interval. `Frontier.lean` combines this with `IsPathDesign.strict_nest` (L/ideal_disk_heights/source/IdealPathDesign.lean:113–119), openness of `pathMap p '' openT`, and same-depth piece disjointness. Every child lies inside the interior of its parent piece. A point of the next stage belongs to one such interior; it either lies in the given parent interior or in a piece disjoint from the given closed parent. In both cases it misses that parent's frontier. The compiled signature is:

```lean
theorem Review.frontier_misses_next
    {P : List Bool → Set (List Step)} (hP : IsPathDesign P)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    Disjoint (frontier (piece4 e p)) (stage4 P (e.length + 1))
```

**ARGUED — all-depth schedule.** Put `c_m=3^(-m)`, `L_m=false^(m-1)++[true]`, `R_m=true^(m-1)++[false]`. From the literal `wordMap` and padding `c_m/10`:

```
cellN L_m = [(19/10)c_m, (31/10)c_m],
cellN R_m = [1-(31/10)c_m, 1-(19/10)c_m].
```

For m≥2 the left cells lie below 31/90<1/2, the right cells above 59/90>1/2. The upper end of `L_(m+1)` is `(31/30)c_m < (19/10)c_m`, so different left depths are disjoint; reflection gives the right case. All cells are strictly inside (0,1), and approach only 0 or 1. `Review.first_left` and `first_right` compile the depth-2 intervals `[19/90,31/90]`, `[59/90,71/90]`; `left_word` compiles the general left endpoint formula before padding.

Every Cantor level has a binary Cantor address. An address representing a level other than 0 or 1 has a first change from its initial digit, at position m≥2. Its prefix is exactly L_m or R_m. The level belongs to that unpadded cell, hence strictly inside its padded cell. The disjoint Cantor cylinders make this argument valid also at finite-gap endpoints. One must use Cantor addresses, not ordinary binary expansions of the real number. Each selected word has finitely many spatial paths (`finite_stageIdx`/`hP.finite`). Thus the selected pieces are locally finite in D_K.

For a nontrivial Step 1 fibre, the all-stages kernel gives a Cantor height and a piece at every depth. The next stage puts its points strictly inside its selected parent. Conversely, if x lies outside all selected interiors, it cannot have a nontrivial Step 1 fibre. Each selected piece is saturated for π: a related point shares its stage-m piece, and same-depth disjointness identifies that piece. These last deductions are **ARGUED**, not claimed as additional compiled lemmas.

### 3. Saturation of the successive domains

**COMPILED — algebraic mechanism.** `Review.core_composite_saturation` uses `AlphaCoreModel.fibres` and `ambientMinusRel_annular_iff` to show D-membership constant on core composite fibres. `Review.factor_saturation` proves: if S-membership is constant on fibres of `g∘f`, and f is surjective, then both `f⁻¹(f(S))=S` and `g⁻¹(g(f(S)))=f(S)`. `Review.core_annular` proves the precise formula `D_K={0<t<1, ‖w‖≤3}`.

**ARGUED — application.** Write `f₁=restrictPiece π coreK`, `F=α₃∘α₂∘f₁`. All three factors are continuous surjections. Apply the compiled mechanism first with `(f₁, α₃∘α₂)`, then on its image with `(α₂, α₃)`. A fibre of the last map is also covered by the second equality. This gives saturation of D_K, f₁(D_K), and α₂(f₁(D_K)) at the corresponding steps. Open images follow from their compact-to-Hausdorff quotient maps and saturation. The statement “a full saturated set is saturated for each step” requires this transported-image interpretation; the three sets live in different spaces.

An independent generator check is also available: S/source/AnnularSaturation.lean:16–27 proves Wh height constancy; :30–39 puts whole disks inside D; :54–61 puts whole CLOSED holes inside D, including endpoint faces. Their spatial support lies in coreU. No arbitrary height slice cuts a disk/hole in this argument.

### 4. Exact nullity and chart suppliers

All concrete supplier applications in this subsection are **ARGUED by source inspection**. Generic countability is **COMPILED** in `Review.countable_nontrivial` and does not require compactness or target metrizability.

For **α₂**:

- `idealDiskNull_holds`, L/ideal_step_two/source/IdealDiskNull.lean:57–98, supplies the injectivity/disjointness/nullity triple; nullity is its third clause, for the images in Q. This is nullity AFTER π, not nullity of the original long disks.
- `diskQuotient_fibre`, L/ideal_step_two/source/IdealStepTwo.lean:235–266, identifies every nontrivial fibre exactly with `Subtype.val ⁻¹' (π '' placedDisk p (θ e p))`, using disk-image disjointness.
- `idealLemma81_holds` gives `IsFlatTwoCell (π '' placedDisk ...)`; `IsFlatTwoCell.nonempty_starLikeChart` gives the Q-chart. `starLikeSubtype_holds.1` transfers it to `↥(π '' coreK)` through the open set `π '' coreU`. This exact application is already at IdealStepTwo.lean:303–311.
- The finite-large-fibre-value condition is reconstructed from family nullity and the exact disk kernel in IdealStepTwo.lean:281–302: only finitely many large indexed disks, and α₂ is constant on each. This short bridge is present inside `stepTwo_core`; it is not an independently named `hnull` theorem exported by that file.
- Compactness of domain/codomain is established at :276–279. Closed protected images and disjointness are `isClosed_collar_image` (:319) and `collar_image_misses_disks` (:328), also the last clauses of `idealStepTwo_holds`.

For **α₃**:

- `holeImage_null`, L/ideal_step_three/source/IdealHoles.lean:144–175, exported as the nullity clause of `idealHoles_holds` (:230), supplies nullity in X₂. Hole images are pairwise disjoint and closed there.
- `holeQuotient_fibre`, L/ideal_step_three/source/IdealAssembly.lean:37–68, identifies every nontrivial α₃-fibre with one `holeImage`.
- The explicit premise `hs : idealStepThreeTarget` supplies `Nonempty (StarLikeChart (holeImage ...))` in X₂ for every valid index (IdealStepThreeTarget.lean:80–87). This is the correct input to use; a separate proof `idealStepThree_holds` also exists, but the frozen target keeps hs explicit.
- Finite large-fibre values are assembled from `hHnull` in IdealAssembly.lean:99–116. The following fibre/chart clause uses precisely hs's chart. Compactness is at :76–83. `collar_misses_holeImage`, IdealHoles.lean:213, supplies the final protected-set disjointness clause.

For either map, nontrivial values lie in `⋃ n, LargeFiberValues f (1/(n+1))`: choose two distinct fibre points and then n with `1/(n+1)<dist`. Each term is finite. Thus both maps satisfy exactly the compact theorem's hypotheses. Countability of the index type is an alternative argument, not a replacement for the finite-large-fibre condition.

### 5. G1–G3, repaired G2, and the inverse

**ARGUED — G1 is true as stated.** The compatibility equations define a function on the cover. The extra membership implication makes inverses on overlapping target sets agree: if `y=e_i(x)∈S_j`, then `x∈R_j`, and compatibility gives `e_j(x)=y`. Hence the pasted function and pasted inverses are mutual inverses. The locally finite CLOSED cover theorem gives continuity on each side. Both local-finiteness hypotheses matter; a bijective continuous forward paste alone is insufficient.

**ARGUED — G2's conclusion is true.** For nonempty V-complement, the distance function is continuous, nonnegative, and positive exactly on V since the complement is closed. If V is all Y, use constant 1, as the brief says. Choose a separate top value `a₀>max(sup G,1)`, and for n≥0 choose `a_(n+1)` outside the countable bad levels in `(1/(n+2),1/(n+1))`. The result is strictly decreasing and tends to zero. The first value is automatically not bad because it exceeds the whole range of G.

**FALSE literal recipe / smallest repair.** P/TASK.md:54–55 also says to choose *every* `a k` in `(1/(k+2),1/(k+1))`. Take `X=Y` a one-point compact metric space, π=id, V=Y and A=∅. There are no nontrivial fibres and all hypotheses hold; G=1. That recipe forces every `a k<1`, so no layer contains the only point, and `a₀>sup G=1` is impossible. `Review.missing_top` **COMPILES** the no-layer implication. Adding the separate top value above repairs the ROUTE, not the frozen target or G2's conclusion.

**COMPILED — chart inside a layer.** `Review.chart_in_band` transfers a chart of `f⁻¹{y}` to the closed-layer subtype whenever `a<G y<b`. Take the ambient open set `U'={x | a<G(f x)<b}` and closed layer `K={x | a≤G(f x)≤b}`. A nontrivial layer fibre cannot be on a chosen wall, since its target value would be in N. Its entire original fibre is therefore in U'. Nontriviality in the restriction implies nontriviality globally; the preimage of that global fibre in K is exactly the restricted fibre. This last equality and full nullity inheritance are **ARGUED**. Induced subtype metrics preserve distances, so each large restricted value maps injectively to a large original value.

**ARGUED — compactness, errors, and inverse.** Layers are closed in compact Y and have strictly positive lower level, hence are compact subsets of V; preimages are compact in X and contained in U. Around a point with G-value g>0, only finitely many bands meet a neighborhood with G>g/2. The same holds on U. On a NONEMPTY compact layer the positive continuous η has a positive minimum; choose an error below that minimum. For an empty layer choose any positive error and the empty homeomorphism (second small repair).

Fix both walls together with A when applying the compact relative theorem. Fibres over the walls are globally singleton, so they miss all nontrivial fibres. A wall value is attained by its unique wall source point. Since e_k equals π there and is injective, no other source point of that layer maps to a wall value. This supplies G1's inverse-compatibility condition. The target bands form a locally finite closed cover of V, so the pasted inverse is continuous even if infinitely many bands accumulate at G=0 outside V. The fixed set in the open domain is the restriction of A, closed relative to U, as required.

**ARGUED — G3 is true.** Add the closed remainder `F=(⋃ j, interior(T j))ᶜ` to the locally finite compact-piece cover. π|F is a homeomorphism onto π(F), since it is continuous closed and injective. Saturation makes piece images disjoint. Image local finiteness follows from closedness and compact fibres: a fibre in a piece lies in that compact piece; a fibre outside all pieces is singleton. Cover a fibre by finitely many neighborhoods each meeting finitely many T_j, then use closedness of π to obtain a target neighborhood whose full preimage stays in their union. This proves target image local finiteness without assuming a proper metric. Piece/remainder overlaps are precisely frontier images; boundary agreement and each e_j's injectivity give inverse compatibility. Apply G1 with errors chosen by compact minima. Thus “closed (or proper)” in G3 is adequate.

**ARGUED — Step 1 restriction needs the full finite union.** P/TASK.md:88–92 can be made rigorous without restricting a completely arbitrary global approximant. Every depth-m piece is saturated for π and the finitely many images are disjoint compact sets. An approximant fixed off stage m+1 is fixed off stage m, whose complement has singleton fibres. Bijectivity first forces it to map the entire depth-m union onto its π-image. A small error below the separation of DISTINCT nonempty depth-m images then forces the label of each piece to stay unchanged; surjectivity gives equality of images. If fewer than two images exist, the separation condition is unnecessary. This uses ALL pieces of that depth, including the endpoint pieces, before restricting to the one selected interior piece. It does not claim that the approximant is fixed off the smaller selected family. Its restriction to that compact piece fixes its frontier by claim 1. G3 then pastes the selected pieces. No noncompact Bing limit is needed.

### 6. G4: neither local compactness nor properness is needed

**COMPILED — full G4.** `Review.compose`, RelativeAndComposition.lean:38–57, proves the statement for arbitrary metric X,Y,Z and continuous f,g. It calls T/source/MajorantTransport.lean:26–53, `continuous_error_control`. That existing lemma uses the distance from `(x,f x)` to the closed BAD set

```
B = {(x,y) | η(x)/2 ≤ dist(g(f x),g(y))} ⊂ X×Y.
```

If B is empty take δ=1; otherwise `δ(x)=infDist (x,f x) B` is continuous and positive. This directly gives the required control; no compact neighborhood, proper metric, lower-semicontinuous-selection theorem, or proper map is needed. Choose h₁ for δ, then h₂ for `(η/2)∘h₁.symm`. The triangle inequality gives the desired error; the h₁/h₂ relative equations give equality on A. The brief's local compactness hypothesis is harmless but redundant. Do not replace this construction by taking minima over bounded balls in the given metric.

## Findings by severity and concrete action

There are **no MAJOR/BLOCKER frozen-statement findings**. All entries here are **ARGUED** unless a compiled lemma is explicitly cited.

| Severity | Location | Finding / concrete fix |
|---|---|---|
| MINOR, false recipe | P/TASK.md:54–55 | The reciprocal intervals contradict `a₀>sup G`; V=Y, π=id on a point, G=1 is a counterexample. Choose a separate top value and shift the reciprocal recipe by one index. Compiled obstruction: `Review.missing_top`. |
| MINOR, missing case | P/TASK.md:62 | A minimum on an empty layer is undefined; identity quotients can have many empty bands. Split on layer nonemptiness. Use any ε>0 and the empty homeomorphism for empty layers; on nonempty layers use a positive minimum, preferably half of it. |
| MINOR, proof precision | P/TASK.md:88–92 | The separation argument needs saturation, stage-union invariance, and ALL depth-m pieces before it restricts to a selected piece. Explicitly prove those facts; omit a “least pair distance” if fewer than two nonempty images exist. The corrected argument is above. This is not a counterexample to the intended conclusion. |
| SCOPE | A/source/AnnularMajorantTarget.lean:18–27; A/source/IdealTheorem81ReductionR2Target.lean:15–19 | They are unproved ideal propositions. Keep their explicit Step 3 input and all-realizations clause. Do not report review/scratch compilation as a supplier proof or as actual α/β recognition. No target edit is needed. |
| SIMPLIFICATION | P/TASK.md:71–77 | G4 does not need local compactness or properness. Reuse `continuous_error_control`; the stronger version is compiled here. This is an optional intermediate-signature simplification, not a target change. |

## (d) Expected size and precisely specified elementary leaves

The following sizes are **ARGUED engineering estimates** of new Lean lines including ordinary auxiliaries and metric/subtype bookkeeping. They assume the imported compact shrinking theorems and current constructors remain available. They exclude proving Step 3 or any actual-design comparison.

| Part | Expected lines | Assessment |
|---|---:|---|
| G1 closed-cover homeomorphism pasting | 120–240 | Mathlib-level; suitable for a weak prover with the two-way overlap proof written down. |
| G2 open countable-null localization | 350–750 | Most work is elementary levels/compactness/subtypes; the full theorem also packages the project's star-like shrinking API. Split it; not a single weak-prover task. |
| G3 disjoint compact pieces plus closed remainder | 180–380 | Mathlib-level once image local finiteness and boundary compatibility are separated. Suitable with the argument above. |
| G4 composition | 25–70 | Mathlib metric calculus plus the existing control lemma; 20 proof lines already compiled here. |
| Application, all three factors and final presentation/gluing | 650–1,250 | Cells/Cantor coverage, strict nesting/saturation, two nullity bridges, induced quotients, relative-set equations. Split coordinate/index lemmas from shrinking applications. |
| Total for repaired route | about 1,325–2,690 | Not a proof-completion claim; elaboration and API gaps can enlarge this range. |

The following elementary statements have **COMPILED SIGNATURES ONLY** in `dev/probe/LeafSignatures.lean`. No truth claim below is upgraded by that signature compilation. All four are **ARGUED TRUE** and suitable for a weak prover with the supplied plan. In the signatures, `open Set Topology` and `open Poincare4D Poincare4D.BingShrinking` are assumed.

```lean
-- G1: define compatible forward/inverse functions by choosing a cover member;
-- apply locally finite closed-cover continuity on both sides.
def closedCoverPasting : Prop :=
  ∀ {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ι → Set X) (S : ι → Set Y),
    (∀ i, IsClosed (R i)) → (∀ i, IsClosed (S i)) →
    LocallyFinite R → LocallyFinite S → (⋃ i, R i) = univ → (⋃ i, S i) = univ →
    ∀ e : ∀ i, ↥(R i) ≃ₜ ↥(S i),
    (∀ i j x (hi : x ∈ R i) (hj : x ∈ R j),
      (e i ⟨x, hi⟩ : Y) = (e j ⟨x, hj⟩ : Y)) →
    (∀ i j x (hi : x ∈ R i), (e i ⟨x, hi⟩ : Y) ∈ S j → x ∈ R j) →
    ∃ H : X ≃ₜ Y, ∀ i (x : ↥(R i)), H x = (e i x : Y)

-- Inject restricted large values into the original finite set; subtype distances agree.
def restrictedNullity : Prop :=
  ∀ {X Y : Type} [MetricSpace X] (f : X → Y) (S : Set Y),
    (∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite) →
    ∀ δ : ℝ, 0 < δ →
      (LargeFiberValues (fun x : ↥(f ⁻¹' S) => (⟨f x, x.property⟩ : ↥S)) δ).Finite

-- Separate top value; choose the tail in disjoint ordered reciprocal intervals.
def avoidingLevels : Prop :=
  ∀ (M : Set ℝ), M.Countable → ∀ B : ℝ,
    ∃ a : ℕ → ℝ, StrictAnti a ∧ Filter.Tendsto a Filter.atTop (nhds 0) ∧
      B < a 0 ∧ (∀ n, 0 < a n ∧ a n ∉ M)

-- Closed, disjoint parents and strict child containment exclude all frontiers.
def frontierSeparation : Prop :=
  ∀ {X ι κ : Type} [TopologicalSpace X] (R : ι → Set X) (T : κ → Set X),
    (∀ i, IsClosed (R i)) → (Pairwise fun i j => Disjoint (R i) (R j)) →
    (∀ k, ∃ i, T k ⊆ interior (R i)) →
      ∀ i, Disjoint (frontier (R i)) (⋃ k, T k)
```

Additional elementary pieces are already **COMPILED** in this scratch: `countable_nontrivial`, `factor_saturation`, `chart_in_band`, `relative_weaken`, the annular fixed-set calculation, strict child nesting/frontier disjointness, and the stronger G4. Their exact signatures and proofs are in the named files. They are review sanity lemmas, not a release artifact or instructions to dispatch new workers.

## Scratch execution and hash ledger

Only `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` was used for Lean. The supplied runner has Lean 4.35.0, 240-second and 8-GiB caps. Fresh successful runs took 5–26 seconds. Final compiled files contain no admitted proofs. Printed axiom checks for `compose`, `countable_nontrivial`, `chart_in_band`, `factor_saturation`, `core_composite_saturation`, `cell_child_strict`, and `frontier_misses_next` contain only a subset of `propext`, `Classical.choice`, `Quot.sound`. This is not an all-owned transitive supplier audit.

| Final scratch file | sha256 | Final run / exit |
|---|---|---|
| `dev/probe/Api.lean` | `7987a0b3d489bf70b691bca0de5d2edaa9494570e29b02fa7b458cfb75a71723` | `005-Api` / 0 |
| `dev/probe/Cells.lean` | `d52eb8b9a2016834e1d04000bf40bb71c9aeff96c877ba7c02edae7becb46af9` | `012-Cells` / 0 |
| `dev/probe/CountableAndLayers.lean` | `d3a883b766e5b233d54be2a53f75dd386c099ab104fbac04a5c1b191e9e8bcc7` | `009-CountableAndLayers` / 0 |
| `dev/probe/Frontier.lean` | `6fa06ee440f3e7f3bb70ea7d917e61e87be09a355b9e248bb2f2b0935b25afe0` | `014-Frontier` / 0 |
| `dev/probe/Imp.lean` | `56b71e38f32e4d5719ba9626a312292eec7c2373323cb545e900944471936513` | `002-Imp` / 0 |
| `dev/probe/LeafSignatures.lean` | `94dfce727ec0192efee1121fc1d1b32ebd3e8e27df728c279b58ca5d1755da8f` | `015-LeafSignatures` / 0 |
| `dev/probe/RelativeAndComposition.lean` | `c9aa10a842be06b63129b4b5d829ae7943c5b15054a1f419f8abe9b34646c771` | `007-RelativeAndComposition` / 0 |
| `dev/probe/Saturation.lean` | `369b91d7af715ac7a7c472e619f88dad16f810c920e19915e446f27eaf40c3b0` | `011-Saturation` / 0 |

Runner SHA-256: `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5`. The exact command for each non-import probe additionally passed `<stem>.olean`; Api and Imp used no output argument. Archives are under `dev/probe/runs/`; `RUN_LEDGER.json` records every archived source SHA and exit code.

Six fresh probes failed, one failure per affected file, followed by a success: 003 Api (nonexistent exploratory name), 004 RelativeAndComposition (positivity instantiation and unreduced composition), 006 CountableAndLayers (set-membership unfolding), 008 Saturation (destructuring cleared hA), 010 Cells (wordMap [] unfolding), 013 Frontier (incorrect helper name). Their exact failed drafts/logs remain archived. Automatic `sorryAx` dependencies printed for FAILED elaborations are not evidence and are absent from the successful corresponding checks. There were no timeouts or memory kills, and neither the three-failure-per-file nor fifteen-total-failure limit was reached. The preexisting 001-Imp success was not counted as a fresh review invocation.

`dev/probe/INPUT_HASHES.json` records a read-only source snapshot (144 files), including A/H frozen modules, SPECs/DAG, HR, P/TASK.md, and the relevant local supplier sources. It is a source snapshot, not a proof that each prepared imported object is source-bound. No official dependency rebuild was requested or performed.

## Freeze integrity

At entry, running `shasum -a 256 -c TARGET_FREEZE.sha256` **in A** returned 0, both targets OK. H's three frozen model files also passed their own manifest check. The initially recorded A target hashes were:

```
df8dd3ed265f6ab607cc098efedcb197bd39c53e164da4724305bea3e89f57b5  source/AnnularMajorantTarget.lean
edc7a571132efa160b348c45dfc3b5b5cc64fc0287f135417915a957ac9132c0  source/IdealTheorem81ReductionR2Target.lean
```

The final check and source-snapshot comparison are recorded immediately below after report generation.

Final verification at **2026-11-10T21:50:26.273812+00:00**: both A and H manifest commands returned **0**; all five frozen source files reported **OK**. All 144 snapshotted source inputs still matched their recorded SHA-256 hashes. All eight final scratch-source hashes matched the ledger, and every final scratch exit was 0. Details: `dev/probe/END_CHECKS.json`.
