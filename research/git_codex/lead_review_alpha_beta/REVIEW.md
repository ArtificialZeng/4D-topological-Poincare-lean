# Independent review of the actual α and β design packages

2026-11-13. LEAD-CX-REVIEW-ALPHA-BETA. Codex under Claude's lead.

| Package or connection | Verdict |
|---|---|
| α frozen code/model-design package | **PASS_WITH_SCOPE** |
| β frozen per-presentation package | **PASS_WITH_SCOPE** |
| Joint actual associated-design and marked common-quotient connection | **MAJOR** |

Both packages accurately expose their missing geometric producers. Their representative equations align. The current declarations require a shared geometric association and a chosen-data binding before they supply one actual common quotient for a Casson handle. The actual association `T ↦ S(T)` remains undefined on both sides. The original `poincare_4d_topological` remains INCOMPLETE.

## Evidence and scope

Every verdict, semantic assessment, proposed statement, source interpretation, ownership recommendation and size estimate below is **ARGUED**, unless explicitly labeled **COMPILED — ideal** or **COMPILED — actual**. Mechanical hash and receipt checks are labeled **ARGUED mechanical checks**. Compiled results refer to this review's scratch runners and their archived sources. The two prepared environments were used separately.

The created files are confined to `lead_review_alpha_beta`, including its `ideal_side/`. The reviewed files, prepared environments and configuration were preserved. No network, installation, sub-agent or Git mutation was used. No frozen target was proved. The handoff records the created-file hashes and failure counts. The proposed joint statement below received source-level review across the two environments. A combined Lean elaboration awaits the separately running environment-unification work.

Source abbreviations use the following files.

- **AT**, **AR**, **AQ**, **AS** are `ActualAlphaTreeTarget.lean`, `ActualAlphaRecognitionTarget.lean`, `ActualAlphaDesignQuotientTarget.lean`, `ActualAlphaSanity.lean` in `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_actual_alpha_design/source/`.
- **BD**, **BR**, **BC** are `ActualBetaDecomposition.lean`, `ActualBetaRecognitionTarget.lean`, `ActualBetaCommonQuotientTarget.lean` in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design/source/`.
- **CQ** is `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_collar_endpoint/source/CommonQuotientTarget.lean`.
- **F** is the supplied local `freedman1982.txt`. Printed pages and text-file line numbers accompany the substantive source comparisons.

## 1. Where the halves meet

For fixed `S` and `theta`, α defines the open carrier `A = designCarrier S`, the quotient `Phi = DesignSpace S`, and its projection `p = designProjection S`. Its full α equivalence relation uses both S and theta. AQ:52–59 asks for a proper quotient map f with

\[
 f(p(a))=q_\alpha(a),\qquad a\in A.
\]

β's meeting equation is exactly BC:22,

\[
 r(B.q(g(z)))=\mathrm{designToY}(z),\qquad z\in\Phi.
\]

The intended substitution is `designToY = f`. Then `r ∘ B.q ∘ g = f`, with `g` directed from the design into the retained Casson model and `r` directed from the β quotient to the chosen α target. The equations have the same direction. BC:20–21 additionally asks that g embed the entire supplied design onto `B.openDesign` and preserve its supplied collar.

| Object or quantifier | α side | β side | Required binding or correction |
|---|---|---|---|
| Actual tree and compactification | AT:48 takes T and `NoTerminalVertices T` | BD:20 takes `D : SBDefiningData T` | Supply one geometrically correct D for that same T and its marking. The archived β D type has weaker ancestor calibration. |
| Chosen associated code S | AT:34–38 supplies finite-prefix conditions and the top all-true branch | BD:20–38 contains no S field | Export the actual ordered six-stage association and bind this B to its readout S. |
| Disk choice theta | AR:31 and AQ:51 quantify over every fixed admissible theta | BD:25–29 stores independently indexed actual flat disks | Supply an index correspondence and equations transporting the theta-disks through the same design embedding. Matching names or cardinalities is insufficient. |
| Design space Phi | AQ:39–43 fixes `Quot (designWhGen S)` | BC:17 accepts an arbitrary topological Phi | Instantiate it with that exact open design quotient and its quotient topology. The actual compact design and its positive-frontier extension remain geometric outputs. |
| f versus a continuous map | AQ:55 returns a function f with `IsQuotientMap f` | BC:18 requires `C(Phi,Y)` | Package f using the continuity contained in its quotient-map certificate. This is an elementary representation adapter. |
| Y and qα | AR has a canonical quotient type and a separate existential metric realization, then universal clauses for exact metric quotient maps | BC:18 permits a topological Y. BR:25 and BC:38 require a metric Y | Choose one metric realization from α and retain its qα, topology and metric through all later data. |
| Quotient coordinate r | BC:22 chooses r for the design equation | BR:25 takes an already fixed r. BC:40 chooses r again for the consumer | Prove recognition for the identification's selected r, or provide an explicit transport theorem covering all realizations. Bundle the selected r in the shared output. |
| Design collar | AQ contains no chosen continuous design-collar map | BC:19 takes `OpenCollar T B.cut → Phi` and BC:21 matches B.collar | Construct it from p and a normalized collar contained in A. Its injectivity is a necessary condition, checked below. |
| Consumer handle and tree | α uses `Handle = D²_4 × int D²_4` | BC:37–39 uses `OpenHandle Q` for a possibly different Q | Supply the factor-radius normalization for Q and the actual T-to-Q root/marking comparison. |
| Protected collar | α fixes base norm at least 7/2 | β recognition fixes `range B.collar`. The consumer fixes `range P.collar` | Give exact containment/transport equations for the SAME chosen collar. Arbitrary supplied cuts do not give that containment. |
| Compactifications | α's AQ is the open design obtained after deleting the normal end | BD has a K-extension quotient and a separate `OnePoint B.Interior` quotient | Prove the compact design extension and the interior one-point comparison separately. Only the open Phi participates in BC's displayed meeting equation. |
| Logical shape | α universally specializes to every qualifying S and theta | β's targets are propositions on a supplied B and supplied maps | Select one actual B/S/theta jointly, then apply α's universal specialization to those choices. β declares no universal theorem about arbitrary B. |

The collar mismatch is quantitative. Under normalized base coordinate `b ↦ 4b/R`, α's protected collar corresponds to `‖b‖ ≥ 7R/8`. A valid consumer cut `R/2` admits points of base norm `5R/8`, whose normalized norm is `5/2`. Such points lie below the protected threshold `7/2`. A smaller compatible collar or a proved transition extension is therefore an explicit geometric obligation. Alpha SPEC already records this limitation.

### One shared meeting statement to freeze

The following is an exact proposed output contract in mathematical notation, **ARGUED** across the separate overlays. Its geometric association prerequisite is expanded in section 2.

Fix one actual tree T and compactification D, its associated code S with `IsCantorTreeCode T S`, one admissible theta, and a fixed metric exact α quotient `qA : H4 → Y`. Fix one source design map `f : C(DesignSpace S,Y)` satisfying the AQ representative equation, and a placement `P` on a domain X with a marked model homeomorphism `m : X ≃ D.Retained`. Let `nu : OpenHandle Q ≃ H4` be the fixed radius normalization for the consumer tree Q.

The actual realization/common-quotient producer must output one B, one embedded `g : DesignSpace S → D.Retained`, one `r : B.Space ≃ Y`, and compatible collar maps `c : OpenCollar T B.cut → DesignSpace S` and `delta : OpenCollar Q F.cut → OpenCollar T B.cut`, with all of these equations and properties on those same choices,

\[
\begin{aligned}
 &\operatorname{range}(g)=B.\mathrm{openDesign},\qquad g(c(v))=B.\mathrm{collar}(v),\\
 &r(B.q(g(z)))=f(z)\quad\text{for every }z,\\
 &m(P.\mathrm{collar}(u))=B.\mathrm{collar}(\delta(u)),\\
 &f(c(\delta(u)))=q_A(\nu(u)),\qquad \nu(u)\in\mathrm{protectedCollar},\\
 &\mathrm{actualBetaRecognitionTarget}(B,r).
\end{aligned}
\]

The accompanying realization fields must identify B's disks and gap incidences with the selected S/theta, as described below. Define `qα = qA ∘ nu` and `qβ = r ∘ B.q ∘ m`. The displayed equations then give exactly CQ:35,

\[
 q_\alpha(u)=q_\beta(P.\mathrm{collar}(u)).
\]

Source transport through nu and m gives the relative-majorant statements on the indicated collar images. Quotient-map certificates come from the exact α quotient, `B.quotient_q`, r and m. This is the single matched statement that connects the present two halves to `CommonQuotientInput P Y`. A direct proof of the two exact collar equations could replace delta, provided it retains the same chosen maps and protected-set inclusion.

This formulation chooses one actual design. Beta SPEC:134–141 uses a “choice-independent” heading, while SPEC:165–169 and Alpha SPEC explicitly allow preserving the same choices. For this consumer the same-choice formulation above suffices. A quotient-invariance theorem for all possible geometric choices would add another result.

## 2. The missing association T ↦ S(T)

β also needs the association and leaves it open. BD:20–38 supplies a closed image, disks and a collar. It has no word-indexed six-stage labels, S code, ordered sibling embeddings or heightwise realization fields. BC takes Phi and f as external parameters. Beta PROOF_DAG B1–B3 explicitly lists the missing association, coherent design embedding and transported disks. Alpha's repeated-tree witness supplies only a combinatorial code.

Freedman's source requires all three constraints on the associated tree, followed by coherent nested embeddings. The ordered sibling-tail constraint is F:1790–1797, p.399. The inductive construction is F:1801–1820 and the shared-first-`6(n+1)`-stages/normalized-boundary condition is F:1822–1832, p.400. The extension of the design into K occurs at F:1950–1989, p.403. The open embedding and transported disks appear at F:2022–2085, pp.405–406.

A faithful association statement must take existing types for T, a geometric S–B presentation/compactification D, and supplied controlled six-stage reembedding data of the placement lane. Its output must include the following concrete data.

1. For every Cantor word e, a finite ordered family of six-stage tower packages, ordered standard sixth-stage generators, and bijections identifying child components with those generators.
2. A `CantorTreeCode S` and its `IsCantorTreeCode T S` proof, with equations identifying `pathDesignOf S e` with those packages through depth `6*(e.length+1)`. The all-true branch retains the original marked T.
3. For each upper sibling, the ordered embedding of its lower sibling's eventually-all-true tail compactifications into that upper six-stage package, with the source attaching and spine controls supplied by the controlled placement. These must be actual maps with boundary/order equations.
4. Coherent nested embeddings over Cantor branches into the same K, agreeing on the first `6(n+1)` stages when n digits agree, and preserving the negative marking. Finite-region containment alone does not give the required continuity at the limiting design points.
5. The open design realization g, the compact extension and frontier correspondence, and a selected admissible theta whose model disk maps descend and transport to B.disk through g, with a specified disk-index bijection, hole/gap-boundary equations and upper-diagonal support control.
6. The actual collar normalization and the same chosen-data meeting output from section 1.

Thus the intended logical statement is existence of **one such concretely marked family for each supplied genuine source presentation and controlled reembedding supplier**, with S, theta and B among its outputs. “Associated T S” as an unconstrained Prop would leave the main mathematical content unspecified. There is also no currently defined map from LevelTree alone to the entire required geometric family.

**ARGUED ownership recommendation.** The actual compactification/design-realization lane should own the geometric association together with the controlled placement supplier under Claude's allocation. The β lane already owns the K, gap and actual-disk objects that this statement consumes. The α lane should own the combinatorial readout comparison and code-to-path/disk specialization. A shared frozen statement package needs both authors' types. The full geometric producer has size **L / DESIGN-OPEN**. Its scope should remain visible alongside the finite combinatorial task.

## 3. Frozen-target assessment and degenerate attempts

The table assesses mathematical statements at the scope actually declared by their authors. A per-instance Prop may be false for a malformed choice of its parameters. The tests below rule out promoting such an obligation to an unrestricted existence theorem.

| Frozen module / named target | Verdict | Assessment, ARGUED except marked checks |
|---|---|---|
| AT `treePathDesignOfTarget` | **PASS_WITH_SCOPE** | A plausible finite-prefix-to-path/separated-disk statement with a universal clause over the selected code. **COMPILED — ideal** repeated and genuinely varying-sign codes give nonempty combinatorial examples. The ordered geometric association is outside this target. |
| AR `actualAlphaRecognitionTarget` | **PASS** | Direct specialization of the proved ideal endpoint to `pathDesignOf S` and the same admissible theta, followed by constant-majorant extraction on a supplied protected collar. The complete target proof was left to its author. |
| AQ `actualAlphaDesignQuotientTarget` | **PASS_WITH_SCOPE** | A concrete open-design descent/representative/properness obligation. Its seam-inclusive relation and onto restriction require the proposed topology proofs. No counterexample was found in this review. Actual K realization remains a separate requirement. |
| BD definitions and six sanity lemmas | **PASS_WITH_SCOPE** | The relation is computed from connected components of the whole augmented support. **COMPILED — actual** all six sanity statements pass the dependency audit. A full-design image substitution still type-checks, so the record requires external actual-design provenance. |
| BR `betaCollarSeparationTarget` | **PASS_WITH_SCOPE** | Exact per-presentation disjointness. **COMPILED — actual** it implies collar injectivity in the quotient and fails whenever a collar point equals a point of a stored disk. |
| BR `actualBetaRecognitionTarget B r` | **PASS_WITH_SCOPE** | Properness and the exact source-majorant relative approximation required by the consumer. It assumes a metric realization of the β quotient. The actual instance and its geometric control remain open. **COMPILED — actual** recognition forces q to be injective on the supplied collar. |
| BR `betaSphereControlTarget` | **PASS_WITH_SCOPE** | An existential sphere-coordinate/countable-null/nowhere-density/regular-set output. Producing the target sphere identification requires the actual quotient comparison and source-interior theorem. The separate fine-localization/splicing implication is still missing. |
| BC `actualBetaDesignIdentificationTarget` | **PASS_WITH_SCOPE** | Correct whole-design equation and direction, with embedding g as output. Its arbitrary Phi/f/collar parameters require the shared binding in section 1. **COMPILED — actual** the target forces designCollar injective and fails for a constant design collar. |
| BC `actualBetaToCommonQuotientTarget` | **PASS_WITH_SCOPE** | Exact β half for the fixed placement P and supplied qα. It demands the full-collar equation as output. **COMPILED — actual** a constant qα fails on a collar with distinct points. The actual qα must come from the normalized α realization. |

No new circular theorem was found. The existential g/r, sphere coordinates and recognition properties occur in unproved output obligations. The six β sanity lemmas establish the exact quotient relation and designated singleton fibers. Their proofs do not supply properness, a metric quotient, the design association or relative recognition.

### Compiled diagnostics

**COMPILED — ideal**, `AlphaChecks.lean` run003.

- The repeated unary code is nonempty at every word. The fork code satisfies the finite-prefix requirements and gives different path sets over `[false]` and `[true]`.
- For fixed admissible theta, any exact α quotient is injective on the protected collar. This necessary condition uses the accepted `idealTheorem81_holds` and its exact collar equation.
- Any function on `DesignSpace S` respects the generating design relation.

**COMPILED — ideal**, `AlphaDegenerate.lean` run005. The explicit handle points `(4,0)` and `(-4,0)` are distinct protected points. A constant map to PUnit cannot satisfy `IsAlphaQuotient` for an admissible design.

**COMPILED — actual**, `BetaChecks.lean` run004. Given any B, updating `design` to all of K preserves every raw `BetaPresentation` field. The unexplored set becomes empty and support becomes precisely the union of the stored disks. This is a conditional malformed-image witness on a supplied B. It gives no construction of a genuine D/B pair. The same file checks the collar and design-collar injectivity conditions.

**COMPILED — actual**, `BetaDegenerate.lean` run007. Every supplied B has two concrete distinct collar points with the same base boundary coordinate and normal coordinates 0 and `normalRadius/2`. A constant map from that collar into PUnit violates the design-identification target. For any supplied placement with two distinct collar parameters, a constant qα violates the full common-quotient target. The exact relative equations and embedded collar yield the contradiction.

A complete geometric `BetaPresentation` instance and a full sphere-control countermodel were beyond these supplied inputs. The per-presentation truth of those targets remains a geometric task. The degenerate results identify necessary conditions and the raw record's provenance boundary.

## 4. What idealTheorem81_holds supplies

**ARGUED from the exact supplier type, inspected in the ideal environment.** `idealTheorem81Target` already quantifies over every path design P and theta satisfying `AdmissibleDesign P theta`. It supplies metric quotient existence, a canonical quotient recognition fixing the protected collar, and properness plus relative arbitrary-positive-source-majorant approximation for every metric exact quotient realization.

Substitute `P = pathDesignOf S` and retain the same theta. The first two clauses of AR are the corresponding supplier clauses. For AR's last collar-approximant clause, apply the relative approximation with majorant 1 and use the supplied inclusion `range i ⊆ protectedCollar`. This requires only specialization and extraction. S(T)'s existence alone still needs the code-to-path/separated-disk certificate or an independently supplied admissibility proof for the chosen theta.

**COMPILED — ideal** the supplier is imported from `IdealTheorem81` with exact type `idealTheorem81Target`. The 56-owned audit verifies that binding. This review used it only for the necessary protected-collar conditions.

For the actual Casson conclusion, the remaining steps are the geometric association/heightwise comparison, the quotient identification r, the marked radius/collar comparison and β recognition. The α model theorem needs no new Edwards shrinking theorem for this specialization. β's route still requires its source-interior and quotient-interior identifications, the sphere-map comparison, actual gap⁺ diameter control and nowhere density, and the relative arbitrary-majorant decompactification/splice. F:2297–2349, pp.412–413, describes those separate applications.

The older threading review's 13-link ledger should now credit the proved full ideal-handle theorem on its literal model and the official collar consumer. Its actual design/common-Y link 5 and β recognition link 7 remain open. The common input can support its extraction/composition links once the selected maps and collar equations have been supplied. Finite/root comparisons remain inputs to the geometric realization work.

## 5. Findings by severity and fixes

| Severity | File and line | Finding | Concrete fix |
|---|---|---|---|
| **HIGH, joint interface** | AT:34–38, AQ:49–59, BD:20–38, BC:17–22 | The common actual S/theta/Phi tuple has no typed geometric producer. β's parameters can denote a different design, while its raw image record admits the full-design substitution. | Freeze the concrete ordered association/readout and the marked shared meeting statement above. Bind actual disks and gap incidences to the selected theta through actual maps. |
| **HIGH, marked consumer** | AR:35–38, BC:19–21, BC:36–44, CQ:29–38 | The protected model collar, B.collar and P.collar have separate domains and cut/radius choices. The consumer can use Q different from T. | Fix the radius normalization, marked model m and collar transport or valid window/extension. Retain exact equations on the chosen full consumer collar. |
| **HIGH, β recognition bridge** | BR:30–46, Beta PROOF_DAG B6–B10 | Sphere-control output and the actual relative source-majorant recognition target lack a proved implication. Actual interior and one-point target comparisons are still required. | Freeze the exact proper interior/compactification comparison and a relative fine-localization/splicing lemma, with the maps and collar fixed. Prove its geometric inputs separately. |
| **MEDIUM, selected realization** | AQ:55–59, BC:22, BR:25, BC:40 | Identification and recognition use separately bound or existential r values. Alpha's f is returned as a function while β expects a continuous map. | Bundle one f/r choice with its quotient-continuity certificate and recognition proof, then reuse it in betaOnPlacement. |
| **MEDIUM, dependency version** | BD:1 and Beta SPEC:177–193 | β uses the archived weaker PlacementGeometry ancestor. Its K formulas match the documented version, while later framing/spine fields are absent. | Have the already running environment/dependency reconciliation provide the reviewed stronger object or an explicit comparison, then rebuild the affected statement package. Preserve these frozen files. |
| **LOW, scope wording** | Beta SPEC:134–141 versus 165–169 | “Choice-independent” wording adds ambiguity to a pipeline that can preserve one chosen associated design. | Describe the chosen-data common quotient and keep any all-choice invariance theorem as a separate result. |

## 6. Three next bounded tasks in order

These are **ARGUED recommendations to Claude** with the requested size classes.

1. **Freeze the shared actual association/readout and meeting contract.** Size **M for the statement package, with the geometric producer DESIGN-OPEN/L**. Existing inputs are LevelTree, the S–B defining/placement interfaces, `CantorTreeCode` and its finite-prefix predicate, the explicit alpha carrier/quotients, `BetaPresentation`, and the collar consumer. Start with one genuine source presentation and supplied controlled reembedding data. Define ordered finite package/generator maps, sibling-tail embedding and coherence fields, then export the same S/theta/B/g/r/collar tuple. Compile the joint port once the lead's common environment is available. A source Theorem5.1 producer and the full Theorems5.2–5.3 realization remain deep inputs.
2. **Prove the bounded α model adapters against the frozen targets.** Size **M overall**, with the recognition specialization **S ≤300**. Existing inputs are vertex-path length/injectivity/first-different-port laws, generic separated-disk existence, `idealTheorem81_holds`, and quotient/chart topology suppliers. First prove the universal coherent-code readout with six-step depth, then the seam-inclusive design descent/onto/proper map, retaining the selected theta. The recognition extraction uses the existing theorem. These results make the alpha half reusable for whichever code the actual producer selects.
3. **Freeze and attack one β sphere-to-relative-majorant bridge.** Size **M ≤1500 for the generic conditional bridge**, while actual gap geometry remains **L**. Existing inputs are the explicit β relation and sphere quotient, `betaSphereControlTarget`, the source/target compactification APIs, imported relative sphere shrinking, proper-map tools and `RelativeMajorantApproximation`. State the commuting interior/one-point comparison, properness and closed regular collar conditions explicitly. Derive arbitrary positive source-majorant approximation after removing infinity and splicing on that same collar. The actual association, gap⁺ control, sphere identifications and the consumer's collar transport remain separate producer obligations.

## Verification

**ARGUED mechanical checks.** Both `TARGET_FREEZE.sha256` files passed before source inspection. All six frozen files and the α sanity module match their latest successful official source snapshots, receipts and selected objects in the respective prepared environments. The β-selected `PlacementGeometry.olean` matches its archived receipt and snapshot. The current ancestor source has a different hash, as its SPEC documents. `dev/probe/INPUT_CHECKS.json` records the exact bindings.

**COMPILED — ideal**, run004, replayed the author's throwing safety/provenance audit for **56 owned declarations**. **COMPILED — actual**, run005, independently enumerated **73 owned declarations**, checked all six sanity lemmas and printed all five per-instance target definitions. Both audits accept only `propext`, `Classical.choice`, `Quot.sound` as transitive axioms and reject disallowed owned implementations. The actual audit prints Lean version 4.35.0.

All Lean invocations used the authorized `dev/probe/run.py` from the correct environment. No official review builds were needed, so the review created no official receipts. All failed probes are preserved. No module reached either failure limit and no watchdog terminated a run. Scratch compilation and imported-declaration audits cover the explicitly stated claims.

### Current scratch sources

| Environment | Source | SHA-256 | Final exit |
|---|---|---|---:|
| actual | `dev/probe/BetaChecks.lean` | `f2e6760f2607aa8d85420b216aa13cd05a2fa111107d4ff3da80d37a38e8241c` | 0 |
| actual | `dev/probe/BetaDegenerate.lean` | `459ef25811514c2fe537d8cd32a1f2829970f158f193474f4bb5b584f50bd547` | 0 |
| actual | `dev/probe/BetaSafety.lean` | `4e16df0479eada4631f88209391bade2575b37a5be11dfa3627fde4ce4083345` | 0 |
| ideal | `ideal_side/dev/probe/AlphaChecks.lean` | `62a0487528a673070072feadc0044c38d82660045f04346027d0d7ddb2f27032` | 0 |
| ideal | `ideal_side/dev/probe/AlphaDegenerate.lean` | `eaabdcb0a05992f63fedd0e008ce3bb63696b7c5494dbef6240ada69f5830c29` | 0 |
| ideal | `ideal_side/dev/probe/AlphaSafety.lean` | `3b3683adc2d5529575c9eecea61573473fbd9849b59382a08b394f04cb7169e7` | 0 |

### Every archived probe attempt

Each source snapshot and log is preserved in the listed environment under `dev/probe/runs/<run>/`. Exit 1 rows are failed attempts and are excluded from passed claims.

| Environment / run | Snapshot SHA-256 | Exit | Disposition |
|---|---|---:|---|
| `actual/001-Imp` | `c76c82c8cb004ae83410a5e1a28bc168aaaf298b1bfd5989cff624a3efab2a83` | 0 | Lead-prepared import check. |
| `actual/002-BetaChecks` | `322447cc081e829b09d3c55bb78fc39f983432f6981fd89c3c495f7c4f00ad65` | 1 | Full-design substitution and necessary injectivity conditions. Two earlier attempts failed on empty-index union simplification, then corrected. |
| `actual/003-BetaChecks` | `1c6b9baec2a98a17547338468ced7dc4754aa59dbbb24c1ceb2cb22841271c16` | 1 | Full-design substitution and necessary injectivity conditions. Two earlier attempts failed on empty-index union simplification, then corrected. |
| `actual/004-BetaChecks` | `f2e6760f2607aa8d85420b216aa13cd05a2fa111107d4ff3da80d37a38e8241c` | 0 | Full-design substitution and necessary injectivity conditions. Two earlier attempts failed on empty-index union simplification, then corrected. |
| `actual/005-BetaSafety` | `4e16df0479eada4631f88209391bade2575b37a5be11dfa3627fde4ce4083345` | 0 | 73-owned safety/provenance and six-sanity audit. |
| `actual/006-BetaDegenerate` | `5fb620c57c88f321c77e956119288b483d47b0a1a103d5efa138f7639457150b` | 1 | Concrete distinct collar points, constant design-collar and constant-alpha obstructions. First attempt had a PUnit universe mismatch, corrected. |
| `actual/007-BetaDegenerate` | `459ef25811514c2fe537d8cd32a1f2829970f158f193474f4bb5b584f50bd547` | 0 | Concrete distinct collar points, constant design-collar and constant-alpha obstructions. First attempt had a PUnit universe mismatch, corrected. |
| `ideal/001-Imp` | `f14726c836b216d09a93e06aa423ef8288460d7343c9a70c31c92d69bd6f4d1e` | 0 | Lead-prepared import check. |
| `ideal/002-AlphaChecks` | `698655f58d46d9f7b97b20fafa36abe32fb2158781527fed05cb0af6191df8d8` | 1 | Necessary collar condition and nonempty/varying code checks. First attempt used Quot.sound for an equivalence closure, corrected with Quot.eqvGen_sound. |
| `ideal/003-AlphaChecks` | `62a0487528a673070072feadc0044c38d82660045f04346027d0d7ddb2f27032` | 0 | Necessary collar condition and nonempty/varying code checks. First attempt used Quot.sound for an equivalence closure, corrected with Quot.eqvGen_sound. |
| `ideal/004-AlphaSafety` | `3b3683adc2d5529575c9eecea61573473fbd9849b59382a08b394f04cb7169e7` | 0 | 56-owned throwing audit replay. |
| `ideal/005-AlphaDegenerate` | `eaabdcb0a05992f63fedd0e008ce3bb63696b7c5494dbef6240ada69f5830c29` | 0 | Constant alpha quotient rejected on explicit protected points. |

### Frozen and sanity module bindings

| Side and module | Source SHA-256 | Author receipt | Exit |
|---|---|---|---:|
| alpha `ActualAlphaTreeTarget` | `7996f642f93d710fde94ec8c76ca15037eeac761d1ed9c99064e1775f20bc77e` | `ActualAlphaTreeTarget-001.json` | 0 |
| alpha `ActualAlphaRecognitionTarget` | `d68843b73718aeaa8fb307c256c0a7a94aadbe30f53f55898a2b2551cebeb1ed` | `ActualAlphaRecognitionTarget-001.json` | 0 |
| alpha `ActualAlphaDesignQuotientTarget` | `1864fc2ae1f652b2e1088eebe5b8225e686ac47c8af058fdf6b12fd7eb396c6c` | `ActualAlphaDesignQuotientTarget-001.json` | 0 |
| alpha `ActualAlphaSanity` | `fbbb717c8ea00aa4b89f5d4776b0006631bc2ac16291cce09dc718146c4669a0` | `ActualAlphaSanity-001.json` | 0 |
| beta `ActualBetaDecomposition` | `f59052e6459438fc091a7e074aa10bb8df45e92efd1fcfdb6b3e88fd49a6e6b3` | `ActualBetaDecomposition-001.json` | 0 |
| beta `ActualBetaRecognitionTarget` | `cb7a2e27b2e60f45f6910dc738070c95b22186f896471f8f45f1852c360d63ce` | `ActualBetaRecognitionTarget-001.json` | 0 |
| beta `ActualBetaCommonQuotientTarget` | `a0426b68ae91c8d791ca7b2d928c5df43577ff1483319e67fba759315038291b` | `ActualBetaCommonQuotientTarget-001.json` | 0 |

The actual environment selects the archived PlacementGeometry object with SHA-256 `1c3d3b6975c2a47da8ade7cb7f637e12f4348258e3b8f3057f9fe0e84e5339a2` and source-snapshot SHA-256 `0ec8d8127187badc30ba158e5847fbf56ddcc830fa2380a21d35faf39d03ffa4`. Its current upstream source SHA-256 is `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc`. These versions remain explicitly distinguished in this review.

**ARGUED mechanical final checks.** Both freeze manifests pass again for all six target files. All seven reviewed module sources, immutable snapshots, selected objects and official receipts match. Every current reviewer Lean file matches its final successful scratch snapshot. The combined association/meeting statement remains a cross-environment ARGUED contract. The geometric producers and original Poincare theorem remain open.
