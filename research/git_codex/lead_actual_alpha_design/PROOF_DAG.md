# Branch-dependent alpha: proof DAG and scope

2026-11-13. Statement-only phase. All three frozen propositions below remain UNPROVED in this scope. Small sanity lemmas do not prove them. The ideal whole-handle theorem is already proved and accepted; its older open-status comments are historical. No original Poincare completion is claimed.

## 1. Nodes and the geometric boundary

```mermaid
flowchart TD
  T[Actual geometric CH with signed tree T] --> G[Theorems5.1/5.2: ordered associated S and nested realizations OPEN]
  G --> S[Chosen CantorTreeCode T S]
  S --> A[treePathDesignOfTarget: path system plus separated disk family OPEN]
  A --> D[Same chosen theta and AdmissibleDesign]
  I[Accepted idealTheorem81_holds] --> B[actualAlphaRecognitionTarget OPEN specialization]
  D --> B
  S --> C[Explicit carrier A_S and seam-inclusive Phi_S]
  D --> Q[actualAlphaDesignQuotientTarget OPEN]
  C --> Q
  Q --> F[Proper alpha-side Phi_S to Y map]
  G --> R[Heightwise actual/ideal realization OPEN]
  C --> R
  R --> Beta[Actual beta design embedding and gaps-plus quotient OPEN]
  F --> Common[Same marked common Y and collar equality OPEN]
  Beta --> Common
  B --> Common
  Common --> Consumer[CollarEndpoint.ofCommonQuotient in terminal overlay]
```

The candidate code-existence clause of (a) is NOT node G. A repeated tree is a valid combinatorial witness; it need not be the associated geometric S(T). The universal clause over every coherent S is necessary so the future geometrically selected code can be used. Neither code coherence nor the full alpha recognition conclusion is being used as an arbitrary replacement for the ordered S–B embedding condition.

The actual geometric source tree and the six-stage tower tree in the threading consumer can differ. The standard-handle normalization and actual collar comparison must refer to the correct tree/radii. The two Mathlib overlays cannot be mixed in this environment; no terminal import was attempted.

## 2. (a) treePathDesignOfTarget

Definition module: `source/ActualAlphaTreeTarget.lean`. Input is `T : FiniteBranchingPlumbingTower.LevelTree` with the explicit no-terminal-vertices predicate; the universal clause also has a finite-prefix coherent word-indexed code S. P is the literal range of vertexPath(S.tree e) at depth6*(|e|+1), not an unspecified successful path system.

Proposed proof modules after review:

| Work | Existing supplier / new step | Estimate |
|---|---|---:|
| Finite-level matching and ancestors | `IdealAdapter.vertexPath_length`, `vertexPath_injective`, `vertexPath_diff`, `vertexPath_succ` in `IdealTreePaths`; obtain a prefix at smaller depth via children/parent recursion and transport membership using PrefixMatches. | 100–200 lines |
| Code-to-IsPathDesign | Finiteness from finite Vertex; ext removes exactly six steps; anti from vertexPath_diff in the ONE tree read at e; root length is6. Ancestor properties across e are NEW, not supplied by the repeated treeDesign theorem. | 100–220 lines |
| Nonempty levels | Inductively choose a successor port0 using NoTerminalVertices and children.symm. Witness every pathDesignOf S e and prove no empty paths from positive length. | 40–90 lines |
| Separated disks | `IdealDesign.IsPathDesign.isRelDesign_relBelow` and `idealPathDesign_holds` in `IdealPathDesign`; `idealDiskSep_holds` / `exists_isDiskFamily_sep` in `IdealDiskSep` supplies family and hatch separation for any positive rho. Bundle exact AdmissibleDesign. | 35–80 lines |

The generic `idealDiskFamily_holds : idealDiskFamilyTarget` is in `IdealDiskFamily`; it treats all path designs. Use the separated supplier rather than assuming it also gives IsDiskSep. The old uniformDesign theorem and adapter treeDesign proof are consistency checks/reusable list arguments, not branch-code constructors.

Every mathematical hypothesis is explicit: no-terminal T comes from genuine infinitely extendable CH provenance; S prefix/top/continuation data comes from a chosen associated labelling's combinatorial readout. The latter extraction from actual geometry is not an existing Lean theorem. A repeated-code sanity witness establishes non-vacuity of the combinatorial interface only. It must never be reported as Theorem5.2.

## 3. (b) actualAlphaRecognitionTarget

Definition module: `source/ActualAlphaRecognitionTarget.lean`.

Reuse `Poincare4D.IdealHandleModel.idealTheorem81_holds : idealTheorem81Target` from module `IdealTheorem81`. Apply it to pathDesignOf S and the SAME supplied theta whose AdmissibleDesign certificate (a) produces. Retain metric realization existence, canonical quotient recognition, universal properness and relative source-majorant approximation. Choose the constant positive majorant1 for the alpha approximant on a supplied collar parametrization i, using range i ⊆ protectedCollar for exact equality.

Estimate: 30–80 lines, one module. This is a specialization/extraction, not a new shrinking argument. No Step3 or annular-majorant hypothesis belongs in the final signature now that the ideal theorem is proved. Hypotheses S-code and NoTerminalVertices tie the statement to the selected geometric schedule; AdmissibleDesign is an independently constructed geometry input from (a), not a recognition assumption.

The additional collar containment hypothesis is exactly a check on the normalization/selected window. It is not a proof of arbitrary collar extendability, not supplied by pair standardness alone. A terminal-side adapter must convert radius4 coordinates to the actual R,N and compare the exact selected marking.

## 4. (c) actualAlphaDesignQuotientTarget

Definition module: `source/ActualAlphaDesignQuotientTarget.lean`. This is the alpha HALF of link5, not an actual Casson-space quotient identification. A_S is a closed subset of the literal handle obtained by deleting interiors of the central cell and the diagonal holes. Wh in Phi_S includes the retained inner height0 seam; using only the open annular chart would omit its Wh classes. The top endpoint1 is still deleted.

Proposed proof split:

| Work | Existing supplier / new step | Estimate |
|---|---|---:|
| Carrier/seam geometry | Frozen polar chart facts and our seam sanity; `idealHoles_holds`, `idealDiskHoles_holds`, `idealWhDisks_holds`; prove each hole frontier is in A_S, central frontier misses all hole interiors, protected collar lies in A_S. The basic closedness of A_S is already a small sanity lemma. | 120–250 lines |
| Representatives for every alpha class | `HandleKernel.class_shape`, `HandleCompactRelation` and endpoint invariance in the accepted quotient-topology proof; central classes have boundary representatives; an interior-hole point is alpha-related to a frontier point; points not in these interiors already lie in A_S. Do not assume all nontrivial classes are disjoint independent sets: use the generated relation. | 100–230 lines |
| Descent and topology | `designWhGen` is contained in restricted HandleAlphaRel, including height0 via the central-cell generator. Quotient descent constructs f with exact representative equation. q|A is proper by closed restriction and onto by previous step, hence quotient. Quotient-map composition gives f quotient; image under designProjection of compact preimages gives properness of f. Kernel equation follows from q's exact kernel. | 130–280 lines |

Estimate total: 350–760 lines in 3–5 modules. No whole-handle recognition is assumed to define Phi or f. One can consume `handleQuotientTopology_holds` from module `HandleQuotientTopology` for the needed proper metric q; (b) also supplies it. The target is universal over every metric realization, so beta can choose one common metric Y without changing theta or the quotient map's meaning.

No target here assumes `Phi_S` embeds into the actual CH. The geometric beta producer must construct g and q_beta for the same code and disks and prove `q_beta ∘ g = f`, including the attaching/collar equation and central behavior. That comparison cannot follow from quotient uniqueness alone, because the two geometric kernels have yet to be identified.

## 5. Actual associated-code and heightwise realization still to formalize

Freedman Theorem5.2's ordered sibling-tail reembedding, Theorem5.3's nested compactifications, and their relation to the actual zero-framed geometric CH are genuine open producers. They cannot be replaced by an arbitrary relation parameter named Associated, a record field asserting actual alpha recognition, or the constant code. Their formal statement needs the beta lane's actual compactification/design objects, which are not available as compatible imports here.

For a faithful future extension, the producer must export the chosen S code and identify its finite labels with the actual ordered six-stage tower packages; identify the all-true branch with original T; provide actual embeddings of sibling tails with boundary/order control; and identify the heightwise tubes/disks/gaps with this code's ideal realization. The accepted `actualIdealRootComparison_holds` in `ActualIdealRootComparison` and `rootDecomposition_holds` in `DesignDecompositionRoot` supply per-tree 3D/root quotient comparisons with markings. They do not give a continuous family over Cantor height or the disk/gap/central comparison. Reuse their finite supported families and exact tube laws in a NEW coherent heightwise construction.

Estimated additional realization work: at least several substantial modules, plausibly 1500–4000 lines if the actual S–B compactification and controlled reembedding data already exist; there is no defensible finite upper estimate for the missing geometric producers from the current interface alone. This is outside the easy specialization (b). The present statement freeze does not claim this gap is removed.

## 6. Hypothesis ledger and review priorities

| Hypothesis | Supplier or status |
|---|---|
| LevelTree T and NoTerminalVertices T | Geometry of the actual infinite zero-framed CH; no-terminal formula matches CandidateTargets but those incompatible objects are not imported. |
| IsCantorTreeCode T S | Pure finite-prefix data. Repeated and genuinely nonuniform-sign code sanity witnesses exist. Extraction for the actual associated S(T) remains an open geometric readout, not an accepted theorem. |
| Positive rho below the gap widths | `leftEndpoint_lt_rightEndpoint`, choose half their difference. |
| IsPathDesign/no empty paths/nonempty P | New code-to-path proof in (a). |
| Disk family and IsDiskSep | Existing generic `idealDiskSep_holds`, after (a)'s combinatorics. |
| AdmissibleDesign P theta | Output of (a), existing predicate; does not mention recognition. |
| IsAlphaQuotient S theta q | Genuine quotient topology/exact kernel for the particular q. Existence/properness supplied by accepted ideal theorem and quotient topology. No ABH is assumed. |
| Collar parametrization image in protectedCollar | Geometric normalization/window comparison, an explicit source-set inclusion. No universal producer from arbitrary prescribed collars is claimed. |

Independent review should first check (1) whether the proposed code is an adequate combinatorial readout of the actual S(T) and exactly which association/realization data remain outside it; (2) the six-stage indexing and seam-inclusive carrier/Wh quotient; (3) whether the marked common-target and collar equations meet the beta and terminal contracts without an arbitrary collar-normalization inference.

Stop at the frozen-statement review boundary. No theorem asserting any of the three frozen targets is supplied.

## 7. Final beta-side interface observation

The beta SPEC was absent when item1 finished, then became available before final freeze and was read. Its `ActualBetaCommonQuotientTarget.lean` exports the proposed per-instance `actualBetaDesignIdentificationTarget` with embedding g as an OUTPUT and a quotient homeomorphism r satisfying `r(B.q(g z)) = designToY z` for all design points, together with marked collar equality. This is compatible in shape with our target(c), subject to proving the actual S/tree/geometric provenance and identifying the same theta. No mathematical agreement or proof across overlays is inferred from the matching formulas. No such import was attempted.
