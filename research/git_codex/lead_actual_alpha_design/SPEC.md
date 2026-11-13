# Actual-tree alpha design — phase 1 statement specification

2026-11-13. Definitions and frozen statements for independent review; no proofs of the frozen statements in this phase. The accepted ideal Theorem8.1 is a supplier. The original Poincare theorem remains INCOMPLETE.

## 1. Source, choices, and the branch-dependent input

Primary source F is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`; line numbers below refer to that file, printed pages are separate. The adapter's tree type is `Poincare4D.FiniteBranchingPlumbingTower.LevelTree` (`stable435/formal/Poincare4D/BranchingData.lean:12–23`): finite level widths, root width one, kink counts, full sibling sign functions and the children equivalences. A tree can vary at different vertices even in the old adapter. The missing variation is between different Cantor cells, not merely between vertices of one tree.

F:1753–1760, p.398, constructs a dyadic bookkeeping tree S(Q), whose finite edges are Cantor words. F:1774–1789, p.399, labels each edge by an ordered finite union of six-stage towers. The number of components in a child package equals the number of ordered sixth-stage generators of its parent; each infinite Cantor branch determines a possibly different signed tree Q_c. The all-2 branch is the original Q. F:1790–1797 adds a substantive THIRD condition: the lower sibling's eventually-all-2 tail must embed into the upper sibling's six-stage package, preserving the orderings, by Theorem5.1. F:1801–1820, pp.399–400, obtains the labels inductively using that theorem. F:1822–1832 gives nested embeddings normalized on the attaching region and common initial 6(n+1) stages when n Cantor digits agree.

Thus there is no specified canonical tree `Q_c = f(T,c)` obtained by taking descendants of T. Different gap endpoints use the tails selected by controlled reembedding. At the gap of a word e, the two relevant infinite words are e followed by 0 and then all 2s, and e followed by 2 and then all 0s; the dyadic finite package over e supplies the diagonal hole and its ancestor. A finite binary word is not interchangeable with the real number it represents: e and e0 label different edges (F:1771–1773). We use Bool false/true for ternary digits 0/2.

F:1873–1893, p.401, places the defining sequence of Q_c in the solid torus D' × S_c, in the radial collar of the NORMAL disk of H. Shared prefixes give coherent finite patterns up to isotopy. Reindexing is new X_n = old X_{6(n+1)}. F:1896–1917, p.402, thickens these patterns over the Cantor cells and deletes the open diagonal boxes and the interior of D'×D' to form the design carrier A. This is the input of the embedding of the design into the Casson compactification, not an assertion that the different Q_c are all the original T.

### Explicit combinatorial interface

The definition modules use `CantorTreeCode.tree e : LevelTree`, a complete rooted tree extending the finite package selected at e. Only its first `blockDepth e = 6*(e.length+1)` port steps are read. `PrefixMatches U V m` is equality, at every depth d≤m, of the sets of signed port paths `vertexPath U d` and `vertexPath V d`. Ordered port numbers, kink counts and signs are retained; arbitrary vertex reindexing is harmless. With no terminal vertices this describes the required finite signed-tree agreement. `IsCantorTreeCode T S` requires:

- every S.tree e has a successor at every vertex;
- S.tree(e++[b]) agrees with S.tree e through blockDepth e, for both digits;
- the all-true branch agrees with T through each finite block.

The path design is the LITERAL definition

```
pathDesignOf S e = range (vertexPath (S.tree e) (6*(e.length+1))).
```

It reads one different tree at every word, permits different kink counts and signs there, and does not specialize to the old `treeDesign T e = range(vertexPath T (e.length+1))`. Its root block is six steps, so empty paths are excluded. Ideal stage n corresponds to old depth 6(n+1); no extra empty root is inserted.

There are two logically different existence questions. The **combinatorial code** has a repeated-tree witness for every nonterminal T. The universal clause of `treePathDesignOfTarget` must handle EVERY code satisfying the finite-prefix conditions; proving only that witness would not prove its branch-dependent clause. The **geometric association** of a code to the actual S(T) also needs the third, ordered S–B reembedding condition and the nested design embeddings of Theorems5.2–5.3. This condition is NOT encoded by a free Prop, not inferred from prefix equality, and not supplied by the repeated witness. Its geometric producer remains a joint prerequisite with the beta/design-realization lane. No existing theorem in the permitted overlay constructs it.

This is a deliberate choice of signature: T plus the chosen S-code, rather than a silently selected canonical P_T. Once the geometric producer selects S, use `P_T := pathDesignOf S`. We quantify over all such codes, so that the alpha theorem will apply to the very one selected geometrically, not an unrelated existential witness. Completing this packet will not itself prove Theorem5.2 for geometric towers.

## 2. Which ideal hypotheses are already general

Frozen ideal endpoint: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model/source/IdealHandleTargets.lean:19–26`; accepted proof `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final/source/IdealTheorem81.lean:6–7`. It quantifies over ALL P and theta satisfying `AdmissibleDesign P theta`. That predicate is in the frozen `IdealHandleDecomposition.lean:13–18`:

1. `IsPathDesign P`: finite P e; every successor path extends a parent by a nonempty path; different paths first differ at ports of the same valence.
2. `[] ∉ P e` for every e.
3. Some rho/eps/kappa/W with rho e less than the gap width, `IsDiskFamily P rho eps kappa W theta`, and `IsDiskSep e (lastSign p) (relBelow P e p) (theta e p)` for every p∈P e.

`idealPathDesign_holds` in `claude/research/git_claude/ideal_disk_heights/source/IdealPathDesign.lean:217` proves generic consequences of **any** IsPathDesign, including ancestors and relative designs. Its uniform instance is only a separate non-vacuity clause; it does not supply arbitrary IsPathDesign instances. `treePathDesign_holds` of the adapter proves the one-tree instance, and its length, injectivity and first-different-port arguments are reusable. The new code-to-path proof needs the six-step depth and finite-prefix comparison across e and e++[b].

`idealDiskFamily_holds` (`IdealDiskFamily.lean:234`) already treats every path design, not only the uniform instance. For the REQUIRED additional separation, use `exists_isDiskFamily_sep` / `idealDiskSep_holds` in `claude/research/git_claude/ideal_disk_sep/source/IdealDiskSep.lean:407–445`. Choosing a positive tolerance below each gap width supplies the complete AdmissibleDesign data. Disk families in general are choices; all later statements must preserve the SAME chosen theta. No recognition, quotient homeomorphism or successful shrinking output is a hypothesis of the code-to-disk target.

The generic Wh/disks/holes and ideal whole-handle proofs therefore already cover branch dependence AFTER these combinatorial hypotheses are established. No new Edwards shrinking theorem is required for that specialization.

## 3. The design quotient and the alpha half of the common target

We choose the ideal ramified patterns as coordinates of the standard-handle design. This is legitimate only with the later geometric realization/comparison into the actual Casson design; the root adapter alone is not that realization. The same finite signed code S and the same disk family theta must be used on both sides. T ALONE does not canonically determine a particular quotient map: S, the coherent realizations and the threaded disks are chosen. We do not assert independence of these choices. The T-only theorem has existential choices, followed by a universal theorem for the particular choices the geometric construction makes.

For fixed S/theta, the full alpha quotient is the explicit existing relation

```
Y(S,theta) = HandleAlphaQuotient (pathDesignOf S) theta,
q_alpha = handleAlphaProjection (pathDesignOf S) theta.
```

Its relation is the equivalence closure of Wh pairs at every depth, each disk pair, each closed-hole pair, and the central product-cell pair. Type I and II are described at F:2855–2872 (pp.425–426); type III is the central D'×D' at F:2884–2885. We do not replace the closure by independent disjoint collapses. The handle, chart, radius-1 central seam, deleted normal radius4 end and protected base collar ≥7/2 are the accepted literal model. The typeIII element and normal-end convention are already included in Y.

For the meeting point with beta, the optional third statement module defines the alpha DESIGN before the holes/disks are crushed. Let `handleHole S e p` be the literal annular chart image of closedHole e p. Define

```
A_S = H \ (interior(typeIII) ∪ ⋃ e,p∈P e, interior(handleHole S e p)),
Phi_S = A_S / Wh_S.
```

Here Wh_S on A_S is the equivalence closure of transported all-depth SameStagePiece pairs on 0≤height<1, INCLUDING the inner height-zero seam; all other points remain singleton. The new designChart uses the same raw polar formula but permits height0, unlike the open shrinking chart. This matters because Wh at height0 is collapsed in the uncrushed design, before the entire central cell is crushed by alpha. This is explicit data from S, not an unspecified geometric-design predicate. The alpha-half target will require that the protected collar lies in A_S, that q_alpha restricted to A_S is onto, and that it induces a proper quotient `Phi_S → Y(S,theta)` with the exact representative equation. It does NOT assume a homeomorphism from Y to H. This supplies a precise source design/quotient on which the beta lane must construct its design embedding and disks/gaps comparison.

The actual geometric identification still requires the following, not present in the 3D root theorem: one common S-code extracted from the ordered six-stage construction; heightwise compatibility of actual/ideal patterns over shared prefixes; gap-endpoint and central/deleted-end behavior; and identification of the actual threaded disks and hole/gap boundary incidences. `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_adapter/REVIEW.md:18,104–108` identifies this substantive gap. `actualIdealRootComparison_holds` identifies root end quotients for one tree with markings, not this four-dimensional construction. Its input tree can be applied to individual branch trees, but continuity/coherence between those applications must be proved.

## 4. Link 8 and the terminal overlay

The 13-link ledger is `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md`, section(d). Its links0/5/7 are not supplied by ideal recognition. Link8 needs q_alpha:H→Y and q_beta:X→Y into the SAME metric space, and for the actual prescribed collar c:

```
q_beta(c(x)) = q_alpha(i(x)) = kappa(x).
```

Relative approximants a and b must satisfy a(i(x))=q_alpha(i(x)) and b(c(x))=q_beta(c(x)), so b(c(x))=a(i(x)). A small error estimate alone does not give these equations. The alpha recognition target retains source-majorant approximation and makes extraction on any specified collar parametrization i whose image is in protectedCollar explicit.

Read-only terminal statements (different Mathlib overlay; NOT imported here):

- `ThreadingContract.RelativeOpenStandard P` in `lead_threading_contract/source/ThreadingChartTarget.lean:96–100` has `e : X ≃ₜ OpenHandle Q` and `collar_eq : ∀ x, e (P.collar x) = x.val`.
- `CollarEndpoint.ofCommonQuotient` and `commonQuotientConsumerStatement_holds` in `lead_collar_endpoint/source/CollarEndpoint.lean` compose supplied aligned whole-space approximants. They neither construct the actual common quotient nor identify an actual design with this model.
- `CoreCassonTarget.StandardOpenHandle T` is closedBall(base radius R) × ball(normal radius N), and `CandidatePairStandard` / `CandidateMarkedStandard` are distinct targets (`research/core_casson_target/CandidateTargets.lean:65–89`). Both Plane factors are complex. The normalization from our radius4 model is `(b,n) ↦ ((R/4:ℂ)*b,(N/4:ℂ)*n)`; use its equations when comparing collar coordinates.

The protected model collar begins at base-radius ratio7/8. A prescribed consumer collar is not automatically contained in it. The actual geometric producer must supply a justified smaller compatible collar/window and normal disk or a valid full transition extension. The threading review section(a) gives an explicit counterexample to arbitrary full-collar normalization. No such normalization conclusion is hidden in an input field here. With the same marked common quotient and compatible collar, `b.trans a.symm` supplies the row10 endpoint; row8 placement, actual framing, and return/Whitney action remain separate.

## 5. Current beta interface check

Item1 completed with the above explicit choices. The beta specification will be read if present now, and the meeting equations and any mismatch recorded below before freezing the modules. No files in that scope will be edited.

At the item1 completion check, `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design/SPEC.md` did not exist. No beta specification was available to read. The proposed meeting contract is therefore explicit but not yet agreed with that lane:

- beta uses the SAME chosen T-associated S-code and theta;
- it constructs an actual design embedding `g : Phi_S → X`, with the actual attaching/collar marking;
- its actual quotient `q_beta : X → Y` has `q_beta ∘ g = designToAlpha`, where the alpha-half target constructs `designToAlpha : Phi_S → Y`;
- its gaps-plus elements agree with the images of the hole boundaries and threaded disks, and its central element matches q_alpha(typeIII);
- on the protected/normalized collar, `g(designProjection(a))` is the specified actual collar point and the above equation becomes the required link8 equality.

Neither a free map g nor these equations are assumed in the alpha targets. Their geometric existence and the actual-to-ideal heightwise realization remain open. This avoids giving the beta lane an unrelated quotient selected merely because it is homeomorphic to the handle.

## 6. Frozen modules and hypothesis accounting

`ActualAlphaTreeTarget` freezes (a), `ActualAlphaRecognitionTarget` freezes (b), and `ActualAlphaDesignQuotientTarget` freezes (c), all in namespace `Poincare4D.ActualAlphaDesign`. Every named target is a definition of Prop, not a theorem. The remaining sanity module checks repeated-code non-vacuity, a genuinely nonuniform SIGN code with different path sets over [false] and [true], path lengths, carrier closedness and inner-seam behavior. This witness is not a geometric associated S(T), and does not test every possible kink-count variation.

NoTerminalVertices has exactly the candidate overlay's combinatorial formula and is a genuine CH-source input. The code's continuation/prefix/top equations are finite combinatorial data, with no quotient conclusion in their definition. The actual S(T) producer must extract those equations from its selected tower packages; that producer is still absent. A positive rho below the gaps exists by the proved strict gap inequalities. The new code-to-path proof would supply IsPathDesign/no empty paths; the proved generic separated-disk theorem then supplies IsDiskFamily and IsDiskSep, hence AdmissibleDesign. The latter is a legitimate hypothesis of (b)/(c) because it is output by (a), and contains no recognition conclusion. IsAlphaQuotient only specifies topology and the exact kernel; its existence is already a conclusion of the accepted ideal theorem, not a success assumption. The collar inclusion in (b) is the explicit geometric normalization/window obligation. None of these hypotheses asks for an alpha homeomorphism.

There is intentionally no arbitrary Prop called GeometricallyAssociated, no assumed common-quotient homeomorphism with the actual Casson side, and no assertion that the combinatorial code constraints imply the ordered reembedding condition. The formal geometric association/realization statement remains to be fixed with the beta lane's actual compactification objects. This is the main scope qualification for independent review.

### Beta specification available at the final check

The beta SPEC appeared after item1. It and `source/ActualBetaCommonQuotientTarget.lean` were then read, without importing or editing that overlay. Its `ActualBetaDesignIdentificationTarget` (declaration spelling in source: `actualBetaDesignIdentificationTarget`) takes our SAME Phi, design-to-Y map and design collar as parameters and asks as OUTPUT for an embedding g into the retained actual pair, its range equal to the actual open design, its marked collar equation, and a quotient homeomorphism r with

```
r (B.q (g z)) = designToY z    for EVERY z : Phi.
```

This matches our proposed alpha half with Phi = DesignSpace S and designToY = the continuous map f constructed in target(c). Its continuity is part of IsQuotientMap f. Given target(c)'s collar inclusion hC, the normalized design collar is explicitly `x ↦ designProjection S ⟨x.val, hC x.property⟩`; after the justified radius/collar parametrization, compose this with the inclusion into protectedCollar. Target(c)'s representative equation then gives exactly designToY(designCollar x)=q_alpha(i x). This is how beta's whole-design equation yields the link8 common-collar equality.

Both specs agree that the actual associated-S selection, heightwise embedding, disks, central behavior and raw/corrected/zero-framed model comparisons are still missing. Neither side can import the other's overlay. A future compatible shared statement package or explicit cross-overlay source port is required; this run makes no environment change. Beta's per-instance recognition target is not an existence theorem for a geometrically correct presentation.

One verified common CH presentation with the SAME choices suffices for the existential recognition argument. A choice-independent canonical quotient of T alone would be a stronger theorem; it is not assumed here and is not needed merely to align one pair of alpha/beta approximants. The current design quotient is explicitly indexed by S and theta, so no arbitrary space with a phantom T parameter is being called canonical.
