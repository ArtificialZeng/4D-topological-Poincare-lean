# Nonshrinking decomposition compactification

All mathematical source bodies are frozen in `source-freeze.json`. The joint full gate runs only in this directory; no old source or old object is modified.

## Highest usable theorem

`CassonDecompositionEnds.extensionHomeomorph S T hstrict d hmatch : X ≃ₜ T.Space`.

Here:

- `S : ShrinkingEnds.Scheme X parent` is the root's actual finite nested compact-region scheme on a compact metric source X, with its explicit uniform shrinking condition.
- `T : CassonDecompositionEnds.Regions parent H` consists only of concrete finite nonempty compact regions in a compact Hausdorff target H, actual parent nesting and same-level pairwise disjointness. **T has no shrinking condition, point-fiber condition, target metric, quotient homeomorphism, recognition or embedding certificate field.**
- `hstrict` is the source interior nesting, used for approach to its end points from the complement.
- `d : (S.limitSetᶜ) ≃ₜ (T.limitSetᶜ)` is the supplied actual complement comparison.
- `hmatch` is the literal finite-region membership equivalence for d at every level and every component.

The result satisfies `extensionHomeomorph_complement`: on the entire complement it is exactly `T.quotientMap ∘ d`. It satisfies `extensionHomeomorph_end`: the source branch limit goes to `T.endPoint b`, whose full original-H preimage is **the entire branch intersection** `⋂ n, T.region n (b n)`.

This removes the invalid target-singleton shortcut. It does not construct the geometric source scheme, target Whitehead defining sequence, or finite-stage complement comparison.

## Concrete decomposition and topology

`NestedDecomposition.lean` defines `Related x y := x = y ∨ ∀ n, ∃ v, x ∈ region n v ∧ y ∈ region n v`. This is proved to be an equivalence relation. Its graph is proved closed as the countable intersection of the closed finite-stage sets `diagonal H ∪ ⋃ v, region n v × region n v`. `Space` is the native `Quotient` of that actual setoid, with its native quotient topology. Compactness and Hausdorffness follow using the genuine closed-relation quotient theorem.

Each branch intersection is nonempty by nested compactness. `branchPoint` chooses one representative, without claiming that the intersection is a singleton or that this representative choice is continuous. `quotient_branch_fiber` identifies the entire preimage of the quotient end. `singleton_off_limit` proves that every point outside the defining limit retains a singleton class. Every limit point determines its unique compatible branch by actual disjointness and nesting.

`QuotientEnds.lean` proves `endHomeomorph : Branch parent ≃ₜ quotientMap '' limitSet`. The topology is the actual induced quotient topology. Continuity of the quotient-valued branch map follows from the fact that every open neighbourhood of a whole branch intersection contains a finite defining region. No continuous selection of representatives in H is used. `quotient_region_basis` gives precisely that finite-region neighbourhood control in the quotient; with strict target nesting, `quotient_region_mem_nhds` gives actual ambient neighbourhood membership too.

`ComponentFibers.lean` proves the extra geometric interpretation when the finite defining regions really are connected: `branchFiber_eq_connectedComponentIn`. Connectedness is a natural hypothesis on the actual finite regions, not a preinstalled claim about branch fibers or their diameters. Nested compactness and separation prove that each whole branch intersection is connected; the continuous branch label into the totally disconnected branch space proves maximality inside the limit.

`ControlledQuotientExtension.lean` constructs the actual global extension and proves it bijective and continuous. At source end points, target continuity follows from `quotient_region_basis` and source interior nesting. Away from ends it is the continuous quotient map composed with d. Compact-to-Hausdorff then gives the actual homeomorphism.

## Existing arbitrary tree

The parent is arbitrary `∀ n, Fin (width (n+1)) → Fin (width n)`. Thus these theorems apply to the exact `Poincare4D.CassonGeometricControl.parent T` of any existing `LevelTree`, not merely an unramified chain. The root's `ActualTreeEnds` constructs a branch when all actual kink counts are positive. The geometric region systems and comparison must still be supplied from the actual geometry.

## Reference compatibility and verification scope

The genuine quotient theorem is in `DifferentialGeometry/Topology/Attachment/BoundaryGluing.lean`, not in canonical `ClosedRelation.lean` (which proves a different closed-neighbourhood result). Its complete source and its complete `QuotientIteration` dependency are preserved in `ported/`; the only change is replacing the deprecated import `Mathlib.Data.Setoid.Basic` by its actual replacement `Mathlib.Order.Setoid.Basic`. Full independent diffs and original hashes are retained. No theorem, hypothesis, mathematical definition or proof body changes.

The final joint gate freshly compiles ten complete sources: these four new author sources; all three root geometric-control sources; original canonical BranchingData; and both complete import-only reference ports. All constants owned by these modules, including generated/private/internal declarations, receive a transitive standard-axiom check. All actual loader paths are checked against the resolved real source-header closure and the new complete object overlay; target author objects are absent.

The four new sources receive author validation here, not self-independent review. The root's three sources receive a separate independent semantic review and fresh kernel validation in the same actual run; see `ROOT_INDEPENDENT_REVIEW.md`. Other pinned libraries/canonical dependencies are explicitly read-only object/source snapshots, not newly rebuilt.

## Freedman scope

The task is the decomposition and continuity step of Freedman (1982), printed pp.394–397, local text lines1535–1735. The original target handle may contain nondegenerate Whitehead components. This batch collapses those components when connected defining regions are given; it never assumes they already shrink in the original H. Mitosis, engulfing, a faithful actual Whitehead defining sequence and its finite-stage relative comparison remain missing geometric input. No Theorem5.1, arbitrary Casson-handle standardness, DET, or Poincare conclusion is claimed.
