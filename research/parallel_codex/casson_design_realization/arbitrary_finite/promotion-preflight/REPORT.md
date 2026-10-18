# Actual-tree / corrected-window promotion preflight

Read-only import/source-contract audit against the accepted **698-module**
canonical checkpoint. No new Lean compilation, source promotion, vendor patch,
or new mathematical acceptance is claimed. No live infinite-quotient source was
read. `preflight.json` records exact source paths, hashes and import edges.

## Minimal new closure

| Requested terminal scope | New research modules | Additional reference compatibility |
| --- | ---: | --- |
| `ArbitraryChildReplacement`, `ActualFiniteCaps`, `ActualTreeRegions` | **13** | 2 existing-name import ports |
| `FiniteCorrectedWindows` alone | **7** | None beyond the now-native accepted prerequisites |
| Tree regions and finite windows together | **14** | The same 2 ports, once |

The common first six, in dependency order, are:

`FinitePairTrace` → `FiniteFamilyReplacement` → `CappedChildrenReplacement` →
`MarkedCappedChildren` → `ArbitraryChildReplacement` → `ActualFiniteCaps`.

The tree adds `ShrinkingEnds`, `NestedDecomposition`, `QuotientEnds`,
`ComponentFibers`, `ControlledEndExtension`, `ActualTreeEnds`, and
`ActualTreeRegions`. The finite-window target instead adds only
`FiniteCorrectedWindows`. `ExplicitZeroChildComparison`,
`ControlledQuotientExtension`, `ActualCapReplacement` and the old linear-only
consumer are not dependencies of these targets and need not be copied.

Exactly three short imports already have canonical counterparts:

| Research import | Existing canonical import |
| --- | --- |
| `FiniteMarkedPair` | `Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair` |
| `ActualFiniteMarkedPair` | `Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteMarkedPair` |
| `ActualFiniteStandardPair` | `Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteStandardPair` |

Qualified `Poincare4D.BranchingData` and
`Poincare4D.FiniteKinkRepresentatives` already exist as given. The new modules
have no existing canonical filename collision. A future promotion needs fresh
target builds and the normal default build; this preflight is not that gate.

## Two precise reference prerequisites

The actual accepted tree/decomposition closure selects original-name
`DifferentialGeometry.Topology.Attachment.BoundaryGluing` and
`DifferentialGeometry.Topology.Attachment.QuotientIteration` from the prior
decomposition peer's ported objects. Neither module is in the current native
698-module loader or has a native reference object. Each accepted port changes
**only one import** from `Mathlib.Data.Setoid.Basic` to
`Mathlib.Order.Setoid.Basic`; every other byte is identical. Complete source
hashes and unified diffs are retained beside this report.

These must preserve their original module identities, not be counted as two
canonical research modules. A future default-source integration must explicitly
handle that compatibility rather than rely on a research overlay. No patch is
made now. The seven-module finite-window closure does not import this pair;
its `DifferentialGeometry.Topology.Attachment.Homeomorph` prerequisite is
already in the actual default native loader/cache.

## Contracts and honest scope

`markedCappedChildrenReplacement parentSign count childSign` constructs
`CappedChildrenSource ... ≃ₜ Filled parentSign`, for arbitrary finite child
counts/signs. Its actual trace rescaling preserves longitude and every normal
parameter; the parent leg remains the prescribed explicit tube. Whole parent,
child, raw outer and corrected outer formulas are distinct. No arbitrary-child
standardness certificate or raw-equals-corrected premise is supplied.

`ActualFiniteCaps` constructs the actual cap maps by transporting original
zero-child inclusions through the accepted `finitePair`. Complete closed
embedding, disjoint caps, `cap_trace`, whole parent/caps cover and the exact
full-normal parent/cap intersection are proved. The corrected root outer torus
misses every cap.

`actualRegions T : CassonDecompositionEnds.Regions (parent T) (RootHandle T)`
uses literal compositions of these caps for any existing finite-branching
`LevelTree`. The source does not require no-terminal vertices. It proves
closed embeddings, same-level disjointness, nesting, compact nonempty connected
regions, complete layer cover, entire normal trace/overlap, and root-torus
injectivity off the limit. Its branch fibres remain whole continua. This
**does not construct** a metric-shrinking `ControlledRegions` scheme or the
compatible complement homeomorphism required by the separate generic
`exists_controlled_compactification`; those conditional inputs remain real.

`FiniteCorrectedWindows.coordinates T height d v` identifies the literal
recursively capped window with `CompactHandle (T.kinkCount d v)`. It retains
whole original parent/child blocks and the full corrected outer marking.
`coordinates_occurrence`, `same_prefix_coordinates` and
`expansion_occurrence` fix every point of earlier typed block occurrences.
The expansion is between **already capped windows**, not the unfilled tower
step. It is not an infinite-colimit/quotient identification, diameter decay,
shrinkability, zero-framing/Whitehead certification, Casson standardness or DET.

The direct accepted non-author checkpoints are
`child-replacement-root-independent/`, `actual-tree-root-independent/` (2 fresh
sources /40 compiled /29 public), and `finite-window-root-independent/`
(1 fresh /91 compiled /67 public, including generated APIs). The common marked
family and decomposition prerequisites carry their own prior review records;
their distinct authorship/reuse flags must be preserved. This audit reads
headers and actual target contracts/reports, not a new non-author proof review
of every historical prerequisite.

Recommendation within the assigned scope: keep this as a frozen read-only plan
and recompute the closure after the actual infinite-quotient terminal is frozen,
as requested. The source counts above are dependency counts, not completion
percentages.
