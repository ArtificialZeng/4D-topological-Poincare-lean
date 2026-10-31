# Literal physical push-off aggregation without double counting

Task CX-SAME-G-PUSH-OFF-AGGREGATE-20261101. Exclusive new author scope:
`actual_same_g_push_off_aggregate`. Old mathematical scopes were untouched;
no agent was spawned and no author Git commit was made. Root hosts all commits.

The two exact raw targets in `PushOffAggregateTarget.lean` were officially
compiled before Core and host-frozen at
`c88e5a545b0754b182881b95dd028a4db1d80e5f`. Raw bytes are unchanged. The
actual cells producer is the previous proof
`ab1009df2e154070cd416aabe6d32cfd88b86cf9`, supplied through its real Main.

## Literal actual point sets and index

The union is exactly

```
physicalUnion G delta = union over original i:P.representatives
  of physicalPoints G i delta.
```

These are the SAME current G.H physical points from the proved cells packet,
not an arbitrary integer or newly selected points. The index map has domain
`P.representatives * Bool`: false maps to the original label's leftPoint and
true maps to its rightPoint. Its range equals this literal union, without any
geometric success premise.

For an actual cells datum D and delta in its normal ball with delta!=0, the
index map is genuinely injective. If labels coincide, the only two unequal
Bool cases contradict D.physical_distinct, which was geometrically proved
using the actual invertible branch B and current chart. If labels differ,
an equal image would lie in both physical-point sets, contradicting
D.cross_disjoint and the actual original room separation. Different source
centers alone are not used as an injection proof.

## Actual finite count, including the empty family

The index domain is finite because the SAME original P representatives are
finite and Bool is finite. Its literal range is therefore finite. The genuine
injection gives

```
ncard(physicalUnion G delta)
  = Nat.card(P.representatives * Bool)
  = Nat.card(P.representatives) * 2
  = 2 * Nat.card(P.representatives).
```

No injection, count or nonempty representative family is assumed. The same
proof handles an empty family and yields zero there. The count is of distinct
physical X points. It does not count the two source orders of one double
point: the two per-label pushed intersections were already proved to be
different physical points.

## Public real consumers and exact raw targets

Core exports:

- `physical_index_mem` and `physical_index_range` for the actual literal map;
- `physical_index_injective_of_cells G D delta hd hne`;
- `physical_union_finite G delta`;
- `physical_union_count_of_cells G D delta hd hne`.

`pushOffAggregateFromCellsTarget_holds` supplies full finite aggregate data
from the given SAME actual D, without a successful injection or count input.
`pushOffAggregateActualTarget_holds` additionally calls the real cells Main
internally, selects one actual D for the SAME G, and retains that D for every
small nonzero delta. Thus its only geometry inputs are cap/S/P/G.

Root's genuine next consumer is the whole-S global collision classification.
After root proves its actual physical intersection set equals this literal
union, it may use `physical_union_count_of_cells` directly. This packet does
not assert that equality or exclude off-cell/diagonal intersections by itself.

## Validation and scope limits

Final author status: COMPLETE. Target001 / Core001 / Main001 / Audit001
are all official exit-zero and zero-warning, on their first attempts. The gate
reports ALL26/private0/generated4/closure21928/std3, fifteen actual suppliers
and two exact raw targets supplied. The source-bound verifier passed. This
bounded aggregation packet progressed from 0% to 100%; that is not the full
Poincare project's percentage.

Official Lean 4.35 receipts retain exact source/post-source/snapshot/log/object/
environment/wrapper bindings. The inherited cells environment has only this
scope's owned prefix added, with unchanged aliases and 240-second/8GiB/8M
guards. All logs are explicitly unignored; no whole-library rebuild or
provider replacement was performed.

The gate checks all owned declarations, including private/generated ones,
against std3 and forbidden axiom/unsafe/partial/implementedBy substitutions,
traverses the actual producer closure, checks the two exact raw types and
requires fifteen actual suppliers. The verifier also pins five exact effective
cells source/object providers against the fixed cells proof Git commit.
Final counts are in VERIFICATION.json.

The unsigned physical count is not a global signed Euler identity, prescribed
Gamma boundary push-off or zero obstruction theorem. Native quotient signs
and their genuine ambient orientation factors are separate data. The original
4D topological Poincare theorem remains incomplete; author compilation and
owned validation do not replace independent semantic review.
