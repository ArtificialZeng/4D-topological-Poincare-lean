# Actual original same-family source-circle rooms

Author-verified exact frozen target. Independent major semantic review, source
cutoff construction, supported isotopy assembly, and the full original theorem
remain separate. No global room or full Freedman4D theorem is claimed.

## Exact raw and interface

Raw freeze: `071aed943`, before any producer. Raw source SHA256
`16291bf226086390b7df1f07d0d24f2dc7816ccf786b539bdb29162d0e2380e6`. Namespace
`Poincare4D.ActualOriginalSameFamilySourceRooms`.

`originalSameFamilySourceRoomsTarget_holds : originalSameFamilySourceRoomsTarget`
consumes the SAME actual original D/B/H and root Q_i packets. It produces
`OriginalSameFamilySourceRooms D B H Q`, with:

- `index_finite`, actual source circles `circle_compact`;
- `same_family_circle_disjoint`, for distinct indices with equal branchIsCap;
- `tagged_compact` and fully pairwise `tagged_disjoint` in Bool × ℂ;
- actual source callers `W i`, `W_open`, `circle_in`, `annulus_in`;
- `same_family_disjoint`: distinct callers are disjoint whenever their actual
  cap/g family tags agree.

`sourceBranchCircle D B i` is the literal sphere at
`(branchBundle D i (B i)).center` with its literal plumbing radius.
`sourceBranchAnnulus D B Q i` is the literal sourceAnnulus at that same center
and radius with `(Q i).annulus.width`. No D, B, H, Q, source parameter, chart,
normal family, or old radius is reselected.

## Genuine physical-to-source separation

`branch_source_family_map` checks ALL SIX branch cases by the actual definitions:

| Branch | Actual source map | branchIsCap |
| --- | --- | --- |
| Mixed left | cap | true |
| Mixed right | g | false |
| Cap-self left | cap | true |
| Cap-self right | cap | true |
| Opposing-self left | g | false |
| Opposing-self right | g | false |

The family tag is not the local left/right Bool component.

`source_circle_physical_core` uses the actual positive plumbing radius and
`footCircle_surjective` to map EVERY point of the source circle into the real
`range (bundleCore ...)`. For equal family tags, both actual bundle source maps
are the SAME cap or the SAME g. A point in both source circles would therefore
give one physical point in both cores, contradicting H.core_disjoint. No argument
from different source/physical centers or injectivity of cap/g is used.

Tagged sets are `{branchIsCap i} ×ˢ sourceBranchCircle D B i`. Their compactness
is product compactness. An intersection forces equal tags and then contradicts
the genuine same-family circle separation. Different tags are separated in the
tagged space even when their circles overlap as numerical subsets of ℂ.

## Actual open callers

Use H.index_finite and the existing finite compact Hausdorff separation theorem
on these tagged compact sets. For each resulting open U_i in Bool × ℂ, set

```
W_i = {z | (branchIsCap i,z) ∈ U_i} ∩ sourceBranchAnnulus D B Q i.
```

The tag insertion is continuous; the actual annulus is open thickening. Its
positive width includes the entire actual source circle. Thus W_i is OPEN,
contains that circle, and is contained in the SAME Q_i annulus. Equal tags pull
back disjoint U_i to disjoint W_i. Across different source families, no
separation in ℂ is asserted or required. The proof requires no inhabited index
and handles the empty case.

## Validation and handoff

The current root parent environment/build wrapper is inherited with only this
new scope's unique objects/ prepended. Inherited provider order and aliases are
preserved; no extra peer path was needed. Official Lean 4.35.0,
autoImplicit=false, source snapshots and RSS/time watchdog. Final build/audit
receipt identities, exact counts, and file/object/environment rehashes are in
`VERIFICATION.json`: four final clean source-bound builds, ALL 41 owned/private 0/
generated 4, proof closure 20,162, STD3, 25 required actual suppliers, one
unchanged literal frozen raw target.

The gate checks every owned/generated declaration, exact unchanged raw target,
only propext/Classical.choice/Quot.sound, no owned axiom/unsafe/partial/
implementedBy declaration, no unsafe declaration in the actual transitive proof
closure, and the genuine H physical separation, all-six family map, actual Q
annulus, footCircle surjectivity, and finite compact separation suppliers.
Final builds contain no errors or warnings. The initial main style-warning
receipt is retained and is not counted as a final clean build.

The cutoff author can import `SameFamilySourceRoomsMain`, obtain R by the exact
target producer on the root's SAME D/B/H/Q, and use R.W, R.W_open, R.circle_in,
R.annulus_in, and R.same_family_disjoint. No source cutoff or supported embedding
was constructed in this scope. Only this assigned new scope was written; other
math scopes, completed predecessors, shared integration state, synced sources,
and external models/sessions/UI remain untouched.
