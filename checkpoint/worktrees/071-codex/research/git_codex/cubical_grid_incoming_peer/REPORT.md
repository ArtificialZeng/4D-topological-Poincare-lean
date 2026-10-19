# Cubical grid incoming geometry: independent review

2026-10-18. **NONAUTHOR SEMANTIC + INDEPENDENT FRESH2 PASS.** Complete original
source bodies were read: CubicalGridIncoming (233 lines) and GridCellParameterization
(149 lines), including private definitions/proofs. The reviewer authored neither
source. This is Codex internal nonauthor review, not Claude reciprocal acceptance
or a root/integration receipt. No source correction is recommended. Only this peer
directory was written; no Git/Claude/model operation or old-source/cache change.

## Exact ordering and actual closed cover

`GridIndex k N = Fin(k+1)→Fin N` is the actual finite index type. The genuine
`timeFirst` homeomorphism uses `Fin.cons time spatial`; coordinate 0 is literally
the original time and coordinate `i.succ` is original spatial coordinate `i`.
There is no permutation ambiguity at the consumer interface.

`Earlier b a` explicitly selects the first differing coordinate with smaller
`b` value and equality at every earlier coordinate. Its irreflexivity,
transitivity (all three first-difference order cases), and comparison trichotomy
are proved. The latter really finds the minimum finite disagreement set.
Together these give a strict total ordering relation, not an assumed shelling.
No `LinearOrder` instance, sorted enumeration, or finite fold is produced by
these files; a subsequent consumer must construct those from the proved facts.
That is an API boundary, not an incorrect mathematical claim in this batch.

Each `cell a` is the whole closed rectangular cell
`∀i, a_i ≤ N*x_i ≤ a_i+1`, in the original unit cube subtype. Closedness is a
coordinatewise closed intersection; compactness follows from the compact finite
unit cube. Coverage is actually proved, using the clamped floor index
`min(floor(N*x_i),N−1)` for `N>0`. At `x_i=1` the clamp gives the last valid index,
with upper endpoint `(N−1)+1=N`. No continuity of this index selector is claimed
or needed. No desired finite cell cover is an input.

## Whole incoming overlap

`cell_inter_previous_eq_incoming` proves exactly

```
cell a ∩ (originalFront ∪ ALL earlier cells) =
{x∈cell a | N*x_time=a_time ∨
             ∃i, 0<a_(i.succ) ∧ N*x_(i.succ)=a_(i.succ)}.
```

The proof treats the original front separately: membership forces `a_time=0`
and hence the bottom-face equality. For any actual earlier cell `b`, take its
first differing coordinate `j`. The two non-strict closed-cell bounds imply
`a_j≤N*x_j≤b_j+1≤a_j`, so the intersection point is on the exact current lower
facet, and `a_j>0`. If the difference is time this is the bottom time facet;
otherwise it is the corresponding positive-index spatial facet. Later
coordinates of `b` need not match `a`; therefore diagonal neighbors and all
higher-codimension intersections are genuinely covered, not ignored.

Conversely, each positive-index lower facet has a concrete adjacent predecessor:
update exactly that coordinate to `a_j−1`, retain every other coordinate, prove
it earlier, and prove every point of the full lower facet belongs to its closed
cell. The zero-index time bottom lies on the original front using `N>0`.
Thus the reverse inclusion supplies actual old coverage of **all** stated
facets, not just a necessary pointwise condition or an assumed compatibility.

`parameterCell_inter_previous` transports the same equality through `timeFirst`
to the exact original `range(front k)`. It neither drops the original front nor
replaces it by an unrelated model boundary.

## Affine homeomorphism and complete incoming preimage

`cellChart hN a : Cube(k+1) ≃ₜ cell a` has actual forward coordinates
`(a_i+u_i)/N` and inverse `N*x_i−a_i`. The source proves all interval and cell
memberships, both inverse equations and both continuous maps, including the
closed faces and corners. Positivity of `N` is derived from the stated `hN`,
not silently assumed by a division step.

The coordinate equation `N*chart(u)_i=a_i+u_i` gives

```
chart(u) ∈ originalFront ∪ earlierUnion a
 ↔ u_time=0 ∨ ∃i, 0<a_(i.succ) ∧ u_(i.succ)=0.
```

The parameterization in the original `Cube k×I` coordinates is the actual
composition of `timeFirst`, this whole-cell chart, and inverse `timeFirst`.
It is continuous and injective, and its range is proved to be exactly the whole
`parameterCell a`; the reverse range proof uses the actual chart inverse.
`parameterization_incoming_iff` consequently has the complete literal preimage
of the actual processed set, with **no** additional cell condition needed on its
left side because every parameterized point already lies in the current cell.
This gives exactly the lower-face union with
`J=Finset.univ.filter(fun i=>0<a_(i.succ))` for the downstream pair construction.

Boundary cases are truly included by the quantified proofs:

- `k=0`: there are no spatial indices; the alternative is exactly the time bottom.
  The index type still has one actual time coordinate.
- `N=1`: every finite coordinate index is zero; there are no earlier distinct
  indices, the actual unique cell is the whole unit cube, and the incoming set
  is only the original bottom. The affine map is the identity by its formula.
- Coordinate endpoints 0 and 1 and every shared face use non-strict cell bounds;
  no open-cell or interior-only replacement occurs.

The excluded mesh is precisely `N=0`, outside the declared positive-mesh scope.
No positive spatial dimension, external triangulation, manifold atlas or abstract
cell-equivalence certificate is required.

## Actual independent gate

The independent runner preserves the original frozen source bytes and uses a
new empty own object prefix. Its search paths contain only that prefix and the
exact accepted flat Contract/native/reference paths; neither author target
objects nor development target objects are in the search path. Both actual
loaded new module paths are the independent fresh outputs.

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`:

| Check | Actual result |
|---|---|
| Fresh whole sources | **2**, both exit0 / empty diagnostic logs |
| All native defining-module-owned constants | **67**, exactly 42+25 |
| Public | **28**; all private/generated constants also checked |
| Allowed transitive axioms | only `propext`, `Classical.choice`, `Quot.sound` |
| Own axiom / unsafe / partial / implemented-by | **0** |
| Loader | **5899**, precisely 5897 old modules plus the two fresh targets |
| Scoped unchanged hashes | **23219** |
| Author frozen artifact entries verified | **19**, unchanged |
| Author/independent complete owned census | exact match |

Source hashes remain:

- CubicalGridIncoming: `28e90b401e94829cc6f69ef7f8217a452956ef5f3fe14eedf498a17747b26b47`.
- GridCellParameterization: `4d8ba1ad127cf7f72892ec528ba00e0a1f488944e5d43db39b889dbf0f003703`.

The native ownership query disables exporting and checks all owned constants,
not only named public endpoints. Tool/config/new sources, actual selected old
primary objects and present compiler companions, exact direct Contract source,
and the immutable author receipt/artifacts were hash-locked. Old library source
proofs were not rebuilt or newly semantically re-reviewed. No provisional sample,
normalized extension, factorization, or model-compression research object is
imported; only the one flat Contract identity is loaded, not its qualified duplicate.

Formal environment, complete commands, logs, all-owned census, actual loader,
and before/after locks are under `evidence/`. The proof does not invoke the
Contract's unproved `Input` propositions as theorems.

## Acceptance and downstream scope

This review supports accepting these two finite parameter-geometry results at
the exact hashes above. Root acceptance remains separately recorded by root.
It does not prove a subordinate mesh for an actual chart cover, a sorted
processing enumeration, compatible regular-family finite pasting, whole-cell
extension, or full CX-101/B/S2/Poincare. The separately active subordinate-grid
directory was not read or modified. No new mathematical branch was opened.
