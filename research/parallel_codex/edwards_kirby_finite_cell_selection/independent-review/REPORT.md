# Independent review: actual finite protected cell selection

INDEPENDENT REVIEW PASS for the four frozen targets, within the exact local
geometric scope below. No mathematical defect was found. The reviewer wrote
none of these four targets and changed no target, old artifact, canonical
source, or top-level state. Root acceptance has not been performed.

All441 lines of the four mathematical sources were read. Official Lean4.35.0
freshly compiled each WHOLE source from an initially empty target-object prefix.
All42 compiled owners passed native recursive axiom and safety checks, including
all generated/private categories. The four source-compile logs are empty.
This is a bounded finite-selection/order/protection producer, not a finite
deformation or a solution of the original Poincare theorem.

## Source inventory

Paths are the unchanged originals in the parent directory; AmbientCellSelection
is in its `ambient-supply/` subdirectory. Full SHA256 values identify the bodies.

| Module | Lines | All compiled owners | SHA256 |
| --- | ---: | ---: | --- |
| FiniteCellSelection | 146 | 14 | `8ad5d09e4fe36afdcca37918b2e301fe67ae7a8d01ad15befdb62c9c19eaf5ce` |
| RelativeFaceOrder | 51 | 2 | `d3e1f62abd6a2e08dfc5eab18d9cf0864fdad65d5bf509ad43302e072d34bef7` |
| OrderedCellProtection | 147 | 22 | `1165a210faa961ceb448ede18649f106e14acff8e9b527e8633fbf42cb0e9452` |
| AmbientCellSelection | 97 | 4 | `0e0503f57d4896b4d7e03ce4fce7e18ed62f5bd8bf7f5c7cbf9058483d464435` |

The two original author gates are fresh3/all38 and fresh1/all4. They are provenance,
not this independent gate. This gate freshly rebuilds all four together.

## Actual finite selection and ambient supply

`FiniteCellSelection.lean:11` defines stars as the union of the actual closed
vertex stars, and `:14` defines each cell as the original
`(derivedNeighborhoodCell R s).space`. `generated` at39 constructs a genuine
downward-closed geometric subcomplex inside the SAME original complex.

`exists_protected_cell_selection` at71 starts with a finite supplied geometric
K, compact C, original open U/V, original closed D, C contained in U intersect
interior K.space, and D contained in V. Its actual four-member relative open
cover is {U intersect interiorK, complement C} crossed with {V, complement D}.
The accepted mesh/star theorem gives a genuine finite subdivision R whose
WHOLE face stars fit cover members. S is the downward closure of actual faces
whose convex hull meets C. L is the downward closure of S-faces whose WHOLE
original cell meets D. Thus a generating S-face cannot choose the C-complement
member, and a generating L-face cannot choose the D-complement member: its
entire cell lies in its actual stars. Monotonicity of stars under face inclusion
then controls every selected subface, rather than just its centroid.

The cover proof at56 passes from actual S.space to the union of its WHOLE
original derived cells, using the accepted exact derived-neighborhood union
and the subdivision's actual space membership. Consequently C is covered by
these cells. Every S-face star is in original U and the ambient interior; every
L-face star is in original V. If s is in S but not L, an intersection of its
whole cell with original D would select s itself into L, so the entire cell is
disjoint from D. This is a produced separation, not a separation certificate
accepted as an input.

`AmbientCellSelection.lean:21` removes the supplied-K restriction in ambient
finrank4. From boundedness of the actual compact C it constructs an actual
affine-independent five-vertex simplex with C in its open simplex. The literal
simplexComplex is a genuine finite PL4-ball K. The selection theorem constructs
R/S/L on that SAME K. R.space=K.space gives a PL4-ball R and the accepted
PL-ball/manifold theorem gives its actual combinatorial-four-manifold-with-
boundary structure. Neither K nor its whole space is assumed contained in U;
only the selected stars/cells have the required original-U control.

Each S-face's entire convex hull and derived cell lie in interior R.space.
A hypothetical boundaryComplex4 face would have a vertex in the actual
frontier=boundaryComplex-space, contradicting convex-hull interior containment.
The actual nonempty face and manifold cardinality bound give1<=s.card<=5.
S and L are finite by face inclusion into finite R; they are subcomplexes,
not themselves asserted to be four-manifolds.

`exists_nonempty_protected_cell_selection` at82 uses the genuine compact
singleton C={0}, U=V=univ and D=empty. Actual coverage of0 forces S.faces.Nonempty.
Its finrank4 ambient parameter specializes to the original real four-space.
No assumed nonempty selected-cell cover is used.

## Exact relative order and closed protection

`RelativeFaceOrder.lean:12` merge-sorts precisely the finite subtype
S.faces minus L.faces by actual face cardinality, yielding an equivalence
Fin n with that exact subtype. No positive n is assumed; the empty list and
zero-length enumeration are included. A proper nonempty face belongs to S by
actual downward closure. Unless it is in L, its strictly smaller cardinality
places its unique index earlier in the actual enumeration.

`OrderedCellProtection.lean:14` defines previousFaces(m) as all of L.faces plus
exactly the previously enumerated faces. Its zero, successor and last equations
are proved, not input. At51, an old L-face cannot contain the new s because
L is downward closed and s is outside L; this works even when the old L-face
was allowed higher dimension. For an earlier enumerated face, monotone
cardinality and containment force equal faces, contradicting distinct indices.
At61, every nonempty proper face is in previousFaces.

At76 the protected carrier is exactly original D union all WHOLE original cells
of previousFaces. Its initial, successor and final equations are exact.
Each whole cell is a finite union of compact convex hulls. Since previousFaces
is a subset of finite R.faces, its whole-cell union is compact. Its union with
original closed D is closed, without assuming D compact. The initial protected
carrier is contained in original V. The carriers are monotone, contain original
D throughout, and finally cover C, including the zero-step case.

The actual consumer compatibility is a reviewer inference from these frozen
signatures, not a compiled combined selection-to-chart-to-deformation theorem.
For current s=e(i), the produced cell is inside U and avoids original D; the
actual previous faces are in R.faces and have no coface of s. Their collection
contains every proper nonempty face, which, by the accepted lowerTrace definition,
puts the same whole attaching trace in the previous carrier. These are the
geometric inputs to the separately frozen physical chart and uniform LocalOperator.
An actual induction still has to invoke those producers with the current open
fixed neighborhood and original embedding controls. None of root's developing
finite_deformation source is imported or used as a premise here.

## Independent compiler, loader and provenance gate

The executable identifies itself exactly as Lean4.35.0, arm64-apple-darwin24.6.0,
commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release.
`evidence/runs.json` records actual commands, exit codes, timings and log sizes.
The four mathematical source-compile logs have0 diagnostic bytes. The loader
and declaration probes produce ordinary audit rows and are preserved in full;
they are not being described as empty logs or as a default Lake build.

All42 actual compiled declarations are audited using setExporting false,
getModuleIdxFor? ownership and collectAxioms:14 FiniteCellSelection,2 RelativeFaceOrder,
22 OrderedCellProtection and4 AmbientCellSelection. There are31 public and11
internal/generated owners, with0 private actually present. No private category
is skipped because it happens to be empty. Each owned axiom, unsafe/partial
constant or implemented_by override is rejected; only propext, Classical.choice
and Quot.sound are allowed recursively.

Actual import headers equal the actual5271 loaded-module set:4 freshly produced
regular target objects plus5267 read-only prerequisites. The initial target
object directory was empty.803 accepted DifferentialGeometry cache-family file
symlinks supply the namespace overlay. All old author target and development
prefixes are removed; no target fallback is available. The selected paths for
all four targets are this review's regular objects. Their object hashes also
match the author objects, after the independent complete recompilation.

The5267 reused prerequisites split precisely as follows:

- 5265 native source/object pairs match ROOT_ACCEPTED peer011 evidence, whose
 native provenance already records the accepted canonical750 source/cache chain;
- 1 DerivedNeighborhoodCells original reference uses peer011's actual freshly
 compiled object, source SHA cff73e27507b33ba356b223dddb52a01ac5f49569a0fc1bf50bb36cc65bb8500
 and object SHA f7411e64f75f1294bc5ea0c44fdad1bc5127f0765b56a0ca98bb3d2f69f523b3;
- 1 StarSubdivision original reference matches reference-build/root-acceptance.json,
 source SHA c6c3f33aab60c942770e13c9b03ce55d13e12d84b2ca212cf35ed467c07b7f39
 and object SHA1e4140085a29827bdbdd23386f00dc07cf91a47c56db60b4f910790fcf1e0526.

The exact module-by-module source, source hash, selected/resolved object path,
object hash, accepted provenance and sidecars are in accepted-prerequisite-match,
cache-reuse, actual-loader and real-headers JSON files. The peer011 root receipt
binds its verification e921639d90c19d4e52a975fa6969e83b166cccbece803e68215a9260b27292d1;
the separate Star root receipt binds verification
7c24ca69101d20c4aa9ac57f054a9ea3b362275993cf7a97a2a4eb27b5dc8747.
These old native/reference sources are NOT freshly rebuilt or independently
reaudited mathematically in this four-source gate.

The reviewer authored the earlier derived-pair and expanded-chart batches,
including an author build of the unchanged original reference in that earlier
prefix. This prior role is disclosed; the original reference itself was not
written by this reviewer, and the old proof work is not counted as a new
independent result here. The actual DerivedNeighborhoodCells object selected
here is the accepted nonauthor peer011 object. No other old pair task module
is imported. The known unused full DerivedNeighborhoodRetraction tail defect
from that earlier batch is outside this actual closure and no failed object
is loaded.

All53,102 tracked source/cache-family/compiler/config/control hashes are fixed
before/after and match a final read-only recheck.284 earlier frozen regular
artifacts are also checked, including the two current author freezes, accepted
reference/peer artifacts and this reviewer's preceding139-artifact frozen batch.
That preceding44-source batch is unchanged and contributes no proof premise to
these four target bodies.

Two reviewer Python setup corrections are honestly retained: unwrapping the
peer's structured artifact-hash metadata, then omitting one nonexistent inherited
Cli directory from native paths. Both failed before invoking Lean; no mathematical
source compile failed. The first runner setup is preserved in attempt-001-preflight,
and preflight-history.json records both. All subsequent Lean source/probe calls
succeeded. There is no default Lake build, canonical integration or root acceptance.

## Receipts and remaining scope

The complete source review is semantic-review.json. Mechanical gate verification
is evidence/verification.json; the combined independent decision is verification.json.
FINAL_FREEZE.json binds all regular review artifacts, source identities, fresh
objects and namespace links. All target bodies and upstream frozen evidence
remain unchanged.

Combined independent verification SHA256:
`23d1c65ff20bd04d5b0a7b5c5328e25b803de366d1fb255be83adf6196d40e48`.
Mechanical fresh-gate verification SHA256:
`2a45d122c0dc9bfb4df95c77b9d9e6a024af67ba1bc6b53ded1e1be3edc76b42`.
Independent SOURCE_FREEZE SHA256:
`76b92aefd22595d6ccf2045487e0ad2a46a79a9e82a3718d0066a4ea0c8511be`.

No global finite deformation, arbitrary topological-manifold triangulation,
Edwards-Kirby globalization, Lees/S2, smoothing existence, DET, or original
Poincare completion is proved by this batch. The separate expanded-chart,
uniform-operator and finite-composition integration must still be performed
with their actual inputs. The independent result is ready for root's bounded
acceptance decision, not self-labelled ROOT_ACCEPTED.
