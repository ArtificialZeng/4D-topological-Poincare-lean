# Actual subordinate cubical grid — author handoff

AUTHOR_VERIFIED_PENDING_PEER. One new84-line source is closed and freshly
compiled under official Lean4.35.0 with zero diagnostics. All5 owned constants
(4 public plus the generated/internal helper) pass native transitive standard
three-axiom and strict-safety checks. No Git/model/Claude operation; no frozen
old source or cache was changed. This does not prove full CX101.

Source: SubordinateCubicalGrid.lean, SHA
905159d75d0f3d248232b42e6662743062eb36d57598be7e691ce9929832e45e.
Namespace `LashofSubordinateCubicalGrid`.

## Actual producer

For every natural k, arbitrary index type ι, and arbitrary indexed opens
U_i of the WHOLE original Cube k×I with actual pointwise covering property,
`exists_subordinate_grid k U hcover` constructs:

    ∃N>0, ∃c:GridIndex k N→ι,
       ∀a, parameterCell a ⊆ U(c a).

The mesh and actual assignment c are OUTPUTS, not hypotheses. Neither a
finite cover, subordination certificate, desired small cell nor suitable
parameter map is an input. GridIndex and parameterCell are the exact frozen
Grid2 objects, not new substitutes.

`coordinate_dist_le_of_mem_cell` derives the complete closed-cell coordinate
bound dist(x_i,y_i)≤1/N from a_i≤N*x_i,N*y_i≤a_i+1. Both endpoints are allowed.
`dist_le_of_mem_parameterCell` proves the WHOLE original-parameter max metric
bound dist(x,y)≤1/N, using the actual timeFirst permutation, product metric
and finite Pi metric. The Pi bound includes the nonnegative radius premise,
so the empty spatial index k=0 is genuinely covered.

Apply the native compact Lebesgue-number theorem to the actual indexed open
cover. Choose n with 1/(n+1)<δ and set N=n+1. For every real grid index a, use
the actual point `parameterization hN a (0,0)` as its cell center; the frozen
range theorem proves it lies in the WHOLE actual cell. Choose the cover
member containing the δ-ball of that center. The proved distance estimate
puts EVERY point of the closed cell in that same member. No statement about
any extension's image or an initial immersion image is used.

No condition N>1 or k>0 is introduced. The estimates apply to N=1, and the
produced positive N may equal1. k=0 uses the true singleton spatial cube,
not a fictitious coordinate or a discarded case.

## Direct fixed-chart consumer API

`exists_subordinate_cell_maps` additionally constructs actual continuous maps

    b_a : C(Cube k×I,U(c a)),
    ∀a z, (b_a z).val = parameterization hN a z.

It retains the whole-cell inclusion and the SAME N/c. Continuity is the
actual affine parameterization's continuity followed by the proved subtype
membership. Thus later composing b_a with the existing incoming-face pair
homeomorphism yields a genuine parameter map into the preselected
factorization chart V_(c a). Literal original parameter values are retained;
no center normalization or target-image-containment premise is inserted.
The fixed-chart local extension still must be joined to the actual incoming
regular front and finite regular-family pasting downstream.

## Prerequisite status and import identity

The sole direct mathematical import is the frozen `GridCellParameterization`,
which imports `CubicalGridIncoming` and the accepted flat LashofHandleContract.
The two new Grid2 sources were reused from their author fresh2/all67 evidence
objects; their pending-peer status is EXPLICIT, not upgraded by this gate.
Their exact source/object hashes and full author-freeze hash are recorded in
`evidence/verification.json`. The entire Grid2 artifact freeze was rechecked
unchanged before and after this gate. Neither old grid proof was rebuilt.

Only one flat Contract identity is loaded. The duplicate qualified canonical
Contract is absent. No provisional normalized sample, original-germ extension,
uniform factorization or compression module is loaded. Native/reference and
accepted Contract caches are reused read-only at their selected old paths;
they are not reported as new proof work or a fresh acceptance audit.

## Official fresh evidence

`verify.py` creates the previously empty evidence/objects prefix and compiles
the ACTUAL new Codex-worktree source there. Whole exit0/log empty; native
all-owned census5/public4, only propext/Classical.choice/Quot.sound. Own axioms,
unsafe/partial declarations and implemented_by replacements are rejected.
All private/generated ownership is scanned rather than only public names.

Actual loader5900 = one exact fresh target plus5899 prior modules. The new
source never falls back to development or an author target object. All prior
paths retain their original identities. 23219 scoped tool/config/source/prior
main-object and present compiler-family sidecar hashes are identical before
and after. The old proof closure was not rebuilt or re-reviewed.

Evidence/environment.json is the actual final environment; evidence contains
all-owned census, actual loader, empty source log and before/after hash maps.
`SOURCE_FREEZE.json` and `FINAL_ARTIFACT_FREEZE.json` lock this author result.
Independent peer/root acceptance remains open; full CX101/B/Poincare is not
asserted. The next gap is actual finite incoming RegularFamily assembly,
not subordination of the parameter grid.
