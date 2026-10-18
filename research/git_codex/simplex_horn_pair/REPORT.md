# Explicit cube-front / simplex-horn pair — AUTHOR FINAL PASS

The actual pair homeomorphism has been constructed, with no expected pair,
homeomorphism, injectivity, onto or filler certificate as an input. All dimensions
m≥0 and every distinguished vertex i:Fin(m+2) are covered, including m=0.
Two mathematical sources,300 complete lines: CubeSimplex237 and SimplexHornPair63.
Source names and exact hashes are in SOURCE_FREEZE.json.

The target `Simplex m` is LITERALLY `Convexity.StdSimplex.coordinateSet ℝ (Fin(m+2))`
from the fixed reference `DifferentialGeometry.Topology.Simplex.Coordinates`,
not a newly postulated equivalent space. Its membership is exactly coordinate
nonnegativity plus sum=1. Cube is the accepted single flat LashofHandleContract
cube, Fin(m+1)→unitInterval. The target's native subtype topology is retained.

## Actual formulas and proof

For x in the cube let a=max_k x_k, s=Σ_k x_k, and d=s+1−a. The proof uses a≤s
from nonnegative coordinates, hence d≥1 and in particular d>0. It sets
b_i=(1−a)/d and b_(i.succAbove k)=x_k/d using the real Fin.insertNth.
Each coordinate is nonnegative because a≤1. Fin.sum_univ_succAbove and the
actual finite sum/division identity prove sum b=1. No vertex or cube face is
excluded. For z in the actual simplex let M=max_k z_(i.succAbove k) and
q=z_i+M. q>0 follows from nonnegativity: if q≤0, z_i and all other coordinates
are0, contradicting sum1. The inverse x_k=z_(i.succAbove k)/q belongs to[0,1],
using z_k≤M≤q. Finset.sup'_div₀ proves the exact maximum-division formula.
Then q(b(x))=1/d(x) and d(x(z))=1/q(z); the latter uses the original sum1.
These equations prove BOTH inverse identities, including zero coordinates,
a=0, a=1, all cube corners and the simplex face opposite i. All finite maxima
are genuinely continuous, and every denominator in the continuous ratios is
proved strictly positive. Thus `cubeSimplexHomeomorph m i` is an actual full
homeomorphism, not merely a radial map or a retraction.

The complete lower-facet union is {x|∃k,x_k=0}. The actual horn is
`horn m i={z|∃j,j≠i ∧ z.val j=0}`. The nonzero denominator and the genuine
succAbove complement bijection prove the exact forward membership iff;
actual invertibility gives `cubeSimplexHomeomorph_image_lower`. This is not
only inclusion and it is not the entire simplex boundary. In particular cube
upper facets may map to the distinguished opposite face as the formula requires.

`productCube` consumes the existing genuine last-coordinate
`LashofCubeAdapter.cubeProductHomeomorph`; Fin.addCases explicitly accounts for
ALL spatial and time coordinates. Its lower-facet membership is exactly
(time=0 OR some spatial coordinate=0). The already independently reviewed
`LashofCubicalIncoming.exists_front_to_lower_face_union m Finset.univ` supplies
a real finite bend mapping the original WHOLE front onto those lower facets.
Composing this bend, productCube and cubeSimplexHomeomorph proves the terminal:

```lean
LashofSimplexHornPair.exists_front_to_simplex_horn
    (m : ℕ) (i : Fin (m+2)) :
  ∃ e : (LashofHandleContract.Cube m × unitInterval) ≃ₜ
      Convexity.StdSimplex.coordinateSet ℝ (Fin(m+2)),
    e '' Set.range (LashofHandleContract.front m) = horn m i
```

The returned homeomorphism comes from actual produced maps, not an input
pair-equivalence certificate. `horn_nonempty` gives the concrete cube-zero image
as a member for every m/i. At m=0 the source is an interval, its original front
is one endpoint and the horn is the corresponding actual vertex. Fin0 spatial
branches are handled by the real finite decomposition; no positive-m premise
or dropped case is present. This is Lashof printedp313's actual parameter-pair
comparison, serving the subsequent genuine regular-family horn consumer.
It does not yet prove that consumer, germ quotient descent, full general-source
TheoremB, S2 or Poincare.

## Compiler, complete axiom census and reused scope

Official Lean4.35.0 final empty-prefix fresh2 session92467 DONE0. Both complete
source logs are empty. Native exporting=false census63=58 CubeSimplex+5
SimplexHornPair includes19 noninternal public,27 private and17 other internal/
generated declarations. ALL63 are checked. Only propext,Classical.choice and
Quot.sound are permitted; own axioms,unsafe,partial and implementedBy are
rejected. Actual new loaders are the new evidence/objects prefix, with no old
author/development target fallback. Sources contain no sorry/admit/new axiom.

Actual loader5903=2 fresh+5901 read-only old source/main-object pairs. Of the
old main objects5897 exactly match the incoming-peer frozen bank. The four
remaining old modules are explicitly recorded: SquareIncomingFaces and
CubicalIncomingFaces from their nonauthor peer prefix, CubeParameters from the
ROOT_ACCEPTED path/cube independent prefix, and the existing native reference
Coordinates object from its original module path. The complete prior15 and37
artifact freezes are checked and the CubeParameters ROOT receipt is pinned.
The incoming peer's internal-vs-Claude boundary is retained; this author batch
does not upgrade any old status. Every selected old main object and its current
actual source snapshot is before/after locked, together with controls:11863
files. Actual physical paths and roles are in inherited-source-object-pairs.json.
One original flat Contract identity is used; canonical duplicate declarations
are absent. No old closure is rebuilt or newly semantically audited and no
comprehensive old companion-artifact census is claimed. The reference simplex
Coordinate source was read for its exact definition and actual coordinate APIs.

Development attempts are retained under development/attempt-1,-2,-3 and
pair-attempt-1, with source snapshots and diagnostics. They record explicit
Fin.insertNth reductions/continuous-function elaboration fixes and a set-definition
rewrite in the pair composition, not replacement by assumptions. Final bodies
remain the actual displayed formulas. The API-only Check file lives in
development/API_CHECK.lean and adds no proof declaration. No old/frozen source,
canonical file, cache, Git state or other worktree was changed. SOURCE_FREEZE's
pending-author status is historical; this report, actual verification and final
freeze record the terminal author result. Nonauthor/Claude review remains pending.
