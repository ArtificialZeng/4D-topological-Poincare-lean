# DS002 bounded independent review

Verdict: **PASS for the three actual local finite-point path theorems;
full DS002 ray geometry is NOT supplied.** No correction to those three Lean
statements/proofs is required by this review. The prose full-target flatness
contract and its claimed application to prior ray pieces need correction.
This is internal Codex nonauthor review, not Claude or integration acceptance.

## Source and actual check

Reviewed all 170 source lines, TARGET.md, REPORT.md, and official
author receipt `20261018T115647Z`. Original source and byte-identical peer
snapshot SHA: `3404e541d8b999562eeafe038616805837d6e0868de72c963b5c19159f220005`. Only the peer copy was compiled;
no DeepSeek source/worktree/Git was changed. Independent fresh source object:
`f01aa9f718efebe765abcbe1f71b1497cacf4fa77a6e8b596b22f6c57d371e34`.

Official Lean4.35.0 empty-prefix fresh1/all9: strict standard-three-axiom and
safety PASS. Census is 3 public theorems and 6 internal generated `_simp`
constants, **0 private-name constants** (the author's “private _simp” wording
is imprecise). Three existing warnings are retained: two deprecated simp names
and unused hρ. Thus this is source EXIT0, not zero diagnostics. Native queries
are zero-warning. Actual loader 4865 modules, including
only our fresh target object; 4864 old source/main
physical bindings match the frozen inherited peer bank, with
0 additional modules. 9777 hashes
fixed before/after. No old proof closure was rebuilt/newly reviewed. A nonempty
forbidden-point / distinct-endpoint Euclidean4 calibration also passed.
The author's driver supplied no dependency hash lock; this review adds the
actual selected old-bank locks without upgrading historical acceptance limits.

## Actual mathematics

`exists_joinedIn_convex_compl_finset` (line36) is sound as stated. If a=b it
returns the constant path. Otherwise the midpoint c and half-difference x
satisfy a=c−x,b=c+x. Rank>1 supplies y independent of x. The forbidden-point
intersections of the segments from each endpoint to c+t y are pairwise
disjoint away from the endpoint, so the bad real parameters are countable.
A real open interval about0 keeps the intermediate point in U. Its complement
of the two bad sets is nonempty; convexity keeps both entire segments in U.
Concatenating the two segment paths gives exactly the claimed JoinedIn.
There is no hidden output path/certificate premise, T2 hypothesis or global
chart assumption in the Lean theorem. Finite F need not itself lie in U.

Line137 merely unbundles the resulting Path. Line154 legitimately instantiates
rank>1 to actual EuclideanSpace ℝ(Fin4) and its convex open ball. The retained
hρ is redundant with existing endpoint membership, not a soundness issue.
The localization to a convex open set is a real useful refinement of the
native countable-complement path-connectedness argument.

## Contract/application defects, not defects of these local theorems

1. TARGET's locally-flat prose requires only that the image **contains** a
   relative line neighbourhood. That does not exclude extra branches or
   excursions. It must give **equality** with the standard axis near an
   interior point and half-axis at the original endpoint. Moreover a chart is
   an OpenPartialHomeomorph M E4 (or homeomorphism between open U and V), not
   `M≃ₜE4` with a neighbourhood informally appended. The displayed
   `LocallyFlatAt (r i t)` also omits the actual ray/image argument; no such
   full predicate is defined or proved in this source. A correct chart must
   straighten the SAME original image in both directions.
2. Avoiding a finite collection of **points** cannot be used as avoidance of
   finite whole ray segments. Local finiteness reduces the number of old
   ray IMAGES meeting a compact chart, not the number of points in each image.
   The report honestly says the global task remains open, but its consumer
   description has no proved reduction from old pieces to finite points.
3. No Injective path, locally-flat chart, proper ray, pairwise-disjoint ray
   family, original start-point recursion or normal tube is output. Even a
   future Injective-γ strengthening needs a≠b: current a=b inputs are allowed
   and give a constant path. None of these missing claims receives global
   producer credit here.

## Concrete stronger next task

In actual E4 and an open convex U, given DISTINCT a,b∈U and a finite family
of WHOLE affine segments [u_i,v_i] avoiding a,b, construct z∈U and an explicit
two-leg path a→z→b with Injective γ, range γ⊂U, and range γ disjoint from
the entire union of those segments. Choose z outside the finite affine
2-planes span{a,u_i,v_i} / span{b,u_i,v_i} and the line through a,b.
Their finite union has empty interior in E4. Segment intersection with an old
segment would put z in its corresponding plane; noncollinearity gives the
new path's injectivity. Euclidean compact-domain/Hausdorff then gives actual
embeddedness. This is substantive stronger geometry, not another packaging
of the present existential path theorem.

That finite-affine-segment producer still does NOT justify treating arbitrary
old TOP ray pieces as affine segments in a new chart. Explicit compatible
chart-local polygonal stages or a genuine relative general-position theorem
must supply that application. Locally-flat charts at a new corner/end also
need real production, not an inference from point avoidance or slice continuity.
Root retains the next-task choice; no new proof was started by this review.
