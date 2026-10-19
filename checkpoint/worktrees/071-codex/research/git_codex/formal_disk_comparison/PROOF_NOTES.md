# CX114 proof and scope

Primary: Lashof Aarhus1970 printed pp298–300, formal part of the disk–point
restriction comparison, labelled (b). This file constructs an actual formal
representative deformation in a convex Euclidean-coordinate domain. It does
not package a mapping-space homotopy equivalence, all πk arguments, or S2.

Canonical identities are unchanged: tangentMicrobundle, Microbundle.pullback,
PullbackTotal, and BundleMapRepresentative are imported by their existing
canonical-qualified module names. FamilyBundle/FamilyTotal are abbreviations
for those actual types. The open U uses the native induced charted-space
instance and its original subtype topology. No parallel microbundle or RF
Contract is introduced or simultaneously loaded under a flat alias.

For b=((a,t),x), convexity and 0∈U give c_t(x)=(1−t)•x∈U.
contractBase(b)=f(a,c_t(x)). For a tangent point z over b with its second
physical point y∈U, shiftedVector=c_t(x)+y−x is a vector in E, NOT assumed
to lie in U. On its actual membership domain D, shiftedPoint is the old
pullback-tangent point ((a,c_t(x)),(c_t(x),shiftedVector)). Outside D this
auxiliary function is the original section at the contracted base.

The actual contraction source S is D∩shiftedPoint⁻¹(F.source). Its openness
uses continuity on D and the real openness of D and F.source; the default
branch never smuggles an outside-U point into the source. At every diagonal
y=x, shiftedVector=c_t(x)∈U and shiftedPoint is the original section, hence
S contains the WHOLE section for ALL A,t,x without compactness or separate
parameterwise choices. On S the output is F∘shiftedPoint. Outside S the output
is the target tangent section at contractBase. It is only ContinuousOn S, as
required by the actual representative structure; no false global continuity
through arbitrary source frontiers is asserted.

Projection and section equations follow from the original F. For fibre
injectivity, two points with the same NEW base ((a,t),x) are sent to the same
OLD base (a,c_t(x)). Original F fibre-injectivity then equates their shifted
fibre points; addition/subtraction cancels to recover y. The base contraction
is not assumed injective or an immersion, especially at t=1.

Exact public laws:
- contract_source_iff keeps both original U and original F.source conditions.
- familyPoint_eta proves the point coordinates used in the endpoint laws
  exhaust the whole actual pullback tangent space.
- contract_source_zero_iff is exact old F.source, not an unreported shrink.
  contract_apply_zero retains the SAME original F value on that source.
- contract_source_one_iff explicitly requires y−x∈U AND the point over0 in
  original F.source; contract_apply_one has precisely that physical formula.
- contract_source_origin_iff and contract_apply_origin preserve the original
  zero-point fibre source and value for ALL times and ALL parameters.
- contract_apply_of_not_mem exposes the actual target-section default.
- contractBase_zero/one/origin retain the original base values explicitly.
Values outside original F.source cannot in general equal arbitrary old F.toFun,
so endpoint value equalities are intentionally and precisely on the real source.

Concrete calibration uses U=ball0 2 in ℝ and the explicit original tangent
inclusion formal representative. At x=1,y=3/2, the actual new output changes
from (1,3/2) to (0,1/2). At x=−3/2,y=3/2, both original points belong to U but
the translated point3 does not, so the final source EXCLUDES that tangent
point. The entire zero fibre retains original values at every time. All named
calibration definitions/proof terms are also queried for std3/safety.

Formal verification rebuilds ONLY this source in an empty new prefix. The old
canonical/native source-main bindings are compared with the exact frozen
relative_formal_front_peer bank and hashes before/after. No old dependency
closure is rebuilt or newly accepted. The author also authored older actual
local/differential helpers; those roles and historical prerequisite limits are
not upgraded. None of the actual differential/localformal research targets is
needed by this new source: the actual loader, not environment-directory names,
determines the selected dependency scope.

Preserved development history: geometry01 lacked the normed imports;
geometry02 exposed the missing native open-subtype chart import and one
continuity elaboration; geometry03 passed. full01 exposed finite proof
elaboration errors, full02 passed complete representative core; full03 passed
all endpoint laws with unused-section warnings. full04 had a misplaced omit
relative to a documentation comment, preserved unchanged. full05 and
calibration02 are the final zero-diagnostic development passes; calibration01
preserves the missing convex_ball import failure. No gate is weakened.
