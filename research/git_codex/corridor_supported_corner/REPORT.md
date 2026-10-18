# AUTHOR FINAL PASS — original arbitrarily small corridor

New `CorridorSupportedCorner.lean`: **122 lines**, SHA
`b7717ee6ca6af421dd8bc3307015c7e2f164d5cd97879db120a5586d1db9b41d`. Official Lean4.35.0 whole-source
fresh build exits0 with zero diagnostics. The unchanged 170-line reference
CompactSupportExtension also freshly builds with zero diagnostics.
Verification SHA `a0abaf49b7cd7d7cfea2849d06fe19bad106eba4287c7b62e0eccc3743003235`.

## Exact nonconditional result

`LashofCorridorSupportedCorner.exists_corridor_supported_corner` takes only:
an arbitrary topological Hausdorff M, an ORIGINAL open embedding j:E4→M,
ORIGINAL z,u,v with the actual pair u,v linearly independent, and an ORIGINAL
open O containing j z. It CONSTRUCTS ε>0, B:E4≃L[ℝ]E4 and H:M≃ₜM with
B e0=−u and B e1=v+u. Every x outside O is fixed; the closure of the moved
set is compact and is actually a subset of O. For EVERY0≤t≤ε,
H(j(z−t u))=j(z+t v). EVERY point of the whole original
j''{x | (B.symm(x−z))0≤0} is fixed, without a box/corridor restriction
on that incoming set. In particular H(j z)=j z. Finally H≠id is proved for
EVERY allowed input, not merely calibrated for one conveniently chosen map.

No fitted support box, desired homeomorphism, arbitrary frame matching,
isotopy, normal tube, or other output certificate is a hypothesis. M has no
assumed metric, smooth/PL structure or manifold instance. All physical points,
original directions, original chart, original corridor and time parameter t
are retained literally.

## Actual construction and reuse

Native compact-tube uniformity is applied to the continuous map
(ε,x)↦j(z+ε Bx), at scale0 over the SAME compact model box. Its image at
scale0 is j z∈O. A genuine neighbourhood of0 thus works simultaneously
for ALL box points; choosing r/2 in a real ball in that neighbourhood gives
ε>0. The theorem `exists_scale_box_in_open` exposes this real producer.

The affine map a(x)=z+ε Bx is an actual global homeomorphism, so jε=j∘a
is a proved open embedding. We apply the already-proved
`DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding`
to the actual supportedShear and its actual compact box. This is exactly
the SAME lower theorem used by the reference
`exists_chart_extension_fixed_outside`. Using it directly avoids twelve
unrelated simplex/prism/semicontinuous imports; no extension library is
reimplemented or desired extension assumed.

The exact whole-chart conjugation law supplied by this reference gives the
short-segment equation by s=t/ε∈[0,1]. Positive inverse scaling preserves the
sign of the incoming coordinate and gives the WHOLE incoming-halfspace law.
The actual compact image jε''box is contained in O and carries the moved-set
closure. If H were identity, its endpoint equation plus original j injectivity
would give −εu=εv; actual pair independence forces ε=0, a contradiction.

Strict calibration uses M=E4, j=id, z=0, u=e0,v=e1, and the genuine SMALL
corridor B(0,1/10). It produces a nonidentity H with exact bending and identity
at EVERY point of norm≥1/10, with an actual compact moved closure. Its proof
term is also natively checked for standard three axioms and strict safety.

## Fresh proof and precise old cache scope

Native ALL-owned combined audit: **23 = new target13 + reference10**.
Target counts (all,noninternal,internal,private):
`(13, 4, 9, 0)`.
Reference counts: `(10, 7, 3, 2)`.
All private/generated/internal declarations are included by actual native
module ownership; no name-prefix filtering is used. Standalone reference
ownership likewise counts10. Every owned declaration passes collectAxioms
restricted to propext/Classical.choice/Quot.sound, and rejection of axioms,
unsafe/partial definitions and implemented_by substitutions.

Actual final loader: 4853 modules, including only2
newly compiled modules and 4851 reused pairs. Every
old source/physical main SHA matches the precise frozen bank before/after;
9795 tracked hashes are fixed. No old library closure was
rebuilt or newly accepted. The optional prior accepted native index fallback
was available but admitted NO additional native pairs in this gate; the
runner's historical "exactly two" comment comes from the preceding K gate,
and this gate's actual extra-native list is explicitly empty.

Formal K and Graph were selected ONLY from the frozen internal NONAUTHOR
`supported_corner_shear_peer` package, FINAL
`e4ba5964614161086bc21421fb15292ac8ba814eeac8a2de4d112c4292b2d44a`.
This engineer authored those earlier new model sources; the role is disclosed,
and their nonauthor evidence/physical objects were read-only inputs. No old
root/Claude acceptance status is upgraded by the current author gate.

To avoid Lean's partial namespace shadowing, the new formal namespace has
ONE per-file OLD Graph symlink to that exact peer object. It is recorded in
evidence/namespace-aliases.json and the inherited source/main bank, NOT
counted as a fresh Graph output. Fresh target/reference outputs were absent
before compilation. No author/development K object occurs in the formal path.
Development's old author-final K alias remains only as a historical logged
input and is marked separately in FINAL_FREEZE. This is not a claim that all
files in the namespace were compiled anew.

Fresh target object SHA
`a25d984293fa3c0b42553664fb19f4463d2330c10ffa7dfdb1d0b6438b9fbed5`.
Fresh unchanged reference object SHA
`505cc82b6f4be8349e03d62877987fee7a81809a31225e3622171da90a4e275c`.
Actual source/main bindings, loaded paths and control hashes are in evidence/.
The initial missing Opens import/open failure is retained; final source and
calibration runs are clean. No failed mathematical or mechanical attempt was
overwritten or omitted.

## Boundary and review status

This is one original small-corridor corner-bending homeomorphism with a freely
constructed compatible B. It does not match a separately prescribed arbitrary
TOP incoming frame, assemble a whole ray/tube, assert normal-bundle geometry,
or prove S2/Poincare. No finite-shear sequence was duplicated. Independent
nonauthor review of THIS new source remains pending. All author source and
evidence are frozen; no Git/shared/old mathematical source mutation occurred.
