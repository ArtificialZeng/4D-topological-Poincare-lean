# Independent scoped semantic and kernel review — PASS

The exact source in proof commit `a41a9d7f2646ed24f8f1dfe2e8ac94fb1c23f43f`
satisfies the mathematical obligation in CX-CORRIDOR-SUPPORTED-CORNER.
The reviewer is an internal Codex subagent and is neither target nor reference
author. This is independent scoped evidence; it does not assert native
opposite-owner/Claude acceptance, integration acceptance, or the full Poincare theorem.
No Git or agent CLI/GUI operation was performed. All writes are confined here.

## Exact frozen input

Target `CorridorSupportedCorner.lean`, 122 lines, SHA-256
`b7717ee6ca6af421dd8bc3307015c7e2f164d5cd97879db120a5586d1db9b41d`.
Author verification `a0abaf49b7cd7d7cfea2849d06fe19bad106eba4287c7b62e0eccc3743003235`;
author FINAL `4af0c9b61fcefce5dcee25e915215e615984ab619947781deb32f3ad8a50a73e`.
All 41 frozen regular author artifacts and both historical/formal namespace
aliases were verified and preserved. The historical failed source attempt
remains in the original immutable development package.

Unchanged reference `DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension`,
170 lines, SHA-256
`8e5e765603ecf434f74a91729947e95353639a994e5ae923a805d41d3ae58c00`.
I read its full source, including the two private continuity lemmas, and
freshly compiled the complete original file. The actual reused theorem is
`DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding`.
It proves ambient extension of an actual compactly supported homeomorphism
through an actual open embedding, with only the needed Hausdorff topology.
The direct lower-theorem use faithfully implements the task's proposed
chart-extension step and does not assume the desired result.

## Semantic result

The only ambient assumptions are `TopologicalSpace M` and `T2Space M`.
The inputs retain original `j : E4 → M`, its actual `IsOpenEmbedding`, original
`z,u,v`, actual independence of `[u,v]`, and original open `O` containing `j z`.
The `Opens M` packaging carries precisely the original set and its openness;
our independently checked literal-Set bridge verifies the contract in that form.

`exists_scale_box_in_open` is an actual producer, not a fit hypothesis.
The map `(epsilon,x) ↦ j(z+epsilon Bx)` is continuous and maps the entire same
compact box to `j z ∈ O` at scale zero. The native compactness theorem supplies
one neighbourhood of zero for every point of the box, and a contained real
ball supplies a strictly positive `epsilon=r/2`. I inspected the compactness
lemma's actual neighbourhood-of-the-pair premise: the author's openness
argument supplies precisely that stronger local premise, so there is no
pointwise-to-uniform quantifier error.

The linear normalization is genuinely constructed from independence and
satisfies `B e0 = -u`, `B e1 = v+u`. The rescaled affine chart
`a(x)=z+epsilon Bx` is an actual homeomorphism; hence `j ∘ a` is an actual open
embedding. Applying the old compact extension theorem to the actual supported
shear gives the whole-chart conjugation law and fixation outside the compact
image. That image lies in original O. Hausdorffness makes it closed, so the
closure of the moved set is contained in that same compact image and in O.
Thus the theorem proves compact moved closure and the stronger closure
containment, not only fixation outside O.

For every original real `0 ≤ t ≤ epsilon`, `s=t/epsilon` lies in `[0,1]`.
The model's full axis formula, the prescribed B columns, and `epsilon*s=t`
produce the literal equation `H(j(z-t u))=j(z+t v)`. Neither the input points
nor the time variable are silently replaced in the statement.

For every original x with `(B.symm(x-z)) 0 ≤ 0`, the model point
`epsilon⁻¹ B.symm(x-z)` also has nonpositive zeroth coordinate. The affine
map sends it to x, so whole-halfspace model fixation and whole-chart
conjugation give `H(j x)=j x`. This does not restrict x to the box, O, a
segment, or a neighbourhood. It includes the original vertex. Finally,
identity H would imply `-epsilon u=epsilon v`; the actual independent pair
forces epsilon=0, contradicting positivity. Nonidentity holds for every
allowed input.

## Independent fresh build and native audit

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Both the unchanged complete reference and complete exact target compiled
from source to independently absent output paths, exit 0, zero diagnostics.
Fresh object hashes equal the author's deterministic objects, but the actual
loader selects our newly produced files and has no author/development fallback.

* New target object: `a25d984293fa3c0b42553664fb19f4463d2330c10ffa7dfdb1d0b6438b9fbed5`.
* New reference object: `505cc82b6f4be8349e03d62877987fee7a81809a31225e3622171da90a4e275c`.
* Combined native module ownership: 23 = target13 + reference10.
* Target (all, noninternal, internal, private): (13, 4, 9, 0).
* Reference (all, noninternal, internal, private): (10, 7, 3, 2).
* Standalone reference audit independently enumerates all10.

Enumeration uses the environment's actual module ownership, not name-prefix
filtering. Every owned declaration rejects axioms, unsafe/partial definitions
and implemented_by substitution. Every transitive collectAxioms result is
contained in propext/Classical.choice/Quot.sound. Private and generated
internal declarations are included.

Actual loader: 4,853 modules = 2 freshly compiled + 4,851 old pairs. Every
old source and physical main object matches the precise frozen nonauthor peer
bank; zero additional native pairs were admitted. All 24,240 present native
companions (.olean.private, .olean.server, .ir, .ir.sig, .ilean) are additionally
bound to their existing frozen peer hashes. All 34,071 controls match before
and after. The large inherited closure was not rebuilt or newly accepted.

K and Graph are selected exclusively from the frozen internal NONAUTHOR
`supported_corner_shear_peer` package, FINAL
`e4ba5964614161086bc21421fb15292ac8ba814eeac8a2de4d112c4292b2d44a`.
The new namespace contains one explicit OLD Graph per-file symlink to that
peer object to prevent partial namespace shadowing. It is an inherited
source/main input, not a third fresh module. Source/object pairs, actual paths,
alias role, companion bindings and full before/after controls are in evidence/.

## Independent calibration and limits

Two independently written calibration proofs pass native safety and standard
three transitive-axiom checks. `actual_original_set_contract` verifies arbitrary
original Set O with its IsOpen proof and the pointwise whole-halfspace form.
`actual_tiny_original_corridor_whole_interval_and_halfspace` uses literal
M=E4, j=id, z=0, u=e0, v=e1, O=ball(0,1/10), and retains, for one package:
positive epsilon, both prescribed B columns, vertex fixation, H≠id, every
0≤t≤epsilon bending equation, every incoming-halfspace point fixed, compact
moved closure contained in the ball, and every norm≥1/10 point fixed.
All six independent gate runs passed on the first attempt; no own failed
formal run is omitted. Author historical failures remain untouched.

This proves one locally supported corner bend inside the arbitrarily supplied
original open corridor with a freely constructed compatible linear frame B.
It does not solve arbitrary preassigned TOP frame matching, global proper-ray
assembly, normal-tube construction, a parameterized isotopy, full Lashof B/S2,
or the original Poincare theorem. Those scopes and native opposite-owner
acceptance remain separate. No semantic or kernel blocker was found here.
