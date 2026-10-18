# DS006 immutable intake: main semantic PASS, formal gate not run

Scope is the root's exact task at 662bdeb3 / integration45f8349b. This is
a nonauthor review of committed source, not a compilation of moving WIP.
No DS006, DS001, DS005, or shared source was edited. The reviewer authored
the enclosing-core dependency; its separate nonauthor peer remains the
source of that dependency's review.

## Bound source versions

Growth.lean: a39d2080c96ac3b5ce89a02ea1f07b371d099e0f, 103 lines,
SHA e9ee9ec0307d8c871682762452fa0c23c61ae3d639c6b5ee6b7eea232ed7df58.

Nonvac.lean: b3f010ee9a9f916738dd5332268fdf314e243d6a, 120 lines,
SHA 0e59d39e322c4947598862dba643444e5e13fd02ce0e0b38702d9d6d771191a5.

The handoff bf5ba7f7 and author chain receipt513f8cff are captured. The
receipt reports Growth7 + Nonvac16 owned declarations, all standard-three
and safe, but explicitly has NO dependency-cache hash lock. It is AUTHOR
evidence only. Its actual diagnostics contain Growth2 + Nonvac11 warning
headers. Independent native counts and actual loader checks remain pending.

## The main statement discharges the intended missing input

Growth:23 defines the actual map expu r e x = r.F(exp((e x).1),(e x).2).
It is not an arbitrary fitted cell supplied by the caller. At :29 the
forward range inclusion uses exp_pos and the reverse uses the explicit
preimage e.symm(log q.1,q.2) and exp_log for positive q.1. At :43 the
open-embedding proof composes e, the product exp×id, and the ORIGINAL r.F.
At :59 the positive halfspace is included in the original closed-halfspace
tube by 0<t ⇒ 0≤t. These are actual proofs of the missing geometric inputs.

exists_interior_tube_growth:75 takes exactly the permitted original r,e,
compact C inside r.F''{q | 0<q.1}, and original finite K with card≤2.
There is no supplied u, hu, fitted tube inclusion, hconn, hnewman or H.
The actual DS005 call takes u=expu r e and j=r.F∘e and the SAME C,K.
Its inclusion is then composed with H-image monotonicity and the literal
ambientExtend_tube identity. The conclusion really is
(r.F∘e)''K.space ⊆ (r.ambientExtend H).tube, with C fixed and compact
moved closure. No target is replaced by a perturbed complex or a new cell.

The range theorem is formally stated as equality with the positive
halfspace IMAGE. This open subset is inside the old tube and is exactly
the task's protected-set condition; no extra claim named
range=interior(r.tube) is needed for the proof. The section's unused
ChartedSpace variables in auxiliary lemmas cause linter warnings, not
missing geometric hypotheses.

## Actual definitions consumed

The original AnchoredTubeGeometry source at 1f1cc671 is captured verbatim,
SHA d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a.
Its RegularRayChart at :555 contains ray,F,openEmbedding,properHalf,axis.
Its tube at :570 is literally range of F restricted to HalfSpace3. Its
ambientExtend at :2265 has F'=H∘F, ray'=H∘ray, and properness composed
with H.isProperMap. ambientExtend_tube:2283 proves tube'=H''tube.
The imported TubeAssembly's HalfSpace is the nonnegative first-coordinate
subset. These exact definitions support the inclusion proof above.

The whole r remains an input as explicitly authorized by DS006. This is
finite growth of an existing tube, not construction of the first tube.
Nor is oldtube⊆newtube proved: unprotected old portions may move. No
arbitrary boundary collar, chosen corridor support, prescribed axis,
countable escape, or global DS001/Poincare result is inferred.

## Nonvacuity: genuine edge, one tiny specialization still desirable

Nonvac builds stdEdge as all nonempty subsets of Fin2 and maps its vertices
to v0=e.symm(-1,0) and a distinct v1. The full two-element face is present,
not just two singleton faces. ofAffineIndependent retains those faces;
the DS005 pair-independence proof and its restriction supply valid geometric
simplices. Faces finite and card≤2 are proved, and the left vertex is
proved to belong to the actual complex space.

RF_neg_one_notMem_tube:81 uses ORIGINAL r.F injectivity: any halfspace
preimage of r.F(-1,0) would equal (-1,0), contradicting its nonnegative
first coordinate. growth_nonidentity:91 applies the actual growth theorem
to the explicitly constructed edge. It returns H, all main outputs, the
original point r.F(-1,0) inside the new tube and outside the old tube, and
H≠id. This is stronger than a theorem with arbitrary K and assumed target
membership. It already proves genuine growth whenever its endpoint data
are supplied.

The only remaining fixture specialization is to choose
v1=e.symm(-2,0) and discharge
e.symm(-1,0)≠e.symm(-2,0).
If equality held, applying e and then Prod.fst would give -1=-2;
numeric contradiction proves distinctness. Then apply growth_nonidentity
with this v1. No arbitrary-v1 or distinctness premise should remain in
that concrete edge fixture. This is an exact requested finishing step,
not an author-source edit or a newly claimed compiled theorem.

The task explicitly permits arbitrary ORIGINAL r/e/C. There is no new
requirement to instantiate an entirely Euclidean M or choose a different
collar. ModelEquiv is mentioned in the handoff but not imported or used by
these two targets; it is captured only as a reference, not an actual
dependency or a substitute for the missing explicit second vertex.

## Bounded native gate readiness

Against the frozen DS005 public gate's 6365-module source/main bank,
recursive direct-source-header inspection leaves exactly these six unbound
modules, in dependency order (UNBOUND_SOURCE_ORDER.json):

1. TubeAssembly: 4419 lines, SHA bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f.
2. DS003CorridorsReview: 225 lines, SHA 2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda.
3. DifferentialGeometry.Topology.ClosedCover: unchanged external reference.
4. AnchoredTubeGeometry: 2438 lines, SHA d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a.
5. Growth.
6. Nonvac.

This is a bounded source discovery result, not an actual native-loader
census. A future fresh gate must bind each exact original dependency source
and audit ALL native-owned declarations for every new object, including
the unbound DS001 modules. Auditing only the23 target declarations would
not authenticate new dependency objects. Conversely, kernel checking all
their declarations does not semantically upgrade their conditional wrappers
into initial/global tube producers. This review reads the actual definitions
and consumed proofs; it does not claim semantic acceptance of every extra
wrapper in those large modules by counting declarations.

The independent DS005 gate, core nonauthor peer, and Newman source/object
banks are already available. Root retains the formal gate plan and scope.
No Lean compilation or new geometry implementation was started here.
