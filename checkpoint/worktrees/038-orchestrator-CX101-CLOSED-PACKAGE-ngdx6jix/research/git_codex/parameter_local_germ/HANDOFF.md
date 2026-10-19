# Parameter-local original-germ extension — author handoff

Status: new consumer CLOSED IN LEAN; author fresh5/all81 PASS. Independent peer
review and acceptance of explicitly provisional old sample prerequisites remain
open. This is not full global CubicalIndexOneHandleInput.

## Actual terminal

`LashofParameterLocalGerm.exists_parameter_local_germ_handle_extension`
in `ParameterLocalGermExtension.lean` takes:

- any Hausdorff topological parameter P and original g:RegularFamily P U E4;
- p₀:P, opens U/A with attaching⊆A, A≤expanded and A≤U.

It constructs ONE parameter neighborhood V∋p₀. For EVERY k, EVERY actual
continuous a:Cube k×I→V with (a(0,0)).val=p₀, and EVERY prescribed original
f:RegularFamily(Cube k)expanded E4 matching g∘a_front on the WHOLE A, it produces
an actual physical open N containing the WHOLE original handleCore and lying
in expanded, plus F:RegularFamily(Cube k×I)N E4. Its entire front is exactly the
original f, and it agrees with the original g.along(a.val) on ONE common open
attaching neighborhood for all parameters/times. The theorem is stronger than
the NOTES §5 proposal in that V is chosen before k, a and f, and U≤expanded /
outerAttaching⊆U are not needed. No normalized sample, desired F, source change,
flow, isotopy or total regularity certificate is an extra input.

## Actual construction

1. Spatial compression constructs e from A, preserves core setwise, fixes
   attaching pointwise, maps expanded into itself and the whole collar into A.
2. The actual source open embedding gives G=pullOpen(e,collar,U,g), retaining
   its genuine parameter-preserving total local-homeomorphism condition.
3. Accepted local source-ambient factorization is applied to G on collar at
   p₀ and C=closure W₀. W₀ is the original fixed compact window, not a newly
   supplied compact-source certificate. This produces whole-collar R_v
   homeomorphisms, jointly continuous both ways, and factorization on an open
   source containing ALL W₀.
4. τ=G(p₀,·) is locally a homeomorphism by the actual fiber theorem. Set
   h(u,x)=R_(a u)(x). Genuine injectivity, image in collar, zero-vertex identity
   and the whole M₁∩W₀ front factorization are derived from those R_v and the
   original matching equation on A.
5. The actual CX-001 normalized sample theorem constructs H on all M₁ for the
   same original parameter/time a. The existing source-restoration theorem
   transports H through e inverse. The final source is the physical image of
   M₁, with original entire-front equality and original common attaching germ.

Parameter pullback is the old flat `RegularFamily.reparam` proven in the
existing time-pasting batch, not a new continuity-only substitute. The newly
submitted canonical pullback commit 4ab1d7e was not imported or assumed accepted.

## Canonical/flat compatibility

The existing canonical-qualified Contract and old flat Contract declare the
same namespace constants and cannot be simultaneously loaded. The three new
compat files therefore change ONLY import lines; their original namespaces,
declarations and all other text are byte-identical. Exact original/new source
and non-import-body SHAs are in `compat/IMPORT_ONLY_MANIFEST.json`. All three
whole sources were actually rebuilt; no old spatial target object is used.
`SampleCollarRegions` remains its original flat identity, so D₂/M₁ are exactly
those used by CX-001. CompactModelWindow's frozen source is unchanged.

A local per-file DifferentialGeometry namespace union preserves old cache
precedence and fills the missing RadialCompression module from the existing
native cache. This avoids the old shallow namespace shadow; no old prefix is
modified. Its exact path map is in development/local/namespace-union.json.
This is dependency cache plumbing, not a new mathematical compatibility patch.

## Verification and precise dependency limits

Official Lean4.35.0, empty final target prefix: fresh whole5 sources, all exit0
and zero diagnostics. All 81 owned declarations (19 public,
including private/generated) pass native collectAxioms and safety checks;
only propext, Classical.choice, Quot.sound. Actual module counts:
FlatSourceOpenTransport9, FlatCollarGermCompression40,
FlatCollarGermTransport6, CompactModelWindow23, ParameterLocalGermExtension3.
All five actual loader paths resolve to the empty-prefix fresh outputs.
Only flat LashofHandleContract is loaded, never its qualified duplicate.
There are 6860 actual loaded modules; reused older closure
is not reported as newly rebuilt or independently reviewed.

Final environment: `development/local/final/environment.json`.
Final verification: `development/local/final/verification.json`.
Final objects: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/parameter_local_germ/development/local/final/objects`.
Target source SHA: `5e2125d29ece706920ca90128bfe5f3570fdf8e3daa0be556f497880dfa0274e`.
Window source SHA remains `9766fd2922ba22d8d6dceadd57740137de546aa39206ec504096cf5fd73b70ca`.

`direct_reused_dependencies` locks selected paths/source/object hashes and
roles. LocalRegularAmbientFactorization is reused from its accepted nonauthor
review objects. CX-001 is an actual author-checked proof but not claimed peer
accepted here. SampleCollarRegions, TwoStage/Seam and author time-pasting retain
their explicit provisional/author-only statuses. Native transitive axiom checks
are not a substitute for those project-level semantic acceptances.

No vacuity trick is used: original identity regular families, A=collar and
U=expanded, and constant small parameter maps satisfy these inputs. The zero
vertex is normalized, not the whole prescribed front. Arbitrary mixed-coordinate
original regular families are allowed; global injectivity is never assumed.

No Git operation or other directory/source was edited. The target and evidence
are frozen after this handoff. Complete global CX101 still needs compatible
incoming parameter-face construction, finite subdivision/assembly and closure
of the old prerequisite acceptance chain. This result is the actual local
producer that those remaining consumers may call.
