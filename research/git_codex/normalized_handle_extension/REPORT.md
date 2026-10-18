# CX-001 actual whole-time normalized sample extension

## Proved result

`NormalizedHandleExtension.lean` proves
`LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension`
with exactly the task's original inputs: arbitrary topological Q; k; the actual
sample W inside the original collar containing closure D₂; original regular f
on M₁; actual local homeomorphism τ; original joint h, fiber injectivity and
collar values; normalization only at (0,0); and the actual original factorization
on all M₁∩W. There is no epsilon, stage F/G, desired ambient extension, inverse,
spatial cover or final regularity certificate in the theorem's hypotheses.

The output is one actual open N containing the whole attaching set, with
N⊂M₁ and N⊂W, and a genuine `RegularFamily (Cube k × unitInterval) M₁ Q`.
Its entire original front equals f. On this ONE N, at EVERY cube parameter and
EVERY original time t, it literally equals τ after the SAME original h(p,t).
No time change survives in the public conclusion.

The proof consumes the frozen actual two-stage producer. When its constructed
epsilon is1 it returns the first F and simplifies epsilon*t=t. Otherwise
0<epsilon<1, and the actual regular-family concatAt joins F/G using their
whole joining-face equality. The lower time equation is epsilon*(t/epsilon)=t;
the upper equation is epsilon+(1-epsilon)*((t-epsilon)/(1-epsilon))=t. Two short
private lemmas prove these equalities in the native unit interval. Both closed
time branches include the seam. Total regularity comes from concatAt's proved
local-homeomorphism construction, not from continuity or a new assumption.

This implements CX-001 and the final time assembly for the special normalized
sample argument of Lashof, Aarhus1970, printed pp.315–317. It does NOT derive
the sample factorization/W data from arbitrary AgreeNear input, prove
CubicalIndexOneHandleInput/B, realize an open immersion/S2, or prove Poincare.
The existing identity raw-data witness makes the input class nonempty; the
new theorem itself is universal over the original h and is not an
identity-only example.

## Actual worktree compilation and all-owned audit

The mathematical source is the real file in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normalized_handle_extension/`,
not a legacy-root copy. Source SHA256:
`eb4b2ad71d3dda85d061ae8673f80d21ab1fd99dcf25ce67031b914ed6934b54`
(77 lines). Official Lean4.35.0, commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc, compiled it from a fresh isolated
worktree object prefix with ZERO diagnostics.

The authorized shared driver produced
`coord/milestones/CX-001/20261018T031152Z/verification.json` with
`AUTHOR_KERNEL_PASS_PENDING_PEER`: all10 target-owned declarations, including
private/generated constants, passed native transitive collectAxioms with only
propext/Classical.choice/Quot.sound. There is1 noninternal public theorem and
9 internal/private declarations. Own axioms, unsafe/partial constants and
implemented_by replacements are rejected. This is an AUTHOR check, not a
Claude independent review or an integrated mathematical acceptance.

The actual target object is
`/Users/zeng/Lean4D-worktrees/codex/.lake/collaboration/CX-001/20261018T031152Z/objects/NormalizedHandleExtension.olean`,
SHA256 `f48d8949244e24bd66d17a0577fee14049a500513f8ad60049679d9cbd72d740`.
All new outputs are inside the owning Codex worktree. Existing legacy caches
are read-only. There was no legacy source/cache write, Git write/commit,
canonical edit, old-library rebuild or old all-declaration census.

`evidence/verification.json` supplements the unmodified shared-driver receipt
with the actual loader, selected critical prerequisite source/object hashes,
new object artifact hashes and the exact signature. The reader loaded6850
modules INCLUDING audit-only `import Lean`; this is not claimed to be a pure
mathematical target-import closure count. Eight critical reused research
source/object pairs are recorded. Old caches were not comprehensively rehashed
or semantically re-reviewed.

## Provenance/acceptance boundary and retained attempts

Legacy readonly `TwoStageHandleExtension` and `SeamGoodPosition` are still
explicitly provisional frozen DEVELOPMENT dependencies. Initial collar patch
is author-checked; time-pasting's full3/all48 is author-checked, not yet peer/
root accepted in this task snapshot. Their worktree source copies have the
same hashes as the legacy source bodies used for the cached dependencies.
The older cubical extension is ROOT_ACCEPTED. Kernel checking the new target
does not upgrade any of these prerequisites' semantic acceptance status.
Final task acceptance waits for their recorded acceptance chain AND Claude's
nonauthor review, followed by integration. `commit` remains null; the
coordinator requested that it perform this round's commits centrally.

Historical attempts are preserved: first whole development compile passed
with redundant tactic-sequencing warnings; after an over-aggressive removal
the next compile missed a final ring step; the following whole compile was
zero-diagnostic but its audit reader lacked Lean.olean due to a partial old
namespace overlay. Only the own environment was adjusted to provide the
complete pinned native Lean namespace. The final official whole compile and
all-owned audit both passed. These are not hidden failed proof obligations.

The shared driver's OLD field `source_commit_at_start` was actually read at
its END. Its original value c5a1bb06 is retained without modification. This
task entered at9f122e70, the successful driver launched at93a156ca, and the
coordinator fast-forwarded only shared docs/driver to c5a1bb06 during the run.
The executed93 driver is separately archived/hash-recorded under evidence;
the new target source was unchanged. No extra target rebuild was done merely
to relabel metadata.
