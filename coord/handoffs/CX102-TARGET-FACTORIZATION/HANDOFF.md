# CX102-TARGET-FACTORIZATION proof handoff

Author: Codex proof engineer <codex@local.invalid>.
Proof/evidence commit: `33825281c0a1451c7cc07a3e5f12e0c7bc0feda3`.
Immediate proof parent: `140968ea12dd7b0565dfb4d4b22c88fc6d2374ad`.
This separate handoff refers to the existing proof commit; it adds no mathematics.

The exact approved target-generic source-ambient factorization is proved in
`LashofGenericRegularAmbient.exists_local_regular_ambient_factorization`.
The parameter P is Hausdorff, the normed real source E has finrank 4, U is the
original open source, and Q is any Hausdorff target. The existing original
`RegularFamily P U Q`, g and compact C are preserved. No target embedding,
original-fiber injectivity, physical collar/window, front, germ, or desired
factorization is an input. The real nearby inverse-branch and local ambient
extension producers act on the same source. Both directions of every R act on
the whole original U and fix its complement of one compact support.

The output record `FixedChart g C` contains the actual center and precisely the
local producer's data. `exists_centered_chart` preserves the specified center.
For compact P, `exists_finite_fixed_factorization_cover` gives finite s:Finset P,
c:s→FixedChart g C, literal center equality and actual coverage of all P, with
the same g and C fixed before later fronts or germs. Reuse is cited in the
sources/README; no index-one physical geometry was recopied.

The nonvacuity/signature witness is compiled for Unit parameter, Q=E, U=univ,
the original inclusion and nonempty C={0}, including concrete Euclidean4.
It is a specialization of the general proof.

Source order (all and only changed Lean files, including the audit reader):

1. `research/git_codex/generic_regular_factorization/GenericLocalRegularFactorization.lean`
2. `research/git_codex/generic_regular_factorization/GenericFiniteFactorizationCover.lean`
3. `research/git_codex/generic_regular_factorization/CX102GenericFactorizationAudit.lean`

The actual final author gate is
`coord/milestones/CX102-TARGET-FACTORIZATION/20261018T063011Z/verification.json`.
Official Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) compiled the
actual worktree sources into fresh isolated objects. Both mathematical logs are
empty. Native non-exporting enumeration audited every one of 37 owned declarations,
including 3 internal/generated names and measured 0 private names. Only propext,
Classical.choice and Quot.sound occur transitively; own axioms, unsafe/partial
and implemented-by substitutions are rejected. The fresh audit module introduces
no owned declarations. Its printed signatures are retained in the milestone.

The source-header closure exactly equals the actual 6827-module loader.
All 65,605 source/object-family/tool/control hashes agree before/after the fresh
gate. This includes 6103 exactly inherited root-accepted mathematical dependency
pairs (6102 prior closure pairs plus RegularFamilyFibers) and separately identified
721 official435 audit-infrastructure modules. The old local and old finite-cover
target prefixes are excluded. The accepted fiber object alone is copied into
this task's isolated dependency directory, with byte-exact acceptance provenance.
Old objects and sources remain read only; none were rebuilt or recensused.

The compact frozen receipt is
`coord/milestones/CX102-TARGET-FACTORIZATION/FROZEN_RECEIPT.json`, SHA256
`db3100691eb8bed21b215488a75bc7391e1ed2d18f534bd64f559984fd66a1b5`. The provenance summary, full replay
script and source/object hashes are in the proof commit. Large raw inventories
and generated stdin readers remain locally archived with exact digest/path bindings
in `archive-index.json`; the committed audit reader has a unique module basename.
The initial development gate's unused-section-variable warnings are preserved;
the final signatures were narrowed and the complete final source gate rerun.
An optional ps diagnostic was denied by the sandbox, with no bypass attempted.

Status: SUBMITTED, author kernel/provenance pass only. This does not constitute
opposite-engineer review, a second acceptance of inherited mathematics,
canonical integration, full B/S2, physical p2 geometry, or the original theorem.
No integration files or other worktrees were edited. No public push was made.

Next: opposite-engineer semantic review of `33825281c0a1451c7cc07a3e5f12e0c7bc0feda3`, then independent fresh and
assembled gates. The mathematical consumer is a genuine local index-two stage;
its physical collar/stage geometry remains a separate open producer.
