# CX102 target-generic source factorization

This is a scoped author submission for CX102-TARGET-FACTORIZATION. It does not
prove Lashof B, open immersion/S2, or physical index-two handle geometry.
Opposite-engineer semantic review and the scheduler kernel/union gates remain
separate from the author checks.

## Mathematical construction

`GenericLocalRegularFactorization.lean` proves the exact contracted theorem in
`LashofGenericRegularAmbient`, for arbitrary Hausdorff target Q. Its source is
still the same open U in the same four-dimensional normed real E, and its family
is the existing `LashofHandleContract.RegularFamily P U Q`. No injectivity of g,
target embedding, collar, front, germ, or requested factorization is supplied.

The accepted nearby-regular-immersion producer first supplies an actual inverse
branch near the compact source. Its total open embedding proves that the branch
is injective in each parameter. The branch takes values in U even when its
physical target Q is unrelated to E. The accepted ambient extension acts on
that source branch, inside the whole original U. Pulling its parameter domain
back gives an actual P-open neighborhood. Its genuine homeomorphism fibers have
jointly continuous forward/inverse maps, base identity, common compact support,
and the required equality for the original g on one E-open neighborhood of C.

This adapts the source-preserving proof at
`research/terminal_codex_wave_20261018/parametric_compactification/resume-017/LocalRegularAmbientFactorization.lean`,
SHA256 `9f5b30025bb371866e84b8ab4d029fb692ede6584cd96e609f97e4e4a54b12d1`.
Only its unnecessarily restricted target type and namespace change; its real
`NearbyRegularImmersion` and `LocalAmbientExtensionInOpen` producers are used
directly. The old restricted theorem is never imported or invoked.

`GenericFiniteFactorizationCover.lean` records precisely these output data and
an actual center in `FixedChart g C`. Each R acts on the whole original U.
`exists_centered_chart` constructs this record from the producer. Compactness of
P then extracts finitely many charts, indexed by a Finset P, with literal center
equality and actual coverage of every p in P. All charts refer to the same
original g and fixed C, before any subsequent front or germ choices.

The record and finite-subcover argument reuse only the first 97 lines of
`research/git_codex/finite_fixed_factorization_cover/FiniteFixedFactorizationCover.lean`
at exact producer commit `2d8abc9b1c63e889fbca6ce9317aebfaa63825f7`.
No coordinate window or index-one physical geometry is copied.
Lashof's local-factorization reference is Aarhus 1970, printed pp.313–314,
case 2; the nearby inverse-branch prerequisite also cites pp.310–311.

The compiled nonvacuity witnesses specialize Q=E, U=univ, the original inclusion,
P=Unit, and nonempty C={0}; the concrete E is Poincare4D.Euclidean4. This is a
specialization of the general proof, not its replacement.

## Verification and provenance

Use the pinned official Lean 4.35.0 and the filtered `environment.json`:

```
python3 research/git_codex/generic_regular_factorization/provenance.py before
python3 tools/lean_check.py --task CX102-TARGET-FACTORIZATION --environment research/git_codex/generic_regular_factorization/environment.json research/git_codex/generic_regular_factorization/GenericLocalRegularFactorization.lean research/git_codex/generic_regular_factorization/GenericFiniteFactorizationCover.lean research/git_codex/generic_regular_factorization/CX102GenericFactorizationAudit.lean
python3 research/git_codex/generic_regular_factorization/provenance.py after --gate coord/milestones/CX102-TARGET-FACTORIZATION/20261018T063011Z
```

The uniquely named audit reader follows both mathematical modules in source
order. Native non-exporting enumeration checks every owned declaration,
including generated/private names, against the standard three axioms and
rejects own axioms, unsafe/partial declarations and implemented-by replacements.
Its signature output includes the general theorem, centered charts, finite
cover and concrete inclusion witness. No additional mathematical declarations
are introduced by the audit reader.

The baseline environment is read from the exact path specified in the contract.
Its prior finite-cover target prefix and the old local-factorization prefix
are removed. The accepted RegularFamilyFibers object alone is copied to an
isolated dependency directory; its bytes remain locked to the root-accepted
object. All other old objects and all old sources are read only. Neither prior
target can be selected from this environment.

The historical mathematical acceptance is inherited from the original legacy
`research/parallel_codex/local_regular_ambient_factorization_review/root-acceptance.json`,
its hash-bound final freeze, accepted-prerequisite-pair map and exact direct
prerequisite receipts. The new lock checks each actually imported source/object
pair and its recorded companions. Additional modules introduced by the audit's
`import Lean` are official435 toolchain infrastructure and are separately
classified, never relabeled as root-accepted mathematical producers. A fresh
native loader is checked against the recursive source-header closure and the
actual selected objects; hashes before/after must agree.

`provenance-summary.json` and the compact frozen receipt bind the actual run,
source/object SHA locks, raw local inventories and inherited receipts. Raw large
inventories remain local with exact digests, reproducible with `provenance.py`.
This is not a fresh rebuild or a new axiom census of the old dependency library.
No full-project lake build, independent mathematical acceptance, integration,
or completion of the original theorem is claimed.

The first development author run compiled all three sources and passed all 37
owned declarations; its two mathematical diagnostics were harmless unused
section-variable warnings on the two chart helpers. Those signatures were
narrowed before the final frozen run. Original logs are retained by digest.
The sandbox rejected an optional `ps` diagnostic; no permission changes or
workarounds were attempted. Lean, audit and Git commands are separately checked.

Next consumer: a genuine local index-two stage using this target-generic
factorization after reciprocal review; its physical collar and p2 geometry
remain separate open work.

## Final measured author result

Final gate: `coord/milestones/CX102-TARGET-FACTORIZATION/20261018T063011Z`.
Both mathematical compile logs are empty. All 37 owned declarations pass
(1 local-factorization declaration and 36 chart/cover/witness declarations;
0 declarations in the audit module). Private count is 0; internal/generated
count is 3, measured with non-exporting native enumeration.
The source-header closure equals the actual 6827-module native loader:
3 fresh modules, 6102 inherited accepted dependencies, the accepted fiber
helper, and 721 official435 audit-infrastructure modules. All 65,605 source,
object-family, compiler and control SHA locks agree before and after the gate.

After the successful hash comparison, bulky generated loader/audit logs and
lock inventories were preserved under the ignored local
`evidence/objects/archive/` directory. Generated stdin audit readers are
archived as `AllOwned.input`; no duplicate-basename Lean reader is committed.
The committed uniquely named `CX102GenericFactorizationAudit.lean` is itself
fresh-compiled after both mathematical modules and is included in the source
order. `archive-index.json` binds every original path to its preserved path,
byte size and exact digest. The small tool receipts and signature/audit output
remain in the milestone directories. Reproduction regenerates raw inventories
and a new timestamped gate; archive relocation does not alter their bytes.
