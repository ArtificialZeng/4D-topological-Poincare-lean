# Independent AXLE evaluation review — 2026-10-19

Disposition: the recorded evaluation supports optional use for bounded standalone
Mathlib snippets. It is not a mathematical milestone, a project-wide proof gate,
or evidence that all workers have used AXLE. This reviewer read the scripts,
fixtures and receipts without executing them, calling the service, changing
credentials, or modifying any existing file. The sole review output is this file.

The review covers the original 12 proof-tool calls plus the four follow-up calls
(16 request JSON files), with environment discovery counted separately. It does
not audit a subsequently developed shared adapter.

## Verified observations

- Both scripts explicitly pass `api_key=''`. The installed SDK only consults
  `AXLE_API_KEY` when the argument is `None`, and only adds Authorization for a
  truthy key. This substantiates anonymous configuration without reading secrets.
- All 16 requests preserve their supplied imports with `ignore_imports=False`.
  The original verification calls disable statement-axiom and bv_decide
  exemptions and permit no sorries. Repair explicitly selects only terminal
  tactics with `omega`, excluding the default `insert_sorries` operation.
- The original controls behaved as reported: invalid `rfl` was rejected; sorry
  and a fabricated axiom compiled but produced nonempty `failed_declarations`;
  verify rejected sorry and the weakened `False -> False` signature. Missing
  imports produced `okay=false` with an empty failed-declaration list. Therefore
  successful check requires both `okay=true` and no failed declarations, with
  diagnostics inspected.
- The generic `locallyFinite_image_closedEmbedding` statement and proof body are
  unchanged from the recorded project source. The follow-up changes precisely
  the two narrow import lines to `import Mathlib`; the remaining fixture text is
  identical. This is compilation of existing mathematics, not a new proof of an
  outstanding original-project obligation.
- `run_followup.py` builds the real synthetic module
  `Lean4D_AXLE_PrivateProbe.lean` into its own object directory. Both its build
  and `ActualCustomImport.lean` consumer have local exit code 0. The exact same
  consumer is submitted remotely and fails with unknown module prefix. This
  corrects the earlier nonexistent-at-both-ends control's limited evidential
  value. It shows that this unregistered local module is absent from the selected
  hosted environment; it does not rule out separately provisioned hosted custom
  environments.
- The explicit `import Mathlib` topology check passed with an empty failure list
  and only standard-three axioms. State extraction returned 18 states, was not
  truncated, and ended with no goals. Elapsed times were 0.439010 and 0.507326
  seconds respectively. Both receipts have `cached_response=false`; the cached
  header/environment must not be confused with a cached answer.
- The server's actual `#eval Lean.versionString` returned `4.35.0`. The service
  environment record does not expose its Mathlib revision, so identical
  dependencies to the local pinned bank are not established.
- The repaired arithmetic candidate was independently signature-checked in the
  original run. The follow-up local audit exits 0 and prints exactly
  `[propext, Quot.sound]`. Its unused-`skip` warning is retained; no zero-diagnostic
  or all-owned project-gate claim follows.

## Report assessment and limits

`RESULTS.json` and the substantive conclusions of `REPORT.md` match the observed
receipts. The report appropriately distinguishes different headers and
environment loading from a controlled speed benchmark. One wording correction
is recommended for the reviewed REPORT hash: replace "first cold narrow import
request" with "first slow narrow-import request". The first valid response
actually reports `_actual_env_warm_state="warm"`; its 29.32-second elapsed time
alone does not establish a cold server environment. This is a reporting issue,
not a failed test.

Before this review was finalized, the coordinator corrected that wording and
added the explicit warm-worker and non-cached-answer qualifications. The
corrected REPORT SHA-256 is
`66582b74c4eb268b25f518390c2407a9a481f6705facd87501878d5ded944316`.
The correction was read back and resolves the reporting finding above.

The official [release announcement](https://axiommath.ai/research/releasing-axle/)
calls AXLE a free service, and the official
[configuration documentation](https://axle.axiommath.ai/v1/docs/setup/configuration/)
describes requests without an API key. Those statements and this successful
anonymous run do not establish perpetual free access or unlimited quotas. No
public zero-retention, deletion or training-use guarantee was established in the
bounded documentation review; process isolation is not such a guarantee.

Retain the local pinned compiler, complete source/object provenance, all-owned
axiom audit, semantic review and integration gate for actual project changes.
No original-theorem progress or worker-wide adoption is established by these
16 calls. No further service test is needed to support this bounded conclusion.

## Exact reviewed artifacts

Paths below are relative to this review directory. Hashes identify the reviewed
versions; a later report wording correction is a new version.

| Artifact | SHA-256 |
|---|---|
| `run_evaluation.py` | `06213770c57ca57c3063fcee31752cb75d4ff1dd2984a1aea95fbf47437e454f` |
| `run_followup.py` | `03ada131e4cca157fd6894cd6351b291a1ebc32edbce25a879bcaffbcf9b53c2` |
| `RESULTS.json` | `a37af1f4f14500389c0232f247c081eb3fa4d3d23c2ee0deb5db732c75aa4daf` |
| `REPORT.md` | `788244f19032ebe4b7f34277a86ad1d6af96e39e5d8940c49e2d83566c629b42` |
| `evidence/all-results.json` (original 12) | `9ff67b1056af2e8e03cedefd0bf4cc7ef42a009ff029865769d34f635f2a81d6` |
| `evidence/local-custom-module-build.json` | `0765c95806b10addb2925536a0666d0b35b8703c31ba49a46d8b52c83412f8be` |
| `evidence/local-actual-custom-import.json` | `4e0903c220b7b088dbf1cc29b87798bd71ca21bee19a6dc62dc1d1297bd41326` |
| `evidence/actual-custom-import.json` | `83c9aaf735d92e65ce75d0d72d801b6f10c4956cd7b0fa26bca7ad85ec7e7338` |
| `evidence/topology-cached-header.json` | `a5c53d076d1d62daf98e9ad3f954f6266083489fc9e73374bfb333e47c14cd5f` |
| `evidence/topology-cached-states.json` | `09ee17c9955b88de5afbb5922877aa14e1f955defc51ff5a4dcd3203b8410293` |
| `evidence/server-version.json` | `0fa38befa8cd38020a1835fb9e7360447339eb5bf97fed26ca129986c29d8f4f` |
| `evidence/local-repaired-axioms.json` | `cae8b357770e2aa077af49d62e3d3009e0fc3f08e5a6c113288f404801fd8aa4` |
| `fixtures/Lean4D_AXLE_PrivateProbe.lean` | `2b0c36c574c6e9d56b443e4ad66e350bd3a59994ab8005d2c1dbbdc7e40a907e` |
| `custom-local-objects/Lean4D_AXLE_PrivateProbe.olean` | `aeda12971eb7c720cd527753b9faddc28bc77e684b7b52653acc997008deb3e4` |
| `fixtures/ActualCustomImport.lean` | `43b7e9078c39eb4c62d9bcf0f5f7e9ce8790c0359e5cc93ef32674366f94fbff` |
| `fixtures/LocallyFiniteCachedHeader.lean` | `95ff7bd884e8b2914f95ea7b0a5fc54ff680c5c82d4a9613c690dbbad7ce453b` |
| `fixtures/RepairedAudit.lean` | `0d49acdb3409264a138a5718db1f3759b7dd0798923fc4b3d6681bb9010595a0` |
