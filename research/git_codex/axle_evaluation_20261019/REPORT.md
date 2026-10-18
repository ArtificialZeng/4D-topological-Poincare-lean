# AXLE actual evaluation — 2026-10-19

## Decision

Use AXLE as an optional shared assistant for self-contained Mathlib lemmas:
per-line goals, signature checks, and explicitly bounded terminal-tactic repair.
Keep the existing local Lean 4.35.0 kernel, all-owned axiom/provenance audit,
mathematical review, and integration gate unchanged. This evaluation closes no
Freedman proof dependency and contributes no mathematical completion percentage.

The prior usage audit found no AXLE/AxiomMath usage in the project mirror, twelve
working trees, or the inspected eleven dsh run records. This is a bounded search,
not proof that no historical agent ever tried the service.

## What actually ran

- Installed `axiom-axle==1.9.0` in the separate local environment
  `/Users/zeng/.cache/lean4d-tools/axle-1.9.0`; no global package/toolchain changes.
- Sixteen sequential anonymous proof-tool requests, plus environment discovery.
  Explicit empty API key; no account login, paid credentials, or private project
  registration. Each request had a 30-second service limit and 60-second client
  limit. Raw requests/responses and measured elapsed times are in `evidence/`.
- The API advertised `lean-4.35.0`; `#eval Lean.versionString` returned 4.35.0.
  The environment endpoint did not expose its Mathlib revision (`null`). It must
  not be claimed identical to our pinned Mathlib commit.
- Only fixtures in this directory were submitted. The one real project specimen
  is the exact generic theorem `locallyFinite_image_closedEmbedding`, extracted
  without its project-specific imports or surrounding geometry. The statement
  and proof body are unchanged. `fixture-provenance.json` binds its source.
  No repository upload, credential, private log or custom dependency closure was
  sent. Public service data-retention guarantees were not established.

## Results

| Probe | Actual outcome |
|---|---|
| Correct arithmetic proof | check and independent-statement verify passed |
| False equality with `rfl` | compilation rejected |
| `False` proved with `sorry` | check okay=true, failed_declarations nonempty; verify rejected |
| Custom axiom used to prove `False` | check okay=true, failed_declarations nonempty |
| Weakened statement `False → False` substituted for `False` | verify rejected with signature mismatch |
| Actual generic topology lemma | cloud and local compilation passed; three standard axioms only |
| Per-line topology goals | 18 proof states returned, not truncated |
| Incomplete arithmetic proof | explicitly requested `omega` repair produced `skip; omega`; signature verify and local kernel compilation passed; local axioms `[propext, Quot.sound]` |
| Synthetic local custom module | built and its consumer compiled locally; same consumer failed remotely because module was absent |

Negative fixtures intentionally contain invalid proofs or `sorry`/axioms. They
are tool tests, are never imported into the proof library, and are not accepted
mathematical results. Repair left an honest unused-`skip` warning. No theorem
source or frozen proof record was edited.

## Timing and actual limits

The topology specimen took 2.18 seconds locally and 3.25 seconds remotely with
the exact narrow imports. With an explicitly authored `import Mathlib` header,
the cloud cached-environment check took 0.44 seconds and state extraction 0.51
seconds. These are small single observations with different environment/header
loading, not a controlled claim of a universal speedup. The first slow narrow
import request took 29.32 seconds; its receipt actually marked the environment
warm, so this delay is not evidence of a cold-start cause. The fast requests had
`cached_response=false`: preloaded imports are not cached final answers.

The service cannot consume our private multi-file library or frozen local object
banks directly. A custom hosted environment would be a separate project and is
not set up here. The synthetic module test demonstrates this missing-dependency
boundary; the earlier nonexistent-import negative control alone would not.

## Required shared settings

- Anonymous, bounded requests; no automatic credential fallback.
- `ignore_imports=False`; author an explicit `import Mathlib` header only for a
  standalone snippet whose exact imported context is intentionally chosen.
- For check, require both okay=true and an empty failed_declarations list, and
  inspect diagnostics. No names/indices selection that skips other proofs.
- For verify, compare with an independent original statement, keep
  permitted_sorries empty, and disable statement-axiom/bv_decide exemptions.
- Never use the default repair pipeline: it includes `insert_sorries`.
  Only the explicit safe subset is available through our assistant wrapper.
- Treat all outputs as candidates/diagnostics. Recompile real changes under the
  pinned local dependencies and complete the existing all-owned and peer gates.
- No automatic application of output to source files and no whole-repository
  upload. Use the shared adapter rather than changing every worker's credentials
  or MCP configuration.

## Primary sources

- [Official repository](https://github.com/AxiomMath/axiom-lean-engine)
- [Check semantics](https://axle.axiommath.ai/v1/docs/tools/check/)
- [Signature verification](https://axle.axiommath.ai/v1/docs/tools/verify_proof/)
- [Repair semantics](https://axle.axiommath.ai/v1/docs/tools/repair_proofs/)
- [Environment and authentication configuration](https://axle.axiommath.ai/v1/docs/setup/configuration/)
- [Custom environment limits](https://arxiv.org/html/2606.26442v1#S7.SS1)

Official materials report research uses of AXLE; they do not establish that every
famous conjecture formalization requires it, nor that it supplies the missing
Casson/design/DET mathematics.
