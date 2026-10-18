# DS-017 — independent review of exact regular-ray homeomorphism transport

**Verdict: INDEPENDENT_KERNEL_PROVENANCE_GATE_PASS (scoped review only).**
This is a nonauthor DeepSeek review of Codex's frozen
`RegularRayHomeomorphTransport.lean`, not root acceptance, not a new proof of
the theorem, and not an author claim.

## Reviewed work and exact identity

The author file is 140 lines, SHA-256
`282b2fabb5dc278f6e1ebc8e88f0d5b6609f87596fe68dbd229703713229be63`; the copy
under `sources/` is byte-identical. Author FINAL receipt and raw verification
(`c6e6ddeb0ec8a04de4a8b62f72808b080b5382341f223ca85053f18749195083`) were read
and cross-checked. Official Lean 4.35.0
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf` was used.

## What was actually done

- One whole-source compile into an asserted-empty own prefix
  (`fresh/objects/`): exit 0, no output, object/ilean hashes exactly reproduce
  the author's `e483cdd6…` / `580cb362…` objects.
- Independent reproduction of the old closure: `import AnchoredTubeGeometry`
  against the accepted PureEnd peer prefixes gives exactly 5582 modules. They
  equal the author ledger's exact old selection and the peer ledger's physical
  object/source records. A private symlink overlay (33470 accepted native-family
  files) was built; no author target object or author `evidence/objects`
  prefix was used as a fallback. The author `evidence/namespace-aliases.json`
  was read and its 33470 resolved targets are the same physical set with the
  same hashes.
- Actual loader 5583 = 5582 old + 1 own; 26 stored/indexed declarations,
  22 public, 0 private, 4 generated; strict safety and standard-three only.
- Native family 33472 unique files, all hash-bound; prospective expectations
  were frozen before compile and all matched after; read-only peer and author
  tree digests fixed before/after.
- Independently written `evidence/consumer.lean` compiles the exact
  F/ray/center/whole-chart-domain/tube/range images, generic inverse-centre and
  full-domain LF/disjointness, the actual translating calibration, the
  `R = S = 1` inverse-bound equality case under exterior fixation only, the
  generic full-range bound, and the literal 5/16→1 consumer.

## Semantic findings

No defect found. The transport is for an arbitrary `H : M ≃ₜ N` (not merely
same-space), the chart-domain/tube images are exact whole-set equalities, the
inverse homeomorphism returns the original prescribed `q`, and local
finiteness/disjointness are transferred for the whole chart domains (tubes are
only a supplement). `mapHomeomorph_eq_ambientExtend` is correctly presented as
reuse of the pre-existing accepted `ambientExtend` geometry, not as new
geometry. The inverse norm theorem needs only `R ≤ S` and exterior fixation and
covers `R = S`; the translating model is genuinely nonidentity.

## Scope

Transport module only. No DS012 `H`, no DS015 centered charts, no global/root
family assembly, no original-hole transport, no Freedman topological
four-dimensional Poincaré claim, and no root/integration acceptance. Large
local ledgers, logs and the fresh object are bound by
`LOCAL_EVIDENCE_INDEX.json`; concise receipts are committed in this scope.
