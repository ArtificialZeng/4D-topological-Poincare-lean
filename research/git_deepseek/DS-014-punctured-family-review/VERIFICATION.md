# DS-014 verification summary

Status: **INDEPENDENT PASS (scoped)**. Review commit: recorded in `HANDOFF.md`.
Base HEAD: `6379e11bad379aaa362789551fdcc637d3d0a1b7`.

## Reviewed bytes

| Module (Codex-authored) | SHA-256 | Lines |
|---|---|---|
| `PuncturedRadialStemFamily.lean` | `a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9` | 172 |
| `PuncturedRegularRayFamily.lean` | `07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f` | 87 |

Both copies are byte-identical to the frozen author files. No source was edited.

## Kernel gate (run001; not rerun)

- Compiler: Lean 4.35.0, `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
- Two fresh compiles, stem first then ray, into an empty own prefix: exit 0,
  zero warnings, empty compile logs, source diagnostics zero.
- Fresh object hashes match the author objects:
  - stem `220f4ecf315b215669c74f7943498aea79cb1148c09711dd948645bcf224a7a5`;
  - ray `1cbc3d25bd542fcfa2e552dd089458a9d33be314793d00fe619e45aaae5db965`.
- Owned declarations: 21 stem + 6 ray = **27**, stored = indexed, private and
  generated names included; no axiom/unsafe/partial; all transitive axioms exactly
  within `propext`, `Classical.choice`, `Quot.sound`.
- Actual loader: **5598** modules; both targets resolve to this scope's fresh
  objects. Stem-only loader: 4861.
- Native closure: **33533** unique files, 33533 verified, 0 unbound.
- Manifest digest (object rows, sorted compact JSON):
  `15ccee3b89a8959a2add87a6205fefa3449bae698cdff3300263f16d4f2087c8`.
  The `[path,sha256]` array serialization gives
  `5dc97f25824968439ab483349f59ee8cfe2ed67ff84e8148b8bf1516e0cc115c`; the
  difference is serialization, not artifact drift.
- 277-reference overlap: empty. Read-only peer prefixes unchanged before/after:
  `34a2b20589597a8f0d47bef7340bf461fd4f67fb6bcfea0e159d49c6e5232720` (2 files)
  and `ae1d3afcd13a3d8efbd5ecd349019cee84fecdd4218ea75b6879b9b81b589379`
  (37182 files).
- `gate-status.json`: `INDEPENDENT_KERNEL_PROVENANCE_GATE_PASS`.

## Closure round

No Lean compile and no gate rerun. `evidence/identity-check.json` reconciled the
sources, fresh objects, logs, loader, counts, native digest, read-only manifests
and compiler identity. No tracked input changed. Large ledgers remain in this
worktree and are bound by `LOCAL_EVIDENCE_INDEX.json`.

## Scope

Scoped PASS for the two reviewed modules only. No global original-center family,
ambient radialization, original-hole/manifold transport, prescribed whole-hole
family, S2, or full Freedman topological 4D Poincare claim. Root integration is
pending and is not pre-claimed.

## Primary receipts

- `REPORT.md`, `SEMANTIC_REVIEW.md`, `FINAL_REVIEW_FREEZE.json`
- `evidence/gate-status.json`, `evidence/compile-runs.json`
- `evidence/all-owned-summary.json`, `evidence/identity-check.json`
- `evidence/actual-loader.json`, `evidence/native-family-manifest.json`,
  `evidence/provenance-closure.json` (local-only, SHA-bound)
- `evidence/readonly-before-manifest.json`,
  `evidence/readonly-after-manifest.json`
- `fresh/logs/`, `fresh/objects/` (local-only, SHA-bound)
