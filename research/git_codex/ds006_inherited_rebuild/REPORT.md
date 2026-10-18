# DS006 inherited reference277 rebuild: source build PASS, strict safety FAIL

All **277 exact original reference sources** (243 Mathlib, 34 DifferentialGeometry; 83,454 lines) were genuinely compiled by official Lean 4.35.0 into initially empty slots of a new private namespace. All 277 exited 0 with **zero source diagnostics**. No reference source, import, proof, prior cache or frozen receipt was edited. These are the original reference authors' proofs, not new mathematical work by this rebuild operator.

The complete native census covered **24,571 stored declaration instances / 24,546 distinct names**. Every instance has only the standard three axioms. **Strict safety did not pass:** 10 native generated `_unsafe_rec` declarations have `isPartial=true`. Each has `isAxiom=false`, `isUnsafe=false`, and no `implemented_by`. The exact unwaived failures are in `evidence/strict-safety-rejections.json`. No policy exception or downstream acceptance is assumed here.

| Actual defining module | Partial generated implementations |
|---|---:|
| `Mathlib.Algebra.Homology.HomologicalComplex` | 4 |
| `Mathlib.Algebra.Homology.Homotopy` | 2 |
| `DifferentialGeometry.Topology.Homology.Subdivision.Subdivision` | 4 |

The native census also found 25 shared generated-name occurrences. Every repeated occurrence has exactly matching full `ConstantInfo`, literal raw type and literal raw value; no binder/constant/private-name normalization was used. Each occurrence was still audited. Thus the declaration-instance total exceeds the distinct-name total by 25. Counts are measured rather than inferred from source text or theorem names.

## Actual dependency and artifact checks

The official Lean parser read every original source header. All 277 source/native direct-import arrays agree exactly, including meta/export/importAll flags. Source, old-object and fresh-object module modes also agree (243 modern Mathlib modules and 34 legacy DG modules). A true source-dependency topological schedule ran no more than two Lean compilations simultaneously. Every external direct import was present in the frozen selected old ledger; no extra library build or download was needed.

The private namespace excludes all old families of the 277 fresh targets. Other modules are read-only aliases of the exact selected old ledger, including available `.ir.sig`, private/server and IR companions. The final native reader actually loaded 5,670 modules: all 277 fresh targets and 5,393 old modules. Its 43,838 controlled file hashes match before/after. All source/main/family paths are recorded. The new families contain 1,526 real output artifacts. All 277 new main binaries differ from their old cached mains; this fact is recorded, with no inference that an old cache hash proves compilation or that binary inequality alone proves a mathematical change.

The remaining old ledger is reused within the prior review boundary, not recompiled or independently reaccepted by this batch. In particular this report does not upgrade any old source/main snapshot merely because hashes coincide. The exact277 gap now has genuine source-to-binary build records, but reuse as a strictly accepted prerequisite remains blocked by the separate safety disposition above.

## Preserved failed checks

1. `audit-attempt-01-duplicate-name/` retains the first conservative stop on a repeated generated congruence lemma, before its complete metadata comparison.
2. `audit-attempt-02-original-generated-partial/` retains the unmodified strict stop on `ChainComplex.mkHomAux._unsafe_rec`.
3. `diagnostic-attempt-01-counter-type/` retains an audit-reader counter type-inference error. Only the new diagnostic reader was corrected by an explicit `Nat` annotation; no reference source changed.
4. The final complete diagnostic process intentionally exits 1 and prints `AUDIT_RESULT 24571 10`; it is a full inventory, not a PASS receipt.

The original pending-provenance seed/centered author and peer freezes remain unchanged. No claim is made here about centered-tube acceptance, a new global tube theorem, Poincaré, root acceptance, or opposite-owner review. Root has assigned a separate nonauthor `reference_native_flags_review` to diagnose the native implementation flags without changing the existing rules.

## Reuse locations

- Full private prefix: `evidence/objects/` (not yet an accepted strict-safe prerequisite).
- Genuine fresh pairs: `evidence/fresh-source-object-pairs.json`.
- Actual loader/source/main map: `evidence/actual-source-object-pairs.json`.
- Original selected old pairs: `evidence/inherited-source-object-pairs.json`.
- Exact compile commands/logs: `evidence/runs.json`, `evidence/logs/`.
- Measured native census: `evidence/all-owned-diagnostic.json`.
- Strict rejection list: `evidence/strict-safety-rejections.json`.
- Complete diagnostic result: `evidence/diagnostic-verification.json` (pass=false).
