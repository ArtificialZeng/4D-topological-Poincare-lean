# Seven native reference objects: bridge PASS

The seven native DifferentialGeometry reference objects are acceptable replacements for the staged accepted objects, subject to root's separate acceptance of this record. Their logical data did not change. **Every original source SHA256 is identical.** Each native .olean is exactly 48 bytes longer because the actual Lake build records package `DifferentialGeometry`, while the older direct Lean build records no package. The bridge did not recompile any library, edit any source/object/configuration/old freeze or change root's integration runner.

## Exact difference and exact semantic comparison

Actual imported environment metadata reads `None` for all seven staged objects and `Some "DifferentialGeometry"` for all seven native objects. The actual native .setup.json files specify this package; their Lake trace commands use `--setup`. The accepted direct-build provenance lacks that package setup. Native Lean stores this value in the persistent entry `_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt`. Relevant read-only implementation: Lean/Compiler/ModPkgExt.lean (module package extension and getters, package-aware generated symbol stems), Lean/Environment.lean (ModuleData and native read/save API), and the existing native build setup/trace files. These controls were hashed.

Both actual object families were imported in separate read-only environments. Native ownership enumeration queried ALL **57** declarations belonging to these seven modules, including generated/private names: 54 public, 3 internal (including 0 private). Every declaration uses only propext, Classical.choice and Quot.sound; own axiom, unsafe, partial and implemented_by are rejected. Names, universe parameter lists, safety/axiom records, and compact type/value indexing hashes agree in the two environments.

The equality conclusion does **not** rely on those expression hashes or on equal source alone. Using native `readModuleData`/`saveModuleData`, the reader generated evidence copies after removing ONLY that exact compiler package-extension entry. For every module the **entire remaining serialized ModuleData is byte-for-byte identical**, including all constant types/proof or definition values/levels, imports, constant names, extra generated names and every other persistent extension. No binder/constant/name/proof normalization was applied. These derived serialization files are comparison artifacts only: they are never imported, used as a library cache or substituted for either real object. Original accepted/native objects stayed untouched. This establishes that the binary difference is precisely compiler package identity, not a changed theorem/definition or hidden safety flag.

| Module | All owned | Accepted object SHA256 | Native object SHA256 |
|---|---:|---|---|
| BallInterior | 3 | `d38b9581d7bd4663c552a5f6b57e6fd78a0c540c70ca590318100dac949280d0` | `743545ca1a09b4194af2725841d5ecaf1a3448c627573a29c59fa71734f86ff7` |
| BallRegularClosed | 2 | `dccced867f7003b06bc1d9c6d877a8ed6fbf38a5aea478400ad54c9938c74ebb` | `c2d266c785cd3e4194d41d5be34f3e50dce4ef9bdcc641dcf546ff34e67ba36f` |
| BallStarring | 8 | `5745d358637a462d3bf3ddcbf2231df969bb9daf14f8bf25d99dd69d004390b0` | `81a0ae100426ef78c5344559873f7a5815d375ae9f277e8efd24820bbbf3aaea` |
| ConePairExtension | 12 | `21b04279554f3e96c7e4ace34715bc9c19418c6e4ef21a0edfd577ced4dc200f` | `a88f569b28999cdb476c903db75a21f66a58a14f3306ed00fd79edc2e46a8ceb` |
| ConeSphereBoundary | 1 | `ad61882546bce45d99fc69a1590ff35fcc054ae5fd6a20cbb8bf9e9010177e58` | `fb3990c8b02243f7881c7db102e247c288e09ce3d80984ad660bf40f73607aa3` |
| DerivedNeighborhoodCells | 27 | `f7411e64f75f1294bc5ea0c44fdad1bc5127f0765b56a0ca98bb3d2f69f523b3` | `ae3d3e28edf0bfc372e1c4363833ffc903f20f798b41cfa43a7298b87d7c09f7` |
| StarSubdivision | 4 | `1e4140085a29827bdbdd23386f00dc07cf91a47c56db60b4f910790fcf1e0526` | `8e977947b3e6ebc4234e8db9d076a5c0c024d9d573ee3bcb991389c8a330306b` |

Source hashes, original paths, the equal normalized full-data SHA256, and exact replacement paths are recorded per module in `NATIVE_REFERENCE_REPLACEMENTS.json`. These seven pairs are the sole permitted substitutions. Root should retain the actual native Lake objects and consume this explicit bridge receipt; this report does not authorize replacing any other object or editing the integration runner.

## Real provenance and preservation

Final read-only session38554 DONE0: staged and native readers exit0 with zero diagnostics. Their actual recursive loader sets agree, **5374 modules including Init**. The reader imports only the seven references and native Lean auditing helpers: no C81 target module or Poincare4D umbrella is imported. Every recursive source matches the existing accepted source hash. Apart from these seven exact package-metadata changes, every recursive selected dependency has the same physical object path and SHA256 in both environments and the accepted cache map.

The original C81 native output was read/hashed, not rerun. Its existing loader confirms all **7719 other old selected objects** still have their accepted physical paths and hashes. All **779 original canonical source files and 2337 non-umbrella compiler artifacts** remain exactly unchanged; the original configuration hashes also match. The only excluded baseline entries are the already root-authorized umbrella source plus its three compiler artifacts rebuilt for C81; their before/current hashes and reason are listed explicitly. This bridge changes none of them. No old declaration universe or 81-source census/build is repeated.

There are **65525 identical before/after hashes** for the actual recursive source/cache-family/tool/setup/config/receipt controls and baseline. `evidence/hashes-before.json` equals `hashes-after.json` literally. Module package metadata and exact whole-data comparison are frozen with the actual audit inputs and outputs.

## Preserved harness history and limits

The first reader stopped on the compiler-private package-extension spelling; the next full proof Expr pretty-printer was deliberately interrupted for excessive expansion/memory; the compact staged reader then completed but strict diagnostics rejected a reader-only unused binder warning. Exact attempts, inputs and scripts are retained separately. The final reader fixes only that binder and uses exact complete-data byte equality rather than expanded textual trees. None of these attempts compiled a library or changed its data; only the final zero-diagnostic session is credited as PASS.

This is a bounded source/object identity and safety bridge, not a new mathematical theorem, a rereview of the 7 original proof developments, or root acceptance of C81. Root already checked the stage/native 1069 new declarations and exact final C type/value in its existing runner; those checks are neither rerun nor claimed as ours. No claim about Lashof B, S2, DET or the original Poincare formalization is added.
