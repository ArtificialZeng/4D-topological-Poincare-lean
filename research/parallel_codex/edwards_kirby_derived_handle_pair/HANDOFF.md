# Frozen handoff for independent review

Status: author fresh PASS; independent mathematical review pending.

The supplied terminal theorem is `EdwardsKirbyDerivedHandlePair.exists_indexTwo_derived_pair`
in `IndexTwoDerivedPair.lean`. It constructs a genuine homeomorphism from round
D²×D² onto the same original derived cell of an actual interior triangle of a
finite combinatorial four-manifold with boundary, and proves the pointwise and
whole-image S¹×D² attaching-trace equalities. `NonemptyIndexTwoExample.lean`
constructs a nonvacuous finite geometric example inside the original R4.

Read `REPORT.md`, `source.md`, `problem.md`, `SOURCE_FREEZE.json`, then all fourteen
source bodies. The generic actual dual-factor product homeomorphism and exact
trace bridge require only finite K and an actual face; ball recognition and
standard pair transport are closed here for index two. The stronger all-index PL
predicate is only a recorded goal, not an assumed input or supplied theorem.

No pair map/collar/unknotting/extension/deformation certificate is an input.
Property4's thickened ambient embedding, expanded open-star chart, all-index
standard pair recognition, global fragmentation, global E-K/Lees/S2 and the
original Poincare theorem are not claimed.

## Reproduce the gate independently

`verify_fresh.py` is author build plumbing and may be adapted into a NEW reviewer
write directory. Do not rerun it in this frozen directory (it intentionally
requires a nonexistent `evidence/`). Start with an empty object directory and
exclude this directory's `development-objects/` and author `evidence/objects/`.
Compile all fourteen task sources AND the six actual uncached read-only reference
sources listed by `SOURCE_FREEZE.json`, in its recorded build order. Lean's package
prefix search needs a read-only symlink overlay for the actually imported old
DifferentialGeometry cache families. Resolve those native source/object pairs
against the root-accepted canonical750 source/cache evidence as this runner does.
The actual 5,368 old source/object pairs all match; they were not freshly rebuilt.

Official compiler only: Lean4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Author fresh20/all227 (174 task +53 reference), public167/internal60/private0;
all20 whole sources zero diagnostics; standard three axioms only; unsafe,
partial, implemented_by and own axioms rejected for every compiled owner,
including internal/generated names. Actual loader5388=20fresh+5368native;
57,097 fixed before/after hashes. This is AUTHOR verification, not independent.
No default Lake build or canonical promotion is claimed.

`DerivedNeighborhoodRetraction.lean` is NOT a dependency: its unused fundamental-
group tail fails at line677. The exact diagnostic is retained. Only its coordinate
body lines17–319 is extracted into the locally and wholly compiled
`BarycentricCoordinates.lean`, with source hash/license/provenance. Verify that
body equality, not a claim that the failing full reference module passed.

## Exact receipts

- verification: `evidence/verification.json`, SHA256 `1117c947328e1d483e65e4c23004aac88139066b849c6ae401e971df1a0eff69`
- source freeze: `SOURCE_FREEZE.json`, SHA256 `059d02db7da0ff3bec19d218f6d6f015f83c039c7bac68e119523eaf0dd07ebc`
- report: `REPORT.md`, SHA256 `d56505fef8d20c36c725dd72f8082e156306f5560d981d7867f121f347101fe0`

All proof sources, author compiler/audit logs, and verification artifacts are
stopped. Final `FINAL_FREEZE.json` uses task-directory-relative paths and also
binds all regular fresh object-family files; old native caches remain symlinks and
are bound by their complete actual-loader/cache/before-after manifests.

## Task sources

| Module | Lines | SHA256 |
| --- | ---: | --- |
| DerivedHandlePair | 225 | `9015552bbb1b9b1668e28ede577c21df2b87de9c411229860472b8f452281560` |
| DerivedHandleLink | 162 | `a3d8080b14ee75dc4f37642d47563b7b0791c27479dc4d376d8848a3e97c5b70` |
| BarycentricCoordinates | 321 | `9bc59d8183c869bd676decfad1812e30b4f88b1a8e07b64c755e03cbec81b4fb` |
| DualCellCoordinates | 174 | `dab881aeb94acf9646d26bb117706f0dd02b1af694294fd4fce58e05dae9f29e` |
| IndexTwoFactors | 118 | `23301e171d8738994a50f5d0470ef26c7f4c0a8815c8b9139dfc0f1b7e1a7cc7` |
| ConeSplitGeometry | 179 | `7de5fac3cf6123d46931fa3a9db1182ba060cda5db2630417f8ec91f93e71ac2` |
| DualCellRecombination | 154 | `8b9a2b8fdf41665555addc4a196457d6318119f21f1ec7c6fd8eb19a519a4ffb` |
| DualCellProjection | 118 | `4f2cbd691fc895f583ebd9f1976fb82dc117ef8139a03bf4753f1432a937aa1b` |
| ActualDualProduct | 111 | `753409bfc992329d65fd8575b6eae2b4662f738a32398fdc766d431e5e6aebc8` |
| DualProductInverses | 180 | `3becd1f071667b772dd0842fc64f321bef65cee2d0b5a2a217b0b77c6f112347` |
| ActualProductHomeomorph | 72 | `47fe28dfca12da06aa04d2eabe231503a887b0dfa18989380b8dfc68de7a2241` |
| ActualProductTrace | 114 | `089e19a8d09a5380fb98f37089690e467f9730b25dcd563609c5695fd4bb8747` |
| IndexTwoDerivedPair | 75 | `2a1871a3cf502a646dfef800bd82575a300cfa61ae4d5140f50659af3c4f2c57` |
| NonemptyIndexTwoExample | 116 | `2a46f298a6296a600bfc7fad4f35e2569e014f712aaacc16b3db83beea286bc6` |
