# Rebuild and source-copy record

Follow-up 1 rebuilt exactly **one** accepted module in dependency order 1.

`Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension` comes from commit `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe` and path `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`. The source copy has SHA256 `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900` and matches the committed blob and original file byte for byte.

The local object has SHA256 `52cffbcaa173de4876dfaca0626e745617c4c8a4e3456d2cd1e2bda90302510a`. Build receipt `dev/probe/runs/rebuild-horn-001.json` exits 0. The object is also byte-identical to the historical wrapper object.

`environment/repaired.json` selects it through the complete `repaired_union/` overlay. The 19 requested theorem closures then have zero unresolved constants. Full provenance appears in `environment/copied_sources.json`, `environment/rebuilt_modules.json`, and `INTEGRITY.md`.

The initial accepted unification task, commit `bbb43cebf`, had zero source copies and zero rebuilds. This follow-up adds the one source copy and one object described above.
