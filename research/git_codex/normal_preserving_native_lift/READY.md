# READY — genuine normal-preserving native lift

AUTHOR_COMPILED / FROZEN. Official435 NormalPreservingNativeLift-002 EMPTYlog actualexit0; FIRST Audit001 ALL24/std3/safety actualexit0. No old rebuilds/other source/Git/index/Engine changes.

Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normal_preserving_native_lift`

## Exact API

`Poincare4D.NormalPreservingNativeLift.normalPreservingNativeLift P hP w hw` directly returns TRUE `PartialDiffeomorph nativeModel nativeModel (ℝ×I) (ℝ×I) ∞`, with `planeModel:=𝓘(ℝ,ℝ×ℝ)`, `nativeModel:=(𝓘(ℝ,ℝ)).prod(𝓡∂1)`. P is true scalar plane partialdiffeomorphism, hP its actual source normal preservation, hw:0<w.

source/target EXACTLY `(scaledCoords w)⁻¹' P.source/target`; scaledCoords(t,s)=(t,w*s.val). Global forward `((P(t,w*s.val)).1,s)`, inverse `((P.symm(t,w*s.val)).1,s)`. The true inverse-normal law is proved internally on P.target, not input. Joint forward/inverse native C∞ use actual Icc smooth inclusion and unchanged I-component; no I≃R, clamp or desiredQ.

Mandatory formula lemmas: `normalPreservingNativeLift_source`, `_target`, `_apply`, `_symm_apply`; genuine supplier `inverse_normal_on_target`.

## Evidence and pins

- `build/NormalPreservingNativeLift-002.json`: compiler exit0 EMPTYlog.
- `build/Audit-001.json`: exit0 ALL24 incl generated/internal; allowed std3 only, no owned axioms/unsafe/partial/implementedBy.
- Direct imported native126 commit: `515ff7ab43dccfd6d541541050f75feb2a9fb2dd`, exact source/object binding verified against Actual003.
- Current primary source/env/rawlog/object bindings all verified; first failed local-elaboration receipt retained. No unchanged-success recompilation.

## Freeze hashes

- Main source: `9b0b1729c5cdc13b5f2367b540248bb8b0cdcc5857a9e7fcf41de4f5771e793b`
- REPORT: `36443828b0e04c0803294526df584fe780e0eb4a0aa22441505ee38121cb5107`
- source-manifest: `8a677ccdc7702f73505a60672f6218a818d02c44cd179cbaa2ff780a4d940347`
- host-files: `62bceaf18316da4cffe6ba6d7d4655b6c9cb3a71077252e3d92b01614c711d34`

Commit the 17 isolated files in host-files.txt; objects/.gitignore excluded. Root owns actual Fin3product/permutation/basechart/SAME-W calibration composition. This scope does not claim that composition or full relative(5,4) handletrace/exchange/pi0 injection/Whitney/DET/product. Independent acceptance remains separate.
