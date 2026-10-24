# Freeze: CL-RESUME-JUNCTION-LOCAL-INVERSE

## The frozen target (Codex-2's, imported verbatim)

- **What.** `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget`, from Codex-2's committed freeze `957e7cdf6`.
  - Receipt `JunctionLocalInverseTarget-001`: exit 0, source sha256 `a7d3979588ddc8161e27ccbd407e0d4f297a53a2c29785533e22e767ea61bcbc`.
  - Its olean `6e345d825c57…` equals the receipt.
- **How it is used.** The target is IMPORTED from Codex-2's objects and NOT copied; Codex-2's objects are not rebuilt. My producer must have exactly this type.
- **My freeze module.** `source/JunctionLocalInvFreeze.lean` is built as `build/JunctionLocalInvFreeze-001.json`:
  - exit 0, zero warnings, std3;
  - source `87b37980c1a9…`, olean `c3aab45f95b0…`, environment `ecebcf2f8f8d…`;
  - byte-identical to probe run `003`.
  - It imports the target, the committed `JunctionEndpointReadout` (`386b301c4`) and my `FullLocalArc` (`9ca5a5378`), and states the literal raw consumer `junctionLocalInverseRaw`.
- **Environment.** My objects directory, then my `actual_full_local_arc_track_formula/objects`, then Codex-2's COMMITTED `actual_junction_track_piece_cover` LEAN_PATH verbatim (1112 entries). The new module names `JunctionLocalInv*` were checked unused.

## Phase normalisation (checked BEFORE any proof; the spec IS consistent with the original formulas)

Sources: `jDiskInv`/`jDisk` (`JunctionDisk.lean`), `portMap (k, true) = signedSwap` with `planeTwist = conj` for the negative sign (`SmoothAtlasTarget.lean`), `diskPoint = portMap (homeo p) + (c, 0)`, `epsilon`/`phaseConstant`, and my full-local-arc pieces.

**Track near the junction.** On the local half the actual track patch point has `closedRealization p = (A • e^{iθ₁}, B • e^{iθ₂})`, with `A, B > 0` and constant angles:
- left end (`τ ≈ 0`): `θ₁ = θ₂ = π/2` for both signs (the positive single piece; the negative LEFT piece, `L ≤ π/2`);
- right end (`τ ≈ 1/2`): `θ = π/2` for the positive sign, and `θ = 3π/2` for the negative sign (the RIGHT piece, `L ≥ 3π/2`).

**Port-disk point `x = diskPoint p`.**
- Left port (`portMap = id`): `x.1 - c = A e^{iπ/2}` and `x.2 = B e^{iπ/2}`.
- Right port (`signedSwap`): `x.1 - c = twist(B e^{iθ₂})` and `x.2 = twist(A e^{iθ₁})`.
  - Positive sign (twist = id): `B e^{iπ/2}` and `A e^{iπ/2}`.
  - Negative sign (twist = conj): `conj(B e^{i3π/2}) = B e^{iπ/2}` and `conj(A e^{i3π/2}) = A e^{iπ/2}`.

**Junction polar angles of `jDiskInv c x`.** `α = argAt (π/2) (x.1 - c) = π/2` exactly, by `argAt_polar` with a positive radius. And `θ' = argAt (π/2) x.2 + ε α - phase`:
- positive sign: `π/2 + π/2 - π = 0`;
- negative sign: `π/2 - π/2 - 0 = 0`.

So `(jPolarC q).2 = ⟨π/2, 0⟩ = (π/2 : ℂ)` once `jDisk c (jPolarC q) = x`. That identity follows from `jChart_parent`, `blockIn` injectivity, `cdisk_injective` and `jDiskInv_jDisk` (`jPolarC_OK`). No contradiction with the target was found.
