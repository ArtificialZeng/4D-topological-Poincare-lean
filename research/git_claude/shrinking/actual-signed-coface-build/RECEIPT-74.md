# Compile and axiom receipt 74 — E2.7k–l: the Hopf region, and the kept chart pasted and descended to the torus

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 70 (explicit Hopf chart) and 73 (outside chart).
- Sources (`research/git_claude/shrinking/`):
  - `ActualBoundaryPsiHRegion.lean`, 278 lines, sha256 `065ef9ba33bf80d42e8063330294a363858070ac21336da28c0fa68d16830855`;
  - `ActualBoundaryPsiPasteK.lean`, 319 lines, sha256 `c50fc8cc82456e3bde46cddf3436b90daa9e500f44d04784500e9eef8b8d5e60`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty logs (`compile-psi-e2p-*.txt`).
- Owned audit (`AuditPasteK.lean.txt`): `AUDIT-PASTEK owned declarations=87 nonstandard=0` (`audit-psi-e2p.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2p.lean.txt`, `control-psi-e2p.txt`; exit 1). All three fail semantically:
  1. The positive-sign Hopf region is claimed to start on port `-1`. The goal left is
     `annulusPage (portSigma false, ·) = annulusPage (portSigma true, ·)`.
  2. The right side of the kept chart is claimed to be the right kept strip edge. The goal left is
     `pageChart (1/4, leftEdge) = pageChart (1/4, rightEdge)`.
  3. The kept chart is claimed to cover the whole page. The goal left is `keptPage s = univ`.

## Proved

- **The Hopf region** (`HRegion`).
  - `localStrip_sigma_true`: for the negative sign the library local strip stays at height `≤ max (sigA t, x/2)`.
    So above height `ρ` it has not yet bent.
  - **`annulus_kept_iff`**: a Hopf annulus point is kept iff its meridian angle avoids the open strip arc
    `π/2 + (-ρ/2, ρ/2)`. This holds at every height for `s = false`, and at heights `≥ ρ` for `s = true`. The proof
    uses the library `annulus_mem_openTube_iff`.
  - `exists_kept_angle`, `kHinv_surj`, `kept_angle_not_strip`: the kept meridian arc is exactly
    `kHinv '' [-1/4, 1/4]`.
  - The structure `HRegion s` records what the pasting needs:
    - continuity and injectivity;
    - image exactly the kept Hopf points;
    - both port edges;
    - both kept strip edges;
    - outside points only on the port edges.
  - **`hRegFalse : HRegion false`**: the receipt 70 Hopf chart is the whole positive-sign Hopf region.
- **The kept chart** (`PasteK`), for any `h : HRegion s`.
  - `gK`: the Hopf region on `[-1/4, 1/4] × [0, 1/2]`, the outside chart on the rest of `[-1/4, 1/4] × [0, 1]` minus
    the corner disk.
  - `continuousOn_gK`; `gK_inj` (injective up to identifying the two port edges); `image_gK` (the image is exactly
    `keptPage`).
  - Boundary values:
    - `gK_right`, `gK_left`: the kept strip edges `pageChart (Y, ∓ρ)` for every `Y ∈ [0, 1]`;
    - `gK_corner`: the outer marking `outerPage`;
    - `gK_seam`: the two port edges agree.
  - `exists_descend` (generic): descent through `π` from a compact lift region.
  - **`Gtor h : π '' Kpage → Page s`**: continuous and injective, with `range = keptPage`.

## Not claimed

The negative-sign Hopf region (its part below height `ρ`), the shear `W`, `Λ_n`, the band part of the chart, the
isotopy, the window, E2, CP2, ψ.
