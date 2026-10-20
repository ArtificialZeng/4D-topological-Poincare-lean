# Actual coface/window frontier — author-ready checkpoint

Scope: `research/git_codex/target_window_quadrant_cell/`. Root owns Git and the shared registry. Dependency checkpoint: `7f7d3bbdee3158d04395f69eb2ee0f3a22716692`.

## Proven geometry

All declarations are in `Poincare4D.ActualBoundaryPsi.TargetWindowFrontier`.

- `original_coface_boundary_mem_frontier` proves, for **every original gauge pair**, that an original corrected coface point with transverse norm exactly `2`, when it is in `actualBox`, lies in the actual exterior's frontier in the original `BoundarySphere 1`.
- `actualBandPoint_mem_frontier` specializes this to the **entire** original floor band, including its flat seams. `actualBandPoint_eq_original` identifies the point with the explicit original corrected coface parameter; it does not use a replacement groove.
- `bandPt_mem_frontier_targetWindowCoord` and `windowR_bandPt_mem_frontier_targetWindowCoord` prove that the complete floor and ceiling bands lie in the frontier of the **same literal unwrapped targetWindowCoord** used by the frozen checkpoint.

The actual proof uses radial parameters with unchanged original longitude and transverse coordinate `t • a.2`. Strict `t<1` points lie in the deleted original corrected coface interior, while `t=1` is retained by original target injectivity and the previously proved gauge equality. Continuity then puts the retained endpoint on the frontier. The coordinate proof uses the actual piecewise level formula for **all** transverse parameters, plus the original `tubeChart_sym` for tube B. No strict-window hypothesis is added: deleted radial points remain outside the exterior even if they leave its closed level interval.

## Validation

Official Lean 4.35.0; inherited checkpoint/Claude objects read-only; no unchanged library rebuilt. Three mathematical modules have empty final logs:

- `ActualTargetBandFrontier-005.json`
- `ActualBandRadialCoordinates-003.json`
- `ActualBandCoordinateFrontier-002.json`

Final `Audit-001.json` audits **ALL25 owned declarations**, including generated/internal declarations: standard three axioms only; no owned axiom, unsafe/partial declaration, or `implementedBy`. Each of the four principal frontier theorems also has its explicit transitive axiom print.

Successful source/object hashes, commands and logs are in `COMPILATION_BINDINGS.json`; fixed inherited bindings are in `SOURCE_BINDINGS.json`. `host-files.txt` is the precise commit manifest. No commit SHA for this new checkpoint has been invented.

## Cell design result and residual

`CONTRACT.md` records the exact source evidence and the rejected six-raw-carrier proposal. The source's two meridian disks are capped-hook regions removed from coordinate planes; its "eight half-faces" is not a compiled six-disk incidence pattern for a cube. Six raw carriers have not been packaged as disk faces or used as a ball certificate.

The straight sign-quadrant candidate is **unsupported as the proposed six-disk-face contract**. No theorem here disproves that region is a ball. The missing interface is the literal capped hook/cut regions, their planar disk decompositions and compatible face incidences. Root will resolve that interface with the original geometry author through Git.

No actual quadrant-cell homeomorphism, six-face sphere, four-cell product, `FullProductExists`, E2, boundary psi, or original Freedman/Poincare theorem is proved. The new frontier results are necessary geometry for the eventual literal cell-boundary identification.
