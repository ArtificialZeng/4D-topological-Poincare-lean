# Actual half-disk parameter bundle — final author integration gate

2026-10-17. **FINAL PASS**, official Lean 4.35.0; session `33867` exited zero.
This is an author integration check of all six frozen modules. This reviewer authored Geometry, so this report does **not** represent an independent peer review of the whole six-source bundle. The new Derivative module, authored by supported_avoidance, received the separate complete semantic read below.

## Source and public inventory

| Module | Public declarations | Frozen SHA-256 |
| --- | ---: | --- |
| `HalfDiskParameterMap` | 33 | `67bdee89b20119fc9cbee0b97c855b89cd09b75f39309fd58c53495707d3a0ff` |
| `HalfDiskParameterGeometry` | 16 | `016308b0bfc391df6674a3fd3fb30a3181d3ef5a5c28b0fc5a3daa1a145aa2cb` |
| `HalfDiskParameterDerivative` | 1 | `5cfe4fe8d95f4719dc11bca4c240d3a1a7b145c7975ce77739d85e751133e948` |
| `HalfDiskParameterComposition` | 2 | `e73d485f6b9ddae03f03a6e46a7c341440b7225c54593bc54ec1a8b9a0acd51c` |
| `HalfDiskClearingInputs` | 5 | `de02838df86f29bb0be28839079156219d3baefbcb10d99f8855f12de6b7421c` |
| `ParameterizedClearingBoundaryData` | 1 | `6db582c2a1c0bf73398fbee050da5c24175609dfbcf540ebe1ea475451f97696` |

Total: **6 sources / 58 public declarations**. `inventory.json` includes every explicit public declaration and each private helper with source line numbers. The parser handles indentation, modifiers, and same-line attributes and cross-checks a separate declaration census.

## Actual fresh execution and dependency boundary

All six source files were compiled in dependency order into an initially empty `parameter-bundle-evidence/objects/`. Every source compilation exited zero with an empty diagnostic log and no warnings. All 58 public declarations were then queried; every dependency axiom belongs to the standard set `propext`, `Classical.choice`, `Quot.sound`.

The normal consumer directory and the old band author directory were removed from the object search path. A preflight scan found **no object fallback for any of the six new module names**. Previously verified caches were explicitly supplied in front of the remaining clearing environment: the independently checked `ClearedBoundaryTransfer` object, then the old 25-module band/consumer gate objects. The original finite-family, reference, project and Mathlib prerequisites remain reused caches; this is not a transitive-object or whole-project rebuild.

Actual recursive source-import traversal used the old boundary `RelativeSmoothGerm` precedence and recorded **5994 header source files**. **6680** total source/config/verification/cache-object hashes were equal before and after execution. These include all six new sources, the prior source verification records, every old25 object, the transfer object, and the actually resolved nonpackage cached prerequisite objects. The source SHA values match the final input snapshot exactly. Forbidden tokens and unresolved imports are absent.

Reproduction script: `verify_parameter_bundle.py`. It intentionally requires an empty output object directory and preserves the completed run. Final evidence: `parameter-bundle-evidence/verification.json`, `inventory.json`, `declarations.json`, `axioms-by-declaration.json`, `source-hashes-{before,after}.json`, `fresh-object-hashes.json`, `cached-nonpackage-objects.json`, and `environment.json`. Combined freeze: `parameter-bundle-source-freeze.json`.

The preexisting `verify_bundle.py`, original environment files, old evidence directories, and every Lean source were left unchanged by this integration task.

## Independent semantic read of HalfDiskParameterDerivative

The entire 70-line Derivative source was read, including all private helpers. No defect or stronger hidden hypothesis was found.

1. Its private `verticalInverse` is an actual formula, `(x,Y)↦(x,2Y−sqrt(1−x²))`. The theorem `verticalInverse_vertical` proves a left-inverse equality on the whole plane by coordinate algebra; it does not assume an inverse function theorem or injectivity.
2. Smoothness at the point of the forward vertical map requires `height z>0`. Smoothness of the inverse at its actual image requires the same condition, because `height(vertical z)=height z` exactly. Thus the two differentiability facts used in `fderiv_comp` are supplied at the correct two points.
3. Differentiating the actual global left-inverse identity gives a linear left inverse of `fderiv ℝ vertical z`. Applying that linear map to an equality of derivative values proves injectivity. No determinant sign, framing label, or wanted immersion conclusion is supplied as a hypothesis.
4. The public `injective_fderiv_phi` uses the actual ambient-neighborhood equality `phi_eventuallyEq_vertical`, rather than an equality merely on the disk. The existing map theorem derives strict positive height for **every** closed-disk point outside the two corners. Hence the result includes the other boundary points and concerns the full ambient derivative, not a one-sided derivative or two line-complements.

This confirms the exact regularity input needed by the concrete filling-composition consumer. The derivative source does not prove a global diffeomorphism or a determinant normalization, and neither is required by its one public conclusion. Its sole public theorem was also freshly rebuilt and queried within this gate, against the newly rebuilt actual Map source.

## Geometric scope

The bundle closes the explicit source-shape bridge: one actual whole-plane map has the full closed/open/boundary image correspondence, finite corner smoothness and closed-disk derivative injectivity; these are used by the original half-disk boundary-data consumer. It does not produce arbitrary initial smooth boundary germs, paired arcs, general-position fillings, or the raw full-fiber/transverse boundary conditions of the original problem. No complete Freedman lemma or original theorem is claimed.
