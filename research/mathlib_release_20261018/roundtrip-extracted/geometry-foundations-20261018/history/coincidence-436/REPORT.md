# CoincidenceStability — independent dual-version PASS

Read the entire final source and both public proofs. No mathematical or
implementation defect was found; no source was edited. Final SHA256:
`e884655902972e6f9bf17da07710b7fd72598892e13e91dd31d38afc5b9b656a`.

Independent run `28883` freshly compiled both `CompactRegularStability` and
`CoincidenceStability`, then individually queried all four public declarations
and printed their full types, on both toolchains. Every complete source log
is empty; all compiler/audit runs exited 0. Only `propext`, `Classical.choice`,
and `Quot.sound` occur.

| Toolchain / Mathlib | Actual recursive source headers | Total tracked hashes |
|---|---|---|
| Lean 4.35.0 / `56a005855ea17e0b0958f73ec801ae140b0a1679` | 3954 | 3958, unchanged |
| Lean 4.36.0-rc1 / `fbc1661a327737928fe9d69b74f7deaa09eecfbc` | 4015 | 4019, unchanged |

Evidence: `evidence_coincidence-435/verification.json`,
`evidence_coincidence-436/verification.json`, their complete source logs and
`AxiomAudit.lean` files, plus `coincidence-review-summary.json`.
`verify_coincidence.py` reproduces this check using the ordinary Mathlib-only
environments. No project-canonical or differential-geometry reference path is
present. Cached Mathlib objects were reused, not globally rebuilt.

The new independent semantic review scope is **CoincidenceStability: one source,
two public declarations**. Reviewer-authored `CompactRegularStability` is an
explicitly separated prerequisite: it was freshly rebuilt and its two public
declarations were also queried, but is not represented as independently
self-reviewed. Its unchanged prerequisite hash is
`56025743d4d1f4363ac34c9a656e83b012a42b3898c20139f3c1e3d20179e18a`.

The derivative estimate uses actual local differentiability of `f`, `g`, and
the fixed `h` at the two projected points. After the chain rule, the common
second-coordinate derivative cancels, leaving exactly
`(fderiv g - fderiv f).comp fst`. Since the product has the maximum norm,
`‖q.1‖ ≤ ‖q‖` gives the stated factor-one operator-norm bound. No finite
dimension, target completeness, or global differentiability hypothesis is
needed by that lemma, and no nontrivial-source assumption is hidden.

The compact theorem applies the actual compact regular-zero stability theorem
to the actual difference map `(x,y) ↦ f x - h y`. Both value and derivative
errors are controlled, so **new** coincidences are covered as well as old ones.
The perturbed `g` need only be differentiable at the first projections of the
specified compact pair set. Its value difference is literally `g x - f x`, and
the preceding derivative estimate supplies exactly the second bound needed by
the prerequisite theorem. The conclusion is injectivity of the actual
coincidence-map derivative; no desired derivative sign, final regularity field,
or target equality is supplied as an assumption.

There is no convexity, target finite-dimensionality, or target completeness
condition. The source factors are finite-dimensional real normed spaces, as
required by openness of injectivity on their product. The conclusion is confined
to the selected compact source-pair set. It does not establish control over all
noncompact second-source parameters, proper localization, or preservation when
both maps are simultaneously changed without additional estimates. In
particular, the factor-one estimate uses that `h` is fixed. This is a valid
small Mathlib-only consumer, with no claim of new research-level mathematics or
guaranteed upstream acceptance. No PR, canonical, or reference edit was made.
