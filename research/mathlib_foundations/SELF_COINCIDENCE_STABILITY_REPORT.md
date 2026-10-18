# Compact-pair self-coincidence stability

Status: final author PASS on Lean 4.35.0 and Lean 4.36.0-rc1. This is an
author verification, not an independent peer review. No canonical, reference,
configuration, or previously frozen source was changed.

## Source and precise scope

`SelfCoincidenceStability.lean` has exactly two public theorems. Its final SHA256
is `d3ea01e50e3e3e5265f6748afc709a480913fa79c43541322f279d8232929018`.

* `norm_fderiv_prod_self_sub_self_le` bounds the operator-norm error of the
  self-coincidence derivative by the sum of the two derivative errors at the
  source pair. It assumes differentiability of both maps at both points, and
  requires neither source finite-dimensionality nor target completeness.
* `IsCompact.exists_pos_forall_injective_fderiv_self_coincidence_of_norm_sub_lt`
  assumes a finite-dimensional real normed source, an arbitrary real normed
  target, a compact set `s : Set (E × E)`, a `C¹` map `f`, and injectivity of
  the actual self-coincidence derivative at every old coincidence in `s`.
  It produces one positive threshold. Any `g` differentiable at both
  projections, with value and derivative errors below that threshold at both
  projections, has injective actual self-coincidence derivative at every new
  coincidence in `s`.

The set need not be a product. No continuity of `g` or its derivative away
from those projected points is required. The theorem does not remove diagonal
pairs, assert finiteness of self-intersections, or extend control beyond `s`.
The caller supplies an appropriate compact pair set and old regularity.

## Proof and reuse

The self-difference map `q ↦ f q.1 - f q.2` is `C¹`. Apply the existing
`CompactRegularStability` zero-regularity threshold `η` to that map, then take
`ε = η / 2`. Both value errors add, and the first theorem proves that the
derivative errors add as well. Thus both required errors are strictly below `η`.

The frozen `CoincidenceStability.lean` handles perturbation of only the first
map against a fixed second map. It was read for comparison and left unchanged.
The new proof uses the same elementary derivative/continuous-linear-map norm
calculation, extended to changes at both projections. It imports only the
Mathlib-only `CompactRegularStability` foundation and two Mathlib calculus
modules. The frozen prerequisite SHA256 is
`56025743d4d1f4363ac34c9a656e83b012a42b3898c20139f3c1e3d20179e18a`.

## Reproducible author checks

Run `python3 research/mathlib_foundations/verify_self_coincidence_stability.py`.
For each version it clears its own object directory, freshly compiles the
prerequisite and the complete new source, then queries all two new public
declarations. No previous foundation author objects or project/reference
objects are on the search path. Normal cached dependencies from that version's
Mathlib packages are reused; those dependencies are not rebuilt.

| Toolchain | Mathlib commit | Fresh complete sources | Own queries | Header / tracked hashes |
| --- | --- | --- | --- | --- |
| 4.35.0 | `56a005855ea17e0b0958f73ec801ae140b0a1679` | prerequisite + own, zero diagnostics | 2, standard three only | 3954 / 3959, unchanged |
| 4.36.0-rc1 | `fbc1661a327737928fe9d69b74f7deaa09eecfbc` | prerequisite + own, zero diagnostics | 2, standard three only | 4015 / 4020, unchanged |

The standard axioms are `propext`, `Classical.choice`, and `Quot.sound`.
Forbidden-token, special-option, and unresolved-import counts are zero.
Evidence is in `self-coincidence-stability-435/verification.json` and
`self-coincidence-stability-436/verification.json`; the final manifest is
`SelfCoincidenceStability-freeze.json`.
