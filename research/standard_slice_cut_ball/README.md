# The independent dotted-complement cut ball

**Author gate: FINAL PASS, 2 sources / 51 public declarations.** This is an author verification record; independent review is a separate batch. Initial construction by `geometry_replacement`, completed by `cell_stretching` after handover. All proof sources are frozen.

Run from the project root:

```text
python3 research/standard_slice_cut_ball/verify.py
```

Official Lean 4.35.0. The fresh run compiled both complete sources into this directory's independent `objects/`, then queried every public declaration in `evidence/AxiomAudit.lean`. Both full-source diagnostic logs are empty. The 51 queries use only `propext`, `Classical.choice`, and `Quot.sound`. All 5,029 actual import-header sources and 37 additional tracked configuration/manifest/checker files have unchanged before/after hashes. Forbidden tokens and unresolved imports are empty.

The machine-readable final record is `evidence/verification.json`; frozen hashes and source order are in `source-freeze.json`.

## Exact construction

The dependency `Poincare4D.StandardDottedComplement` defines the independent region

```text
Space ε = {(z,w) : ℂ × ℂ | ε ≤ ‖z‖ ∧ ‖z‖² + ‖w‖² ≤ 1}.
radialBody ε = {(ρ,w) : ℝ × ℂ | ε ≤ ρ ∧ ρ² + ‖w‖² ≤ 1}.
```

For `0 < ε`, `StandardSliceCut.CutSpace ε := I × radialBody ε` is folded by the actual polar map `(t,ρ,w) ↦ (ρ · phase(t),w)`. `phaseTime_eq_iff` proves the complete native interval-to-circle fibers; `fold_eq_iff` then proves that two points have the same fold image exactly when their radial points coincide and their times agree or are the opposite endpoints. The map is surjective, continuous, and a genuine quotient map.

The two complete endpoint feet are actual disjoint closed embeddings of the entire radial body. For the reference tube's closed complex disk, `tubeBody` has literal value `(sqrt(1−‖w‖²),w)`. `tubeLift` is a closed embedding of the entire cylinder. Its endpoints are exactly the two feet at the same tube-body parameter, and its fold is the original reference tube at the positive circle phase `t` with unchanged normal parameter `w`.

For `0 < ε < 1`, the dependency `RadialBodyBall` supplies the genuine three-ball homeomorphism by the actual convex Euclidean cap. `StandardSliceCutBall` constructs an actual homeomorphism from the whole product `I × radialBody ε` to the Euclidean closed four-ball. Its intermediate `ℝ × E3 → E4` map is an explicit linear homeomorphism with cut time as the first coordinate. Convexity, compactness, and nonempty interior of the Euclidean cylinder are proved, and convex-body straightening transports its **whole frontier** to the unit sphere. The proof uses the true Euclidean norm on `E4`; it does not mistake the product's maximum norm for that norm.

Under this single `ballCoordinates`:

* `ballFeet` transports both full feet as closed embeddings into the same true `S³`;
* `ballTube` transports the entire closed cylinder as a closed embedding into that same `S³`, including every normal-disk edge and both time endpoints;
* `ballTube_endpoint` retains the common complete tube-body parameter;
* `ballFold_tube` retains the literal reference tube, positive phase, and complex normal parameter;
* `isQuotientMap_ballFold` and `ballFold_eq_iff` give the entire ordinary quotient in these genuine four-ball coordinates. The only nontrivial fibers are matching points of the two complete feet, in either order.

The tube premises are the actual geometric inequalities `0 < r`, `r < 1`, and `ε² + r² ≤ 1`; none is a desired marking or homeomorphism field. Its radial disk lies on the cap frontier because its Euclidean norm is exactly one, so membership in the sphere is proved for the complete disk, not only its center.

## Scope

This batch constructs the cut four-ball and its complete folded feet/tube contracts for the independently defined dotted complement. It does not yet construct the marked ball comparison between this cut ball and the original parent's standard full-foot quotient. In particular it does not by itself establish a preferred parent Kirby framing, a complete outer-torus pair comparison, or the four-dimensional Poincaré endpoint.
