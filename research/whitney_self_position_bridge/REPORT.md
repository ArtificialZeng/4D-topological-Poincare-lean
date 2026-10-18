# Compact-source self-position bridge

Author: `cell_stretching`. These new modules leave the four prior frozen Whitney modules, the parent's `WhitneySelfPosition.lean`, and all canonical/reference/configuration sources unchanged.

## Actual compiled contracts

`CompactImmersionSeparation.lean` proves, in namespace `Poincare4D.WhitneySelfPositionBridge`, a uniform quantitative stability theorem for an actual `C∞` map `δ : ℂ → ℂ × ℂ` immersed on a compact convex set `S`. It constructs `ε > 0` and `r > 0`, **before** the perturbation map `g` is selected, such that every globally smooth `g` satisfying

```lean
∀ z ∈ S, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε
```

is immersed on `S`, and any distinct `x,y ∈ S` with `g x = g y` satisfies `r ≤ dist x y`.

The closed-ball terminal is:

```lean
exists_uniform_self_separation (δ : ℂ → Ambient)
  (hδ : ContDiff ℝ ∞ δ) (R : ℝ)
  (himm : ∀ z ∈ closedBall (0 : ℂ) R,
    Function.Injective (fderiv ℝ δ z))
```

Its returned conclusion has the quantifier order `∃ ε > 0, ∃ r > 0, ∀ g, ...`. No immersion on a larger ball is assumed. The derivative error need only be controlled on the **original** closed ball, not on the whole plane or a larger neighborhood. `R > 0` is unnecessary: the statement also handles a point or empty ball. The generic compact-convex theorem is `exists_compact_convex_self_separation`.

`isCompact_self_coincidences` then proves the **actual** distinct self-coincidence pairs compact from this positive separation, rather than pretending that deletion of the diagonal preserves compactness. In particular all such pairs lie in the fixed compact set

```text
(S × S) ∩ {p | r ≤ dist p.1 p.2},
```

where the same `r` works for every derivative-close perturbation.

## Finite exceptional set: direct consumer

`FiniteSelfExceptionSet.lean` actually consumes this separation with `g = δ` and then consumes the previously proved `WhitneyFinitePatchPosition.finite_regular_fiber_on`.

Its input transversality is the literal derivative statement

```lean
∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
  δ p.1 = δ p.2 →
  Function.Bijective (fderiv ℝ (difference δ δ) p)
```

for `difference δ δ (z,w) = δ z - δ w`. No finite self-intersection hypothesis is supplied.

The actual ordered set is

```lean
selfPairs δ S =
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ δ p.1 = δ p.2}
```

and the actual exceptional source set is `exceptionalSet δ S = Prod.fst '' selfPairs δ S`. The ordered pair set includes both orderings, so its first projection includes both ends of every coincidence. It is first proved compact by uniform separation, then finite as the regular zero fibre of the actual difference map on that compact set. Its projection is therefore finite and lies in `S`.

The requested direct terminal is

```lean
exists_finite_exceptionalSet δ hδ hS hconvex himm htransverse :
  ∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
    ∀ z ∈ S \ E, ∀ w ∈ S, δ w = δ z → w = z
```

`unique_off_exceptionalSet` is proved from the actual pair projection. Neither uniqueness nor the finite exceptional set is a structure field or input assumption.

## Proof of the uniform radius

1. On the compact set `S × sphere (0 : ℂ) 1`, the actual function `(z,u) ↦ Dδ(z)u` is continuous and never zero by the immersion hypothesis. The existing reference compact-nonvanishing lemma gives a genuine uniform `m > 0`. Normalizing any nonzero source vector then proves `m * ‖u‖ ≤ ‖Dδ(z)u‖` on `S`.
2. Uniform continuity of `Dδ` on `S` gives `r > 0` for derivative variation less than `m/4`. Take `ε = m/4`.
3. Operator-norm estimates show every derivative-close `Dg(z)` is still injective.
4. If `x,y ∈ S` and `dist x y < r`, every point of their segment lies in `S`, and stays within distance `r` of `x`. Hence `Dg` differs from the single fixed linear map `Dδ(x)` by at most `m/2` throughout that segment.
5. Apply the actual convex-set mean-value estimate to `g(z) - Dδ(x)z`. If `g x = g y`, its endpoint difference is `-Dδ(x)(y-x)`. The lower bound `m * ‖y-x‖` and upper bound `(m/2) * ‖y-x‖` force `x = y`.

This is a two-dimensional source-vector argument. It does not incorrectly apply a scalar nonzero-derivative criterion to a plane map. It follows the reference periodic immersion proof's quantitative strategy, but proves the missing real-two-dimensional version using operator norms and all unit directions.

## Frozen files and verification

- `CompactImmersionSeparation.lean`: SHA `e48a4a2bbe62ee9454f82652effe4218d9bbaa8ffba51fa4e53f6b6151587d3d`.
- `FiniteSelfExceptionSet.lean`: SHA `551742279e6a5f0345be9cf5ef825a9846da76f56d50004f529c5d039b87c8e0`.

Both direct whole-source checks passed with exit 0 and empty diagnostics, sessions 13036 and 3225. The first-source author fresh gate also completed **PASS**: one fresh complete source, four public queries, standard three axioms, 5,291 actual import-header sources / 5,330 tracked hashes unchanged. Its evidence is preserved in `evidence/verification.json`.

The combined two-source fresh author gate **FINAL PASS** completed in session 19962 with exit 0: two fresh full-source objects, all 12 public queries using only the standard three axioms, 5,293 actual import-header sources / 5,332 tracked hashes unchanged, zero forbidden tokens and zero unresolved imports. The checker is `verify_finite.py`; the authoritative result is `finite_evidence/verification.json`, with full commands, fresh objects, every public query, and actual import-header/configuration before/after hashes. The frozen two-source list is `finite-source-freeze.json`. Existing raw Whitney modules are cached, hashed dependencies rather than claimed new fresh proofs; the author's reviewed source code was not edited.

The needed reference `DifferentialGeometry.Topology.Compactness.Nonvanishing` was actually compiled with the official toolchain into its normal generated `.lake` cache, with empty diagnostics. `reference-build.json` and `reference_Nonvanishing.log` record this prerequisite build. The existing full reference-object overlay needed a link to that new generated object; no reference source or configuration was changed. The proof imports and uses the original lemma, rather than substituting an assumption.

## Exact remaining scope

The uniform separation theorem does not assume self-transversality and does not imply it. The finite-set consumer explicitly requires actual self-transversality at every distinct coincident source pair, which the parent's separate self-position construction is intended to provide. This batch does not claim that construction, a bound of two on coincidence multiplicity, triple-point exclusion, ambient injectivity/isotopy, or existence of the original Whitney filling. It gives the requested quantitative compactness bridge and then the genuine finite-`E`/uniqueness consumer under that precise derivative hypothesis.
