# Preferred framing versus a self-extension of the outer twist

Status: source-grounded mathematical obstruction and exact missing Lean
producer identified. No new Lean theorem, formal counterinstance, or global
target change is claimed. Human expert: NOT_REVIEWED. Original Freedman/Poincare
formalization remains NOT_COMPLETE.

## Conclusion for the next action

Do not try to construct the parent `P` in
`ActualGeometricControlContract.RawCorrectedFullTraceQuestion` by extending
`markingTwist`. Its first conjunct requires a nonzero meridional twist of the
same boundary solid torus to extend to a self-homeomorphism of the same raw
parent. For a nullhomologous knot in a closed oriented three-manifold, that is
impossible. Here the original outer core is already proved based-nullhomotopic
in the actual raw boundary, and the one-kink correction is +2 or -2.

The argument below is a genuine peripheral-homology obstruction, not an
inference from coordinate winding. Its remaining Lean dependency is the actual
boundary-knot exterior's peripheral homology calculation. That calculation is
not present in the inspected sources. Consequently the exact Lean proposition
is still UNREFUTED in the current kernel library. The metamathematical argument
also needs the intended oriented-manifold and locally flat solid-torus
interpretation of the explicit quotient; the existing atlas and positive
transition results are relevant evidence, not a packaged Lean proof of all
those hypotheses.

The one concrete next proof task is:

> In the actual raw boundary with the original outer core deleted, prove that
> the original outer product longitude is `2 * signedKinkSum` times the actual
> meridian in the fundamental group's abelianization, and that this meridian
> has infinite order.

This simultaneously verifies the raw-versus-preferred framing convention and
supplies the invariant needed to refute this overstrong parent self-extension
interface. It does not replace geometric control or prove that the raw tower
is a true zero-framed paper tower.

## Exact existing objects and sources inspected

All paths in this section are relative to `/Users/zeng/Lean4D-worktrees/codex`,
except the primary paper path explicitly identified below. `SOURCE_EVIDENCE.json`
records their actual SHA256 values; the files were not changed.

* `research/git_codex/actual_geometric_control_contract/GeometricControlContract.lean:79`:
  the parent is a self-homeomorphism of `FiniteKinkPlumbing.Space s`; its whole
  outer-torus condition is pointwise, with identical input parameter `z`.
  The child conditions cannot weaken that parent condition.
* `stable435/formal/Poincare4D/FiniteCorrectedOuterMark.lean:21,32,56,61`:
  `correction s = -2 * sum_k (if s k then -1 else 1)`;
  `correctedMark s = outerMark s ∘ markingTwist s`; in actual angular and complex
  normal coordinates the twist is `(theta,w) ↦ (theta, phase(theta)^c * w)`.
* `research/git_codex/actual_raw_corrected_trace_bridge/RawCorrectedOneKinkCalculation.lean`:
  `correction_one`, `correction_one_ne_zero` prove `c = if s then 2 else -2`.
  Its comment correctly says the normal winding computation is not itself an
  ambient obstruction.
* `research/git_codex/actual_finite_raw_boundary_filling/FiniteRawBoundaryFilling.lean:34`:
  `boundaryCore_null_in_boundary` is the actual original boundary-core based
  nullhomotopy for every finite `n`; `boundaryCoreNullHomologous` is the same
  class's image in pi1 abelianization. This is a continuous disk, not an
  embedded or framed disk.
* `stable435/formal/Poincare4D/FiniteKinkBoundaryAtlas.lean:56,65,80`:
  the literal `boundarySet` is the manifold boundary for an actual compatible
  half-space atlas. `FiniteOrientationTransitions.positive_actual_overlap`
  proves the actual interior coordinate overlaps have positive real determinant.
  These are not a ready-made peripheral homology calculation.
* `research/git_codex/actual_finite_raw_boundary_filling/FiniteRawBoundaryAnnulus.lean:120`:
  the actual port longitude is homotopic through the actual plumbing boundary
  to the opposite port's signed normal meridian. Both signs and both ports are
  retained. This is the concrete local input for the next peripheral calculation.
* `stable435/formal/Poincare4D/FiniteKinkChildrenAttachment.lean:18` and
  `stable435/formal/Poincare4D/Freedman/Casson/FiniteCancellation/ExplicitCorrectedAttachment.lean:19,84,216`:
  the old parent leg uses the chosen `FiniteKinkGeneratorTubes.tube`; the
  corrected leg uses the literal explicit tube. `reparamHomeomorph` compares
  the corrected adjunction to a raw-child adjunction with the inverse twist on
  the parent leg. It does not prove that the old chosen whole tube is the
  explicit whole tube or that a parent self-homeomorphism absorbs a root twist.

Primary paper: the read-only local
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.
Printed pp. 376–378, text lines 858–869 distinguish the preferred zero linking
parameterization from the raw self-plumbing product parameterization, whose
linking is twice the signed kink count. Text lines 926–932 require zero-framed
attaching circles. Printed pp. 393–394, text lines 1552 onward state Theorem 5.1
for a true six-stage tower; lines 1573–1591 again require zero framing and the
preferred framing of the thickened Whitehead-link components. The paper does
not assert that changing an attaching parameterization extends to a
self-homeomorphism of the same kinky handle.

## The obstruction, with its hypotheses and proof

Let `Y` be a closed oriented three-manifold, let `K` be a tame oriented knot
nullhomologous in `Y`, and let `N = S1 × D2` be a closed tubular neighborhood of
`K`. Put `E = Y \ int(N)` and `T = ∂N`. Use the product longitude `lambda` and
positive meridian `mu` as the basis of `H1(T; Z)`.

There exists an integer `r` such that

```
i_E(lambda) = r i_E(mu),       i_E(mu) has infinite order.                 (1)
```

Here is why nullhomology suffices, without assuming the filling disk is
embedded. Nullhomology gives a bounding integral two-chain (equivalently a
Seifert surface after the usual three-manifold general position construction).
Removing its part in `N` gives a relative two-chain in `E` whose boundary on
`T` is `lambda - r mu`, with longitude coefficient one. Hence the first part
of (1). The meridian is primitive and of infinite order: cap this relative
chain by radial annuli to `K`, or use the same chain to define the integral
linking character of the exterior, which evaluates to one on the meridian.
Equivalently, excision and Poincare–Lefschetz duality identify the possible
obstruction to meridian survival with intersection against `[K]` in `Y`;
`[K]=0` makes that obstruction zero. These are standard manifold arguments to
be instantiated, not facts presently supplied by the Lean boundary filling.

Suppose a self-homeomorphism `f` of `Y` restricts on the ENTIRE `N` to

```
(theta,w) ↦ (theta, exp(2 pi i c theta) w).                                (2)
```

It preserves `N`, hence gives a self-homeomorphism `f_E` of `E`. On `H1(T)`
its action is

```
mu ↦ mu,                       lambda ↦ lambda + c mu.                   (3)
```

Naturality of the inclusion `T → E`, applied to (1), gives

```
0 = (f_E)_* i_E(lambda - r mu)
  = i_E(lambda + (c-r) mu)
  = c i_E(mu).
```

By infinite order in (1), `c=0`. This proof does not assume that `f` preserves
any immersed core disk, its normal projection, or a selected nullhomotopy.
It does not assume that `f` is orientation preserving: the exact action (3)
and the kernel relation already suffice.

For the actual parent, any homeomorphism of the raw four-manifold preserves
its intrinsic manifold boundary (topological invariance of boundary). A
reusable proof pattern using invariance of domain is already present in the
private `boundary_iff_homeomorph` in
`stable435/formal/Poincare4D/Freedman/Proper/BoundaryEndAdapter.lean:15`.
The full outer condition forces exactly (2) with `c = correction s`, because
`outerMark s` is an embedding. The same condition fixes the original outer
core pointwise. Thus (1) would force `correction s = 0`.

Taking `n=1` gives `c=+2` or `c=-2`, contradiction. This contradicts the FIRST
parent conjunct for either sign and every choice of children; no inspection
of the third child-leg conjunct is needed. This is an obstruction to THIS
INTERFACE, under the explicitly stated manifold hypotheses. It is not an
obstruction to Freedman's theorem or to identifying a correctly framed tower
with its paper model.

## Exact missing Lean producer and shortest actual route

Use the actual punctured boundary, not the full core-disk complement:

```
Y_s := FiniteKinkBoundary.BoundarySpace s
K_s := range (ActualFiniteRawBoundaryFilling.boundaryCore s)
X_s := {y : Y_s // y ∉ K_s}
```

At full normal radius and actual angle zero choose `p_s`, which is fixed by
the twist. Let `H_s = Abelianization (FundamentalGroup X_s p_s)`.
Define `mu_s` by rotating the positive complex normal disk at base angle zero,
and `lambda_s` by the actual outer base circle at constant positive normal
radius, both included into `X_s`. In multiplicative abelianization notation
the minimum sufficient actual output is

```
∃ r : Z, lambda_s = mu_s ^ r ∧
  Function.Injective (fun j : Z => mu_s ^ j).                              (4)
```

For faithful preferred-framing recognition, the desired stronger output is

```
lambda_s = mu_s ^ (2 * sum_k (if s k then -1 else 1)) ∧
  Function.Injective (fun j : Z => mu_s ^ j).                              (5)
```

These are exact mathematical API specifications; the display is not a
typechecked declaration, an assumption added to the original theorem, or a
wrapper claimed as progress.

The local geometry for (5) is already concrete. Keep the original outside
source disk at full positive normal radius; its outer boundary is `lambda_s`
and its holes are the actual port longitudes. The existing signed plumbing
annuli identify each hole class with the opposite-port meridian, with sign
`if s k then -1 else 1`. DS178's actual outside-base paths transport these
normal circles to `mu_s` while the nonzero normal radius keeps them away from
`K_s`. The punctured-disk boundary relation in abelianization then gives
the exponent in (5). This must be done before the existing hole caps are
added: those caps hit the outer core, so the completed boundary nullhomotopy
does not itself live in `X_s`.

The separate infinite-order assertion must come from an actual meridian
detector or relative integral homology/excision. One explicit detector route
is to normalize the normal phase on the outside boundary, multiply by base
phase factors of degree `if s k then -1 else 1` around BOTH ports of kink `k`,
and extend across each signed local `T2 × I` plumbing boundary. Its two end
degree vectors agree by the signed coordinate interchange. This is a
construction plan, not an existing globally glued circle-valued map; matching
the full boundary functions, including their other-port phase factors, must
be proved. A local winding formula alone is insufficient.

After (4), package boundary invariance and the actual punctured-boundary
homeomorphism induced by the hypothetical `P`, and prove the forced loop
action (3) in `H_s`. The resulting terminal can have precisely this shape:

```
correction s ≠ 0 →
  ¬ ∃ P : FiniteKinkPlumbing.Space s ≃t FiniteKinkPlumbing.Space s,
      ∀ z, P (FiniteKinkPlumbing.outerMark s z) =
        FiniteCorrectedOuterMark.correctedMark s z
```

The one-kink full-question counterinstance is then immediate, but should not
be advertised as Lean-proved until those actual producers are compiled and
audited. No generic algebra-only obstruction theorem was added here to stand
in for (4) or (5).

## Faithful geometric-control consequence

The missing faithful producer is the original actual block WITH ITS
PREFERRED outer parameterization and actual zero-framed generator tubes
recognized as the standard Kirby/Whitehead kinky-handle pair. It must retain
the entire attaching solid tori and generator traces, and ultimately smooth
control required by Theorem 5.1. A comparison with an independently zero-framed
paper model may identify the corrected outer parameterization with the paper's
zero parameterization. Such a comparison does not require a self-homeomorphism
of the raw block changing its product longitude to a different framing.

This note does not edit the existing contract, choose a replacement global
target, declare a raw six-stage tower recognized, or erase the old model. It
recommends proving (5) next and then reviewing the self-extension interface
with the actual counterinstance in hand.

## Validation and provenance boundary

No mathematical Lean source was written; official-4.35 compilation and a new
owned-declaration std3 audit are NOT_RUN / NOT_APPLICABLE for this note. There
is no formal no-go receipt. Existing finite-filling source SHA256 values were
checked against `FREEZE.json`; existing main and all181 std3 receipts were
reused without recompilation. Existing one-kink correction source was checked
against `READY_CP1.json`. The supplied candidate/dependency commits are recorded
as provenance supplied by the parent task; no Git operation was performed.
No imported source, synced source, global state, model/UI setting, or other
worker's output was changed. Only this new task directory is writable.
