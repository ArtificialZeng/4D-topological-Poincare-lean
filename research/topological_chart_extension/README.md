# Actual local extensions into a topological Euclidean-atlas target

`ChartLocalExtension.lean` is frozen at SHA256
`525b965775b0596a13bd765831573e8ad9a338336f27db0ac1d7ebac7f28e796`.
Its five public theorems live in `Poincare4D.TopologicalChartExtension`.
The file imports only frozen canonical prerequisites and Mathlib's actual
Tietze extension theorem; it does not alter any canonical or frozen source.

## A single actual full chart

`exists_extension_in_full_chart` takes an actual open embedding
`φ : EuclideanSpace ℝ (Fin n) → X`, a closed subset `A` of a normal test
space `Z`, and `f : C(A,X)` with every value in `range φ`. It constructs

```
∃ G : C(Z,X), range G ⊆ range φ ∧ ∀ a : A, G a.val = f a
```

The chart's actual embedding supplies a homeomorphism to its image. The
proof continuously codomain-restricts `f` to that image and uses the inverse
to obtain its actual Euclidean coordinate map. `TietzeExtension.of_homeo`
and `PiLp.homeomorph` transport Mathlib's real-coordinate product extension
to the Euclidean model. `ContinuousMap.exists_restrict_eq` extends those
coordinates from the closed set, and composition with the original `φ`
gives `G`. The exact equality is checked using the two actual homeomorphism
inverse equations. No Euclidean coordinate lift or extension is a premise.
`exists_restrict_eq_in_full_chart` gives the bundled equality `G.restrict A=f`.

The single-chart theorem does not need Hausdorffness of `X`, nor T1 for `Z`;
it uses only the stated actual chart and `NormalSpace Z`.

## Local extensions from an arbitrary closed-domain map

`exists_local_extension_in_target_neighborhood` takes a Hausdorff target
with its actual `ChartedSpace (EuclideanSpace ℝ (Fin n)) X`, a normal T1
test ambient `Z`, a closed `A⊆Z`, a continuous `f:A→X`, a point `a:A`, and
any target open `U` containing `f(a)`. It constructs an actual ambient open
`V∋a.val`, an actual full chart `φ` centered at `f(a)` with `range φ⊆U`, and
an actual `G:C(Z,X)` with

```
range G ⊆ range φ
∀ b : A, b.val ∈ closure V → G b.val = f b
```

The full chart is obtained from the already proved canonical
`PunctureCWBridge.exists_precompact_contractible_chart_neighborhood`.
Its inverse image under `f` is open in the **actual subspace topology** on
`A`. `isOpen_induced_iff` gives an ambient open `O` representing this set.
`normal_exists_closure_subset` shrinks the closed singleton `{a.val}` inside
`O` to `V`, so `K=A∩closure V` is closed in `Z` and its whole image lies in
the selected chart. The single-chart theorem is applied to the actual
restriction of `f` to this `K`. This proves the displayed equations, rather
than postulating a local extension field. T1 is used only for the singleton
of the extension-test ambient.

`exists_local_extension` gives the requested simpler agreement on `A∩V`.
Its hypotheses are automatically available for a metrizable test ambient,
but the statement keeps the weaker normal/T1 hypotheses.

## Exact benchmark puncture application

`exists_local_extension_to_puncture p hA f a` takes the original manifold
assumptions `T2Space M` and `ChartedSpace Euclidean4 M`, and uses the actual
open-subset atlas `PunctureCWBridge.punctureChartedSpace p` on `{p}ᶜ`.
The normal/T1 conditions belong only to the arbitrary test ambient `Z`;
they add no hypothesis to the original manifold. No homotopy-sphere input
is needed for this local result.

These are actual local extension constructions. They do **not** prove
extension of an arbitrary whole map over one common neighborhood of its
entire closed domain, do not define or assert ANE/ANR, and do not establish
CW domination, CW type, or contractibility of a puncture. A genuine
local-to-global construction is still required for that route.

## Official checks

The missing pinned `Mathlib.Topology.TietzeExtension` object was built
successfully with official Lean 4.35.0, **1,952 jobs**, with no source change.
Then this complete 116-line source was checked with empty diagnostics.

Run `python3 research/topological_chart_extension/verify.py` from the project
root. The saved gate freshly checks the full source and its entire body plus
all **5 public axiom queries** with official Lean **4.35.0**. Both exit zero,
with zero warnings; only `propext`, `Classical.choice`, and `Quot.sound`
occur. All **3,663 recursively resolved actual source files** plus the
toolchain/dependency manifest retain identical **3,665 before/after hashes**.
`evidence/verification.json` records the actual commands, compiler version,
results, and scope; the neighboring files contain the raw logs and hashes.
