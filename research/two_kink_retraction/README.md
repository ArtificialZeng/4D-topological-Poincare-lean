# Actual whole two-kink plumbing strongly retracts onto its disk image

The two new frozen sources use the canonical actual two-kink disk and the
existing proved local signed axes deformation. All earlier source files are
unchanged. Namespace: `Poincare4D.TwoKinkRetraction`.

There are no new geometric hypotheses or desired-conclusion fields. The
only parameter is the actual pair of local kink signs `sign : Bool → Bool`.

## Exact core image

`TwoKinkCoreRange.lean` defines the literal union

```lean
outsideZero = {p : TwoKinkPorts.Outside | (p.2 : Plane) = 0}
localAxes sign = {p : TwoKinkPlumbing.LocalPatches sign |
  p.2 ∈ GlobalPlumbingCore.localAxes (sign p.1)}
coreSet sign = outsideInclusion sign '' outsideZero ∪
  localsInclusion sign '' localAxes sign
```

It proves

```lean
range_coreDisk (sign : Bool → Bool) :
  range (TwoKinkCore.coreDisk sign) = coreSet sign
```

The forward inclusion uses the proved five-piece source cover and actual
core formulas. The reverse inclusion constructs a source point for every
outside zero-section point and every local-axis point. Each local-axis disk
is realized by the explicit source translation `center label + z`, which is
proved to lie in the source disk and the correct hole; the coordinate inverse
is exact. No image equality is an input.

## Actual quotient homotopy

`TwoKinkRetraction.lean` uses the original
`GlobalPlumbingRetraction.localHomotopy (sign k)` on each of the two actual
local patches. The outside homotopy fixes its base and multiplies its normal
coordinate by `1-t`. In particular the complete original signed left/right
port formula is reused for both patches. The actual four-hole outside port
formula gives precisely the same contraction of the entire trace, keeping
the pair-of-hole label fixed. Thus the actual relation representatives agree
at every time on all four attaching solid tori.

`Quot.lift` defines the actual whole-space homotopy. **Joint continuity** in
time and space follows from the actual quotient product-lifting theorem:
first the sum of the two local homotopies is jointly continuous (using the
proved sigma/product homeomorphism), then sum/product distribution joins it
to the outside contraction, and the actual quotient projection descends it.
Pointwise continuity alone is not substituted for this argument.

The proofs establish identity at time zero, time-one image in the actual
zero/axes union, and fixing of that entire union for every time. The exact
range theorem then identifies this union with the actual constructed disk
image. The final contracts are:

```lean
strongDeformationRetractActualCore (sign : Bool → Bool) :
  DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
    (range (TwoKinkCore.coreDisk sign))

homotopyFun_actualCore (sign : Bool → Bool) (t : I)
    (x : TwoKinkCore.SourceDisk) :
  homotopyFun sign (t, TwoKinkCore.coreDisk sign x) =
    TwoKinkCore.coreDisk sign x

homotopyEquivActualCore (sign : Bool → Bool) :
  TwoKinkPlumbing.Space sign ≃ₕ range (TwoKinkCore.coreDisk sign)
```

The complete retained outer marking also has an exact formula throughout:
its base is unchanged and its normal undergoes exactly `1-t` contraction.
This is derived from the actual outside branch, not assumed as a collar or
framing property.

This is a genuine strong deformation retract of the existing actual compact
Hausdorff quotient. It does not add a four-manifold atlas, smooth structure,
free-rank-two fundamental group calculation, independent generator tubes,
required zero-framing comparison, finite/infinite Casson-handle standardness,
or the Poincaré homeomorphism. Those remain separate proof tasks.

## Verification and freeze

`python3 research/two_kink_retraction/verify.py` fresh-compiles both entire
sources with official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with empty diagnostics. All **26**
explicit public declarations (7 exact image + 19 actual homotopy/retraction)
were queried and use only the standard axioms `propext`, `Classical.choice`,
`Quot.sound`; no `sorryAx`. All **8,645** recursively resolved source hashes
were unchanged before/after. Author gate PASS. Exact commands, queries, raw
logs, declaration lists and manifests are in `evidence/verification.json`
and neighboring files. The imports use the frozen canonical 209-module
chain, with no duplicate short-named research copy of the core.

Frozen SHA256:

- `TwoKinkCoreRange.lean`:
  `1b5addd7a24e102bfce11292336f8cce8a03824c9813b1aa59091fb6a2112111`
- `TwoKinkRetraction.lean`:
  `8301f63b867eb88e5667e0ead6387ed8aa270a361b1ecaf86ac9c1f1e3403120`

Independent peer review is separate from this author evidence.
