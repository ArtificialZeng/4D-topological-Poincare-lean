# Actual finite-kink core retracts to an exact n-pair interval quotient

These two research sources consume the frozen actual finite-kink core and
its exact fibers from `research/finite_kink_core/`. No canonical source,
previous study or core source was edited. Namespace:
`Poincare4D.FiniteKinkCoreGraph`.

For every `n : ℕ` and every `sign : Fin n → Bool`, the final constructions
are:

```lean
strongDeformationRetractGraph sign :
  DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
    (graphSet sign)

intervalQuotientHomeomorph sign : PinchedInterval n ≃ₜ graphSet sign

homotopyEquivPinchedInterval sign :
  range (FiniteKinkCore.coreDisk sign) ≃ₕ PinchedInterval n
```

The intermediate core type is the literal range of the actual constructed
disk map, so the independently constructed whole-space-to-actual-core
retraction can compose directly. No graph, retraction, core image equality
or intended homotopy equivalence is supplied as geometric data.

## Actual source homotopy and descent

Write `R_n = FiniteKinkPorts.outerRadius n = 4(n+1)`. This batch uses the
entire real diameter `AxisInterval n = [-R_n,R_n]`, preserving its two outer
tails. The actual map `axisInclusion n` sends a real parameter to the
corresponding complex disk point. `parameter n` takes the real part; its
range in the diameter is proved using `|Re z| ≤ norm z ≤ R_n`.

Thus `sourceProjection n` is simply the real projection of the entire
complex disk. The straight-line homotopy to that projection remains in the
closed disk by convexity. It fixes **every point of the real diameter**,
including all actual real hole centers. The exact proved finite-kink fiber
contract says the only nontrivial fibers are same-kink pairs with side
label flipped. Those fibers remain fibers at every time of this source
homotopy.

The actual core disk map, restricted to its literal range, is a continuous
surjection from a compact space to a Hausdorff space, hence an actual
quotient map. The constructed descended homotopy is jointly continuous
using quotient product lifting with the compact interval time factor.
Chosen representatives define its value only; their continuity is neither
asserted nor needed. The exact lifting equation follows from preservation
of all source fibers. Time zero is identity, time one is in the real
interval image, and every point of that complete image is fixed for all
times. These facts give the actual strong deformation retract.

## Exact quotient and the center-order convention

`FiniteKinkIntervalQuotient.lean` defines the relation explicitly:

```text
s = t, or s = centerParameter(k,b) and t = centerParameter(k,!b).
```

The parameter values are the actual centers
`4*k + (if b then -1 else +1)`. Thus `false` is the **right** point and
`true` the **left** point of each pair. This differs from the older special
two-kink model's side ordering. Nothing in the present unordered relation
assumes increasing order or chooses an oriented generator circle.

The relation is proved to be the entire fiber relation of the actual
interval-image map. Its equivalence laws are derived from this exact fiber
theorem for the fixed actual sign function `fun _ => false`, which exists
also for the empty index type. The quotient is not defined as an unspecified
target kernel. Its induced map to the actual interval image is proved
continuous and bijective, and compactness/Hausdorffness gives the claimed
homeomorphism. No additional identifications between different kinks are
inserted.

## Zero kinks

There is no `n>0` or inhabited-index hypothesis anywhere. In particular
`intervalRelation_zero` proves that the relation for zero kinks is just
equality: a hypothetical nontrivial pair would require a member of `Fin 0`.
`injective_graphMap_zero` then proves injectivity of the actual real-diameter
map, and `zeroIntervalHomeomorph` is a true homeomorphism from the whole
interval `[-4,4]` to the zero-kink graph image. The source and descended
homotopies are otherwise the same constructions as for arbitrary `n`.

The outer tails are retained deliberately. Removing them, selecting an
oriented family of generator loops, computing a free fundamental-group
basis, comparing preferred zero framing, relative boundary preservation,
standard handle structure and Casson-handle standardness are not concluded
in this batch. A core strong deformation retract is not asserted to fix the
entire original outer marking pointwise.

## Verification and freeze

The actual core dependencies are explicitly checked against their final
source hashes before the author gate:

- `FiniteKinkCore.lean`:
  `4cc119c749988464e1ae353764f107c95c1aab41313d77eb63215699cae354d5`
- `FiniteKinkCoreFibers.lean`:
  `fe295217dfc243ad184c84b7d87a8aa44173a2f8ebddb922dca08554a7c5d1e3`

Run from the workspace:

```text
python3 research/finite_kink_core_graph/verify.py
```

The gate compiles both entire sources to fresh author objects with official
Lean 4.35.0, then queries every public constant and compares the actual
recursively resolved import-header source hashes before and after.
`evidence/verification.json` records the commands, raw logs, counts,
standard-axiom output and manifests; `source-freeze.json` records the final
two source hashes. This is author verification; independent peer review is
separate.

Author gate final result: **PASS**. Both complete-source logs are empty;
all **48** public declarations (**29+19**) have only `propext`,
`Classical.choice`, `Quot.sound`. No forbidden proof token or unresolved
import occurs. All **4,075** actual import-header source hashes stayed
fixed, including the two exact frozen core dependencies above. The two
new proof sources have not changed since the recorded final freeze.
