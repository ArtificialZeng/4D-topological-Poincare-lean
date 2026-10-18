# Next core entry after the verified puncture inputs

This pass inspected actual source interfaces in `Handle/`, `Morse/Handle/`,
`Cellular/`, `Engulfing/`, `Schoenflies/`, and the PL triangulation entry point.
No existing theorem in these inspected interfaces constructs cofinal embedded
four-cells from the verified simply-connected, acyclic, simply-connected-at-
infinity puncture. This is an interface finding for this repository, not a
claim that the mathematical identification theorem is open.

## Exact missing geometric obligation

The least additional geometric conclusion needed by the existing cell-union
endpoint is compact engulfing: every compact subset of the puncture lies in
the interior of a genuinely embedded closed 4-cell. A reusable theorem would
have the following type (shown as a *missing theorem*, not added as an axiom,
opaque declaration, or `sorry` to a Lean source):

```lean
{X : Type u} [TopologicalSpace X] [T2Space X]
[ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
[SecondCountableTopology X] [SimplyConnectedSpace X]
(hacyclic : SingularPair.acyclic SingularPair.integerCoefficients.{u}
  (TopCat.of X))
(hend : Poincare4D.SimplyConnectedAtInfinity X)
(K : Set X) (hK : IsCompact K) :
∃ c : EmbeddedClosedCell 4 X, K ⊆ c.interiorSet
```

All the global topological inputs above are now obtained from the exact
benchmark hypotheses for `X = M \ {p}`. The conclusion is **not** contained in
simple connectivity at infinity: the existing proof yields compact `L` with
simply-connected complement, without identifying `L` itself as a cell.
Second countability is retained to support the later countable cell-union
identification and is already proved for the compact original manifold.
Its puncture inherits it as a subspace.

This interface identifies the actual missing geometry; it is not a new proof
of it or a smaller substitute for the requested theorem. Freedman's proper-
homotopy recognition and Casson-handle/shrinking machinery are routes to this
conclusion. Merely packaging this type as a class or an argument would leave
the original proof unfinished.

## Specific tempting interfaces that do not discharge it

1. **Cellularity from a collapsed fiber.**
   `Cellular/CellularFiber.lean:84–116` fixes a map with domain `Disk n` and
   target the *standard sphere*. Its proof uses a cell neighborhood in that
   already standard source. For the obvious map collapsing a chart-disk
   exterior in `M`, the domain is `M`, not `Disk 4`. Converting that exterior
   into the required cell source is precisely the missing recognition step.
   The transported version at lines 123–127 explicitly requires an existing
   `EmbeddedClosedCell n X`; it does not produce one from acyclicity.

2. **Two-fiber sphere recognition.**
   `Schoenflies/BrownTwoFiber.lean:8–19,125–130` has source and target both
   standard spheres. Its first geometric action is to enclose the two fibers
   in an embedded cell of the source sphere. It cannot be applied to a map
   `M → S⁴` by replacing a homeomorphism with the given homotopy equivalence.
   The verified finite shrinking results inherit this standard-source
   condition.

3. **Retaining a compact set during engulfing.**
   `Engulfing/CellEngulfing.lean:94–103` takes an old open embedding `u` and
   explicitly assumes `B ⊆ range u`. The newly engulfed set is a finite
   polyhedron inside another specified chart. Thus its retained compact set
   is already inside a cell; it is not an arbitrary compact core. The
   finite-step composition in `EngulfingSequence.lean` assumes every
   enlargement step. None of these interfaces turns a compact set with
   simply-connected complement into an initial containing cell.

4. **PL triangulation.**
   `PiecewiseLinear/TriangulationExistence.lean:57–60` assumes
   `[HasGroupoid X (plGroupoid n)]`. Ordinary topological chart compatibility
   does not supply that instance. The exact benchmark gives no PL or smooth
   structure. No such structure was inferred or installed in this pass.

5. **Ordinary handles versus Casson handles.**
   `Handle/Defs.lean:7–13` defines the ordinary product handle
   `ClosedCell k × ClosedCell l` and its attaching/belt regions.
   Source searches in the listed topology directories found no Casson
   handle, kinky handle, capped-grope, or four-dimensional disk-embedding
   definition/theorem. Existing middle-Whitney interfaces operate with
   smooth gradient strips and prescribed Whitney collars. They do not
   create the infinite topological replacement required for the four-
   dimensional compact core from the verified puncture invariants.

No new formal module was added in this pass: there was no substantive bridge
proof to certify. The previously verified modules were left unchanged.
