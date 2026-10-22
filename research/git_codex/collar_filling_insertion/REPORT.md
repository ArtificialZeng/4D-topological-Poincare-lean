# Actual collar insertion into the original filling

Task: `CX-CODEX4-COLLAR-FILLING-INSERTION`, reported root contract
`e3a4db83ff5a6d4523c0f5ff1a474e1799c259fe`. New exclusive scope only:
`research/git_codex/collar_filling_insertion/`. No Git, model dispatch, push,
foreign write, or dependency rebuild was used. The preceding ALL63 packet
(human-reported host commit `7020004acaf6b26a85876f408ea8d0c7ac7d393f`) is
preserved and verified against its manifest.

## CP1: actual generic insertion

`genericDiskInsertionTarget_holds` proves insertion for an arbitrary
topological `Type u`, with no separation or linear structure on the target.
Its raw data are an original continuous closed-disk map `D`, an open subset
`U` containing the complete unit circle, and a map `K` continuous on `U` and
agreeing with `D` at every unit-circle point. The output is an actual
continuous disk map equal to `K` on an entire closed outer annulus and equal
to `D` on the original boundary. No extension or nullity certificate is an
extra hypothesis.

The construction is proved in `DiskRadialMaps.lean` and
`GenericDiskInsertion.lean`. Compactness of the complement of `U` gives
`0<a<1` such that every disk point of norm at least `a` lies in `U`. Set
`b=(1+a)/2`. For a source point `z` of norm `r`, the actual source maps are

```
inner(z) = (max a r)⁻¹ • z
s(r)     = min 1 (max r (1+a-r))
outer(z) = s(r) • inner(z)
```

Both are globally continuous maps to the closed disk; the positive lower
bound `a` handles the origin. On `r≥a`, the outer map has norm at least `b`,
so its image is in `U`. At `r=a`, both maps agree and their common value has
norm one. At `r≥b`, the outer map is exactly the identity. The new map is
`D(inner(z))` for `r≤a` and `K(outer(z))` for `r>a`. Actual boundary agreement
supplies equality at the seam, and closed-piece pasting proves continuity.
All scalar operations occur in the source complex plane, never in the target.

CP1 includes the compiled expanded raw consumer and an ALL26 audit. The
source snapshots, failed attempts, successful objects and gate log are bound
by `CP1.json` and the build receipts.

## CP2: exact original whole-collar consumer

`wholeCollarInsertionTarget_holds` takes the actual original `TubeArcData`,
an **honest supplied `WholeCollar` for those arcs**, and the original
continuous round-disk filling agreeing with the same `circleMap` on every
circle point. It constructs the requested homeomorphism, new continuous lens
filling and actual ambient-plane open neighborhood. The collar itself is not
constructed or claimed supplied by this packet.

`LensBoundaryFacts.lean` reuses C3's actual `exists_lens_disk_comparison`;
it does not construct another homeomorphism or claim smoothness of the
comparison. It retains the original square quotient equation and derives
the same `BoundaryComparison`, with unchanged `circleTime`, semicircle
branches and both corners. It proves the complete lens-frontier
characterization and both directions needed between that frontier and the
unit circle. Thus the collar agrees with the old disk on the **whole** round
boundary, not just at individually named endpoints.

In disk coordinates use `K z = C.map (E.symm z).val` and the preimage of the
given collar neighborhood as `U`. The original exact left/right edge
equations, `BoundaryComparison`, and original full-circle boundary equation
prove the generic insertion's boundary agreement. Smoothness of the supplied
collar gives the needed continuity only on its given neighborhood. No
ambient `Boundaryless` assumption is added.

Pull the actual generic insertion back to the lens. Its whole old left and
right edge values follow from preservation of the original boundary. The
relative lens set where `‖E z‖>b` is open and contains every frontier point.
`isOpen_induced_iff` supplies an actual open subset of `Plane` realizing that
relative set; intersecting it with `C.neighborhood` gives the required open
`N`, with `frontier lens⊆N⊆C.neighborhood`. On all lens points in `N`, the new
map equals the original `C.map` exactly. This is a genuine open complete
frontier germ, including both actual corner germs.

The output asserts continuity of the new filling. It asserts neither
smoothness of `E` nor smoothness or immersion of the new filling's interior.

## Evidence and upstream status

Both raw targets are in `CollarInsertionTarget.lean`; both expanded consumers
spell their raw quantified statements literally. The first target compile
rejected ambiguous `Plane`. The sole repair qualifies the same
`WholeWhitneyCollar.Plane`; the first freeze/failure is preserved, and
`target-freeze-002.json` pins the repaired target before implementation
compilation. The mathematical target was not weakened.

`CollarFillingInsertionConsumers.lean` exports
`Poincare4D.CollarFillingInsertion.collarFillingInsertionFinal`, combining the
generic result and exact original consumer. `CP2.json` and `verification.json`
record ALL36 (eight generated declarations, zero private declarations) and
the actual receipts. All ten final module builds succeed; seven failed
attempts are preserved, and no watchdog kill occurred. The audit includes all
owned modules, private/generated declarations and the zero-declaration audit
modules. It rejects owned axioms, unsafe/partial/implementedBy declarations
and transitive axioms beyond `propext`, `Classical.choice`, `Quot.sound`.

Official Lean 4.35.0 Release and its binary SHA are recorded. Every compile
attempt has a source snapshot, log, environment snapshot, watchdog result and
SHA-bound receipt. Failed attempts remain present. The verifier checks final
objects, source/environment hashes, dependency chronology, raw types, target
freeze, checkpoints and preservation of the previous sealed packet.

The only C3 mathematical source reads were the three named APIs:
`WholeCollarTarget`, `LensSourceComparison`, and `LensFillingTransfer`.
Their actually compiled source/object/receipt hashes and byte snapshots are
recorded under `environment/`. They are a pinned **live author candidate**;
this report does not call them merged or host committed. They were neither
altered nor rebuilt. This packet is author compiled and verified; independent
semantic review is not claimed.

## Honest remaining DAG

1. C3's actual whole immersed two-corner collar producer remains upstream;
   `WholeCollar` is the explicit input here.
2. C2's relative interior immersion smoothing and gluing remain separate.
   This insertion supplies the required exact open collar germ only.
3. Actual global orientation/intersection and whiskered group-ring comparison
   and vanishing remain substantive original-geometry inputs.
4. Relative framing, smooth immersed/framed/embedded/disjoint Whitney disks,
   DET and Whitney-move geometry remain unproved here.
5. Actual geometric handle cancellation, same-W product and the original
   Freedman/Poincare theorem remain open.
