# Actual retraction to a chart-disk exterior

The formal consumer consists of two frozen sources in namespace
`Poincare4D.PunctureCoreRetraction`:

- `DiskEmbeddingRetraction.lean`: five public declarations, generic actual
  closed-disk filling and closed-cover pasting.
- `PunctureCoreRetraction.lean`: three public declarations, deriving the
  filling and whole-manifold retraction under the existing exact benchmark
  assumptions.

It imports the independently authored sibling `ChartDiskCore.lean` from
`research/puncture_radial_core`, which wraps the reference library's actual
radial annulus deformation. The two new sources do not modify any canonical,
reference, or earlier research proof.

The literal exterior is

```lean
diskOutside d := (d '' diskInterior 4)ᶜ
```

The main result has precisely this contract:

```lean
exists_chartDisk_core_retraction
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (d : Disk 4 → M) (hd : isChartDisk d) :
    ∃ r : C(M, PunctureRadialCore.Core d),
      ∀ x : PunctureRadialCore.Core d, r x = x
```

`Core d` and `diskOutside d` are definitionally the same actual subset.
No disk filling, retraction, CW type, domination, or contractibility is an
extra premise. The actual chart disk is already available centered at any
point by `Poincare4D.exists_chartDisk_centered`.

## Construction

1. `diskSphereInOutside` is the actual sphere restriction of `d`, valued
   in its exterior. Disk injectivity and norm one prove the target condition.
2. The reference's genuine chart-disk/puncture homotopy equivalence and the
   already proved puncture homotopy vanishing imply that this three-sphere
   map is nullhomotopic. This transport is supplied by `ChartDiskCore`.
3. `Poincare.Topology.exists_disk_extension_of_nullhomotopic` constructs an
   actual continuous map `F : C(Disk 4, Core d)` with the exact prescribed
   boundary. It works directly for the Euclidean norm, without replacing the
   chart model by a sup-norm model.
4. `range d` is closed by the actual closed embedding; the exterior is
   closed because the chart-disk interior image is open. These two closed
   sets cover all of `M`.
5. The inverse of the disk embedding parametrizes `range d`. At an overlap
   point, this inverse has norm exactly one, so the exact sphere equation
   proves agreement between `F` and the exterior identity. No approximate
   agreement or representative selection is used at the overlap.
6. `ContinuousMap.liftClosedCover` gives the actual continuous whole-space
   map; its restriction theorem proves strict identity on the entire exterior.

The generic intermediate `exists_retraction_of_disk_filling` legitimately
accepts a filling as construction data. The terminal benchmark theorem derives
that filling internally and has no such premise.

This module alone gives the actual whole-space retraction. Turning this
retraction plus the given sphere homotopy model and four-sphere nullity into
contractibility is a separate proved consumer. This module does not assert
an Euclidean puncture or the topological Poincaré homeomorphism.

## Verification and freeze

Run `python3 research/puncture_core_retraction/verify.py` from the workspace
root. It fresh-compiles both complete sources with official Lean 4.35.0
(commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), with empty diagnostics.
All **8** explicit public declarations were queried and depend only on the
standard axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.
All **9,116** recursively resolved source hashes are unchanged before/after.
The author gate is PASS; raw logs, queries, exact commands and hashes are
in `evidence/verification.json` and its neighboring files.

Frozen SHA256:

- `DiskEmbeddingRetraction.lean`:
  `d02ea047758c9a268cf4d338ddc1924c020c93f7930b5f1a224f2e2033a319e7`
- `PunctureCoreRetraction.lean`:
  `fc10894f41a0a9c03ba988497bffd23dbd56878e3c6873abbfac639267252de0`

An earlier unused generic whole-chart variant is retained as
`ChartBallRetraction.lean` (checked with five standard-axiom queries), with
its separate record in `evidence/unused-whole-chart-record.json`. It is not
imported by the two-source terminal chain and is not proposed for canonical
integration.
