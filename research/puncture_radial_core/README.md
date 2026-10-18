# Actual chart-disk core: reference reuse and nullity transport

The verified proof source is **`ChartDiskCore.lean`**, frozen at SHA256
`590cd91822d54b50bb59411f3638fa982e05f531dc558689b7c57e351761def2`.
It has 69 lines and seven named public declarations, in the namespace
`Poincare4D.PunctureRadialCore`.

## Existing genuine geometry reused

The source directly imports the unchanged qinz reference module
`DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract`.
Its actual theorem at reference source line 293,

```
isChartDisk.isHomotopyEquivInclusion_compl_diskInterior
```

already proves that the literal inclusion
`(d '' diskInterior 4)ᶜ → {d (diskCenter 4)}ᶜ` is a homotopy equivalence.
The imported proof constructs the annulus radial homotopy, verifies joint
continuity by a closed cover, checks the puncture is preserved, and fixes
the entire outside of the open chart disk throughout time. These geometric
claims are proved there, not supplied as fields of a new model here.

`Core d` abbreviates the literal subset `(d '' diskInterior 4)ᶜ`.
`chartDiskEquiv d hd` selects the **proved** actual inclusion equivalence;
`chartDiskEquiv_apply` preserves its exact underlying-point equation. It is
not an arbitrary unmarked equivalence between two spaces.

The original benchmark supplies such an actual centered disk through
`Poincare4D.exists_chartDisk_centered p` in canonical `BasicTopology`.
This module does not require replacing or enlarging the given atlas to make
an arbitrary extra full chart into one of its named original charts.

## Actual sphere nullity and directions

The general theorem `nullhomotopic_of_comp_homotopyEquiv e f` proves that
nullity of `e.toFun.comp f` implies nullity of `f`. It composes the actual
nullhomotopy with `e.invFun`, and then uses **`e.left_inv`** composed with
`f` to transport back to `f`. The latter is a homotopy, not silently used
as pointwise inverse equality.

`sphereMap_nullhomotopic_compl_chartDisk h d hd n f` applies this to the
actual chart-disk inclusion equivalence. The composite is a map into the
actual singleton puncture, to which the already verified all-degree
`GeneralPunctureHomotopy` theorem applies under the exact benchmark inputs:
`T2Space M`, `ChartedSpace Euclidean4 M`, and `h:M≃ₕSphere4`.

Its sphere model is `sphere (0:EuclideanSpace ℝ(Fin(n+2))) 1`, so **n=2**
is the boundary S3 needed to fill the chart D4, and **n=3** is the S4
needed for the later domination argument. It proves all these maps null
without assuming a CW structure on either core or puncture.

`contractible_compl_center_of_core` and
`contractible_compl_singleton_of_core p d hd hdp hcore` are pure actual
homotopy-equivalence transports of an **independently proved** core
contraction. They do not, on their own, prove such a contraction. The
separate disk-filling, whole-manifold retraction, and domination proofs
must still be composed before claiming puncture contractibility.

## Verification and archived exploration

Run `python3 research/puncture_radial_core/verify.py` from the workspace root.
Official Lean **4.35.0** checks the complete source with empty diagnostics,
then the complete body with all **7 public axiom queries**. Both checks exit
zero with zero warnings; only `propext`, `Classical.choice`, and `Quot.sound`
occur. All **3,654 actual source dependencies** plus configuration files
retain identical **3,656 before/after hashes**. Exact commands, environment,
logs, and hashes are saved in `evidence/verification.json` and neighboring
files. No frozen reference or canonical source is edited.

`abandoned-direct-radial.lean.txt` is an unverified early duplicate attempt,
retained only as an exploratory record. It had elaboration errors and was
superseded as soon as the existing complete reference theorem was located.
It is **not a Lean module**, is not imported, and is not part of any passed
gate. The verified module above avoids duplicating that existing geometry.
