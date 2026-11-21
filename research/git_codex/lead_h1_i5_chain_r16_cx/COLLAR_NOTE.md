# I5 generator collar

## Frozen scope and verdict

The I3 progress log distinguishes its earlier I3 marked-annulus collar obstruction from the I5 collar. Its current DGPI5 build is the consumer. The I3 plan names the I5 producer as open.

The frozen `DGP.I5GeneratorCollarLeaf U` is geometrically consistent with neatness and relative general position. The boundary and small-band cases below give compiled evidence. This verdict uses the ordinary smooth-manifold argument for the global embedding step. The universal Lean proof remains open at this checkpoint.

- For `k = 0`, `i5CollaredGenerators_zero` retains the stated normal-generation assumption and constructs the empty packet. The compiled one-generator round collar independently gives a positive-count result.
- `collar_physical_faces_disjoint` rules out a bottom/top corner. The native model is a product of the boundaryless four-dimensional model and the interval model. The open cap imposes no extra physical face. The two face regularity fields in `NeatFrontier` also rule out a frontier component trapped in a face by a tangency.
- `witness_refl_loop_in_thin_band` supplies a one-generator input in every positive-radius ball around either face basepoint of the standard neat cylinder. This is a literal instance of the frozen input. The projection to the convex hyperplane and interval verifies the normal-generation hypothesis.
- `witness_nullhomotopy_two_sided` gives a based contraction with points on both strict sides of the frontier. The constant contraction in the thin-band theorem stays in the frontier. The input imposes only the open-band condition on the contraction, and the output imposes regularity only on its shell.
- `frontier_push_compact_in_band` gives a free homotopy off the physical faces inside the same open band of the level. The compact set is the range of the marked data. No global compactness of `frontier X` is required. The new basepoint travels along the homotopy.

Classically, approximate the compact family of pushed circles in the open four-dimensional level by embeddings and make their images pairwise disjoint. The perturbations can be chosen through homotopies in that open level. The path of each basepoint gives conjugation of its original group element, which preserves the normal closure. Take compact regular level collars of the new circles, using neighborhoods within the original open band. The free homotopies concatenate with the original contractions, and pushing the filling into the ambient interior relative to its already interior boundary gives the seed. The side of the radial collar may be chosen independently of where the input contraction visits. Compactness and the finite family allow one shrink to make the shells disjoint. A smooth extension of the boundary trace over the plane follows from relative smoothing of its continuous filling.

The source statement in `DGPStatements.lean:99` remains frozen. The consumer at `DGPI5.lean:23–27` obtains the collar package, and lines 33 and 55–67 consume the exterior smooth germ and radial derivative. There is no repair forced by the tested cases.

### Compiled evidence

- `i5CollaredGenerators_round_witness` supplies an actual positive-count output in the standard neat cylinder. Its boundary is an embedded circle, and its defining scalar is exactly `‖z‖² − 1`. The shell rank, radial derivative, and exterior smoothness are all checked. [I5XCollarRoundWitness-001](build/I5XCollarRoundWitness-001.json)
- The side inputs, compact push, and zero-generator result are independently checked. [I5XCollarSideInputs-001](build/I5XCollarSideInputs-001.json) [I5XCollarInteriorPush-001](build/I5XCollarInteriorPush-001.json) [I5XCollarDegenerate-001](build/I5XCollarDegenerate-001.json)


## Compiled reduction and the actual producer

`I5InteriorMarkedCircleApproximationLeaf U` is the single open I5 premise in the
verified reduction. The inputs are the moved finite families of continuous
maps from the circle. They still give normal generators, lie in the original
band and physical interior, and have based ambient null-homotopies there.
The conclusion asks for simultaneous regular smooth embedded circle reads and
free homotopies in the original frontier and band. Pairwise disjointness is a
condition on the circle images. The conclusion can change all marked points.

`anchored_i5_collar_actual_input R` produces closedness, neatness, the open band
`band (H1F.anchoredOriginalRealization R) 0 b`, the finite normal generators,
and ambient contractions on the actual frontier
`frontier (originalTail (H1F.anchoredOriginalRealization R) 4)`. Nonemptiness
of that frontier is proved independently of the collar. Adding a constant at
one actual point gives a count of at least one and preserves the generators.
`anchored_i5_interiorCircle_actual_input R` moves the full finite input to
the physical interior and verifies every antecedent of the residual.
[Actual producer](source/I5XCollarActual.lean) [Interior input](source/I5XCollarExports.lean)

The path of each moving basepoint gives a concrete conjugation formula.
The original fillings are concatenated with the free tracks, with an
interior push fixing the relocated boundary. The cone description fills
the new round boundary continuously. From the defining scalar, the smooth
radial map has `N.ρ = N.c + collarClock`, so its scalar radial derivative is
strictly positive. The tangential derivative plus this scalar calculation
gives full rank. Compactness upgrades these checks to a shell of positive
width. Disjoint open neighborhoods of the finitely many trace images control
the shell images. These are unconditional constructions for the stated
geometric inputs. [Geometry](source/I5XCollarSeedFinish.lean)
[Assembly](source/I5XCollarAssembly.lean)

`i5CollaredGenerators_round_by_assembly` applies the general shell and
assembly proofs to an explicit regular marked trace and explicit interior
contraction with one generator. This checks the actual geometric output
fields in a standard neat cylinder. The actual anchored test supplies the
entire positive-count input, and the universal output on that family still
depends on the approximation premise. [Round assembly receipt](build/I5XCollarRoundWitness-002.json)

The available `ReferenceSmoothLoopApproximation.exists_smooth_loop_approx`
and `FourDimensionalEmbeddedLoopSupplier.exists_relative_embedded_periodic_loop`
produce a nearby loop, one at a time, in a suitable smooth manifold. The latter
starts from a smooth periodic loop. The independent regular-level theorem
`DifferentialGeometry.Topology.IndexOnePartner.exists_levelChart` in
`ReferenceEmbeddedSlices.lean` supplies the actual local slice after native
interior model transport in `i5CollarInterior_level_chart`. The statement
needed at the remaining step tracks the homotopy class inside the prescribed
band and excludes intersections between distinct loop images. Neither
single-loop provider states those simultaneous conclusions.
[Native level chart](source/I5XCollarInteriorAtlas.lean)


## Germ form of the remaining approximation

`I5InteriorCircleGermApproximationLeaf U` asks only for punctured-plane smooth
reads of the replacement circles. Each read has injective tangential
differential on the unit circle. The circle images are pairwise disjoint,
and the input loops have free homotopies to the replacement circles in the
original frontier band. A normalized radial read gives this punctured form
from a globally smooth marked read. Conversely, the original null-homotopy
follows the replacement and fills the circle. Finite-chart smoothing of
that filling gives a global smooth read, fixing the exterior germ. Lean
verifies both implications.
[Germ reduction](source/I5XCollarGermApproximation.lean)
[Equivalence](source/I5XCollarGermEquivalent.lean)

`anchored_i5_radial_disk_witness` uses the actual interior level chart and
the general collar theorem to build one full-rank radial disk on the first
positive anchored frontier. Its boundary is a regular marked circle and
its collar lies in the actual band. This exercises the geometry on that
frontier. The exact normal-generating family still requires simultaneous
approximation of its specified free homotopy classes.
[Actual disk](source/I5XCollarAnchoredDisk.lean)

`embedded_periodic_slice_in_band` gives a direct adapter from the accepted
`exists_embedded_slices` engine to the original neat scalar and original
open band. For a smooth periodic input it returns one embedded periodic
slice in that band. The literal constant input at an actual anchored
interior level point exercises this theorem. This locates the formal gap
in bootstrapping from the arbitrary continuous input loops to a common
disjoint family and carrying the specified free homotopies.
[Periodic slice](source/I5XCollarPeriodicSlice.lean)
