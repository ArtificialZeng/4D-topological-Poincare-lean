# LEAD-R16-CX-H1-I4 verdict

**UNDECIDED.** The paired obstruction excludes every frozen index-two program on
a tail carrying the stated class. A compiled admissible witness on the literal
capped cylinder, or an exclusion under the frozen hypotheses, remains open.

- [I4XAdjudicate](continuation2/source/I4XAdjudicate.lean) binds the obstruction
  to the exact positive stage, neatness, closedness, Inv1–3, frontier, lower band
  and upper-depth inputs. `not_i4GeometryAtDepth_of_admissible_obstruction`
  rules out one proposed depth. `not_i4GeometryWR21_of_obstructed_at_all_depths`
  requires a witness at each proposed depth for one fixed realization.
- `not_connectingDiskImageLeaf_of_admissible_obstruction` singles out
  `ConnectingDiskImageLeaf` among the first-run seven. Each disk boundary is
  connected, and the projected class of any disk is zero in the tail. One
  admissible witness at any depth falsifies this leaf.
- [I4XDetectedCavity](continuation2/source/I4XDetectedCavity.lean) derives the
  relative class from a detected cavity class in degree one. Inv3 supplies a
  matching class from the actual minus side. [I4XCavityCut](continuation2/source/I4XCavityCut.lean)
  gives the witness from an admissible seed and a detected compact regular cut.
  [I4XRadialTube](continuation2/source/I4XRadialTube.lean) constructs the retreat
  and supplies path reflection by van Kampen from normal tube coordinates.
  The paired sketch still needs a seed with a detected regular tube at each depth.
- [I4XNonmixed](continuation2/source/I4XNonmixed.lean) proves the frozen program
  uses only interior or half sites. `i4GeometryWR21_of_interior_leaves` restates
  the first-run reduction with interior sites alone.

**Recommended repair.** Permit a finite prelude of interior index-one
subtractions before the original index-two phase. F:3510–3529 prescribes the
index-two generator-killing phase. An interior index-one subtraction can join
frontier components, which is the intended preparation.
[I4XRepair](continuation2/source/I4XRepair.lean) proves
`improveTargets_of_geometry_prepared` with the same I2, I3, I5 and
`stagesMeetFrontier R` inputs. Producing the prelude and proving its geometric
postconditions remain open. Adding the converse frontier condition would add a
stage obligation. The existing condition supplies incidence from side components.
