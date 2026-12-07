STATUS: REDUCED (1 residual: P1CSelectedCrossingMeridianFills)

## Pause checkpoint (LEAD decisions 17–18, 14:42–14:44Z)

The lead gate PASSED `Accept/P1C.lean` on the selected statement
`Poincare4DModern.Accept.p1c_closed : P1CPreparedSecondLayerSeparated`
(closure 80,492 constants, three standard axioms); the lead
explicitly says this is a DOWNSTREAM CONSUMER and NOT closure of
pillar B item 4. No unresolved question for lead; decision 18
is the user's project-pause instruction. This lane finished its
in-flight parallel-torus transport proof before stopping and has
not launched another residual or delegated new work.

### What remains open (decision 17)

* `P1CSelectedCrossingMeridianFills` —
  Core/OAI_P1C_SelectedCrossingFills4D.lean:44. As a literal Prop,
  this still quantifies over the old universal inputs; its
  conditional proof of the original CLAIM is compiled. Do not
  infer it from V3. Decision 17 uses this name for the missing
  selected producer: actual `P1CPreparedRootTorusGeometry G`
  (Core/OAI_P1C_PreparedRootTori4D.lean:23) for the ACTUAL
  three-level family `G,V` consumed by assembly, not merely
  an abstract witness of the structure. Thus even the gated
  consumer cannot discharge the actual V3 frontier yet.
* Upstream dependencies (not new P1C acceptance residuals):
  `P1BHeight2CoreCapSeparationV3` (Core/OAIV3BalancedCapSeparation4D.lean:134)
  and `P1BSeparatedGeometricTowerAssemblyV3`
  (Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20);
  A8's announced `A8ThreeLevelTowerFamilyProducer`, A9's
  active body-stage realization, and the chart extension to
  accommodate actual second-layer fills. At pause no such
  common-chart extension theorem is known. A8 records the
  odd relative normal Euler / nonspin obstruction to assuming
  a chart for arbitrary ambient fills (14:27Z note).

Decision 17 approves ADDITIVE retention of the pre-contraction
root torus from P1A's `Q.transverseSurface k` and
`Q.torusPuncture k` (with actual new upper-stage/cap clearance).
Do not edit the frozen V3 handoff or adopt a stronger handoff
until the lead's stated composition/non-vacuity/gate tests pass.
The root-torus geometry from P1B's existing transverse-copy
factory is for opposite upper branches, NOT the root; V3's
`Q.dual k` is an immersed contracted sphere, not a proven
embedded transverse torus or pairwise-disjoint meridian factory.

## Exact originally announced statement and accepted output

At 14:03Z (correction of shell-rendered formulas immediately after)
the CLAIM was `P1CSecondLayerSeparated` in
Core/OAI_P1C_SecondLayer4D.lean:
```lean
def P1CSecondLayerSeparated : Prop :=
  ∀ {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V),
    IsOpen V →
    G.PairwiseDisjoint →
    (∀ i, (G i).tower.HasLevels
      [.uncapped, .uncapped, .partiallyCapped]) →
    (∀ j, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d) →
    (∀ i, ∃ x ∈ (G i).collar.interiorSupport,
      HasTrivialMeridian V G.support x) →
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped])
```
P1B SIGN at 14:07Z; lead at 14:09Z assigned the selected G/V
producer to A8. Output is the allowed **same-level resolved**
alternative. CompatibleExtensions gives exact SameBoundaryGerm,
old-support avoidance (all prior levels INCLUDING thimble caps)
and pairwise-disjoint entire interior supports including the
new thimble caps. No assertion of an underlying pre-resolution
mutually disjoint immersed family was made.

## Machine-checked geometric progress

1. Core/OAI_P1C_SecondLayerProof4D.lean:
   `exists_terminalDisks_from_retainedMeridians_P1C` uses
   CapCondition.pulls on the actual three-level family, from one
   trivial root meridian per component. This gives transport lift
   from V to V minus *all* G.support. With the given spanning
   disks, FramedCircle.close_fill preserves the literal boundary
   framing germ, and PairwiseDisjoint.complete gives actual smooth
   generic disks with interiors outside that entire support.
   This is not a smoothness assumption on the continuous fills.
   Mutual and self intersections remain.
   `meridianSupport_of_transverseSquare_fill_P1C`: actual
   transverse square, perimeter filling in a compact K minus W,
   contact only at center and actual inessential neighborhood
   yield MeridianSupport.
   `hasFiniteDisjointSupports_of_rootTori_P1C`: genuine disjoint
   transverse tori through root collar points and relative
   generator nullhomotopies yield disjoint meridian supports at
   all regular points, by OAI relative generator-disk separation
   and finite propagation.
   `exists_separated_lastLevel_of_rootSupports_P1C`:
   actual disjoint meridian support factory on a CHOSEN generic
   family's root collars suffices; no old HasInessentialNeighborhoods
   or post-resolution exterior-lift hypothesis is needed.
   `exists_fourLevelTower_of_secondLayer_P1C`: from compatible
   extensions, actual full cappingPattern with same collars,
   pairwise-disjoint supports and exact union identity.

2. Core/OAI_P1C_DualSphereSupports4D.lean:
   `meridianSupport_of_dualSphere_P1C` proves that the actual
   image of a transverse sphere, with unique preimage meeting the
   entire support W at one point and a local transverse square
   patch, is a MeridianSupport when its image has an actual
   inessential neighborhood in V. Punctured sphere filling
   directly kills the meridian inside that image, rather than
   merely in the ambient exterior.
   `hasFiniteDisjointSupports_of_connectedSeeds_P1C`: seeds
   at a root patch in a connected regular region leading to
   the collar may be propagated to collar points in arbitrary
   finite multiplicities. This fixes the root-base versus
   literal collar-point interface mismatch.

3. Core/OAI_P1C_LastCrossingSupports4D.lean:
   `exists_separated_lastLevel_of_crossingSupports_P1C`:
   weaker than the vendored general tower induction. For each
   actual crossing of a chosen generic disk family it only
   needs a compact support locally killing the meridian at
   a shifted regular point, and pairwise-disjoint open
   regions containing the supports and short crossing segments.
   Re-proved common positive puncture radii, handle sites,
   embedded punctured disks (no remaining self or mutual
   crossings), local meridian-killing cut, framed attachments,
   and entire compatible-extension support disjointness.
   No inessentiality of the regions in V and no retained
   root collar supports are required for a **last** layer.
   `killsLocalMeridian_of_squareFill_P1C` removes the ambient
   inessential premise from the transverse-square argument.
   `exists_separated_lastLevel_of_compactCrossingFills_P1C`:
   the disjoint compact supports and disjoint short segments
   have disjoint open neighborhoods in V, since each support
   only meets old+capped support at its own shift point.

4. Core/OAI_P1C_TorusMeridianFills4D.lean:
   `exists_compactMeridianFills_of_tori_P1C` is a weakened
   TorusFillings mechanism for this last level: assumes actual
   transverse tori (PuncturedSquareData), disjoint torus images,
   and two generator nullhomotopies in the exterior of W AND
   every other torus; their disk fillings may mutually intersect.
   Using RelativeFillingData.realize_fillings (commutator relation)
   produces pairwise-disjoint compact K with actual meridian
   killing and contact at center. No InessentialIn V V assumed.

5. Core/OAI_P1C_SelectedCrossingFills4D.lean:
   `exists_crossingSegments_P1C` constructs actual finite
   crossing charts and separated short regular segments.
   `P1CSecondLayerSeparated_of_selectedCrossingMeridianFills`:
   smaller named residual is P1CSelectedCrossingMeridianFills,
   which asks only for compact meridian supports at the finite
   actual crossings of ONE selected generic disk family, not
   arbitrarily many at roots and not inessential neighborhoods.
   `exists_separated_lastLevel_of_crossingTori_P1C` gives the
   exact output from the more explicit separated transverse
   torus/generator-fill geometry at those shifts.

6. Core/OAI_P1C_PreparedRootTori4D.lean (decision 15):
```lean
structure P1CPreparedRootTorusGeometry
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V) where
  ambientOpen : IsOpen V
  threeLevels : ∀ i, (G i).tower.HasLevels
    [.uncapped, .uncapped, .partiallyCapped]
  d : G.Terminal → ambientSelfMap
  disks : G.TerminalDisks d
  rootTori : ∀ {J : Type} [Finite J], ∀ i : J → I,
    ∃ D : J → twoTorus → complexTwoSpace,
      TorusFillings V (G.cappedSupport d) D ∧
      ∀ j, torusCenter (D j) ∈ (G (i j)).collar.interiorSupport

def P1CPreparedSecondLayerSeparated : Prop :=
  ∀ {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} (P : P1CPreparedRootTorusGeometry G),
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped])
```
   `p1c_preparedSecondLayerSeparated : P1CPreparedSecondLayerSeparated`
   compiled unconditionally from actual torus geometry; its
   `exists_cappingPattern` consumer also compiles. This proves
   separation on the selected input, not production of that input.
   The TorusFillings structure includes InessentialIn V V;
   the weaker crossing-torus route in 4–5 avoids that condition
   if the chart region is not globally inessential.
   Decision 15 explicitly rejects the universal
   P1CSelectedDisjointRootMeridians hypothesis.

## Precise failure reasons

* BKKPR Prop.17.8 pp.244–248 ends with cap intersections allowed
  without restriction. Push-down from a cap transfers the
  intersection to its attaching body. P1B Q.exists_tube_rootCoreCrossing
  uses C_avoid=∅ and does not retain clearance from arbitrary
  new second caps. A root dual sphere is not itself a geometric
  dual of an arbitrary second disk. V3 parallel immersed sphere
  copies do not become disjoint merely by shrinking offsets:
  local transverse intersections persist (euc4_transverse_stability
  and exists_local_pushoff_transverse_persistence_4d are compiled
  existing theorems). Also V3 proper meridian fillings are
  continuous, not mutually disjoint, and clear only original
  bodies/caps, not new capped support.

* Separate ambient continuous fills do not imply separated
  proper immersed disks (Hopf link in S³, proper fillings in B⁴
  have intersection number ±1). This is not a counterexample
  to selected V3. Relative meridian support is additional
  geometry, not an immediate consequence of ambient nullity.

* The intermediate universal `P1CSelectedDisjointRootMeridians`
  is FALSE as typed. Consider the Whitney immersed sphere in R⁴
  given by (x,y,z)↦(x,y,xz,yz) on the unit S², with north/south
  identified and regular transverse crossing at their common image.
  Reflect ambient to choose sign +. A small regular neighborhood
  has interior V, retracting to S² with poles identified, hence
  π₁(V)=ℤ and H₂ of the universal cover = ℤ[t,t⁻¹]e. BKKPR §11.3
  Prop.11.8 p.165 gives the equivariant intersection pairing
  λ(e,e)=t+t⁻¹−2 (ordinary augmentation zero because R⁴,
  off-identity terms from the two orderings of the crossing).
  Take proper open normal fibre W of the regular neighborhood
  over a smooth non-crossing point; it meets the sphere once.
  W is closed relative V, with boundary on compact neighborhood
  boundary. Put a small affine framed concentric disk inside W,
  remaining annulus as its open-ended Collar V. Root is a genus-0
  uncapped stage; HasLevels tail is vacuous, I=Unit, and old
  terminal fills vacuous, with root meridian trivial by the
  original punctured Whitney sphere and transport along W.
  A MeridianSupport at any regular collar point would yield a
  small meridian filled in every neighborhood of its compact
  support, in particular a connected π₁-null neighborhood of
  that support supplied by inessentialNeighborhood. Glue small
  transverse disk to fill: obtain a sphere meeting W with
  intersection ±1 in compact regular neighborhood relative
  boundary pairing. Its lift class p(t)e has augmentation ±1.
  The class pairs with itself as p(t)p(t⁻¹)(t+t⁻¹−2)≠0 in the
  integral domain, with augmentation 0, so a nonidentity
  coefficient is nonzero. But the lifts of the whole π₁-null
  component are disjoint, forcing those coefficients zero.
  Contradiction. This refutes the stronger universal support
  producer; it does NOT refute the original separation
  target (which is true vacuously in this particular example).
  Even dropping inessentiality, two disjoint compact root
  meridian supports would provide sphere classes p,q with
  augmentation ±1 and λ(p e,q e)≠0, so that *root* factory is
  not universal. Lead accepts obstruction decision 15.

* RelativeFillingData requires generators bound in their actual
  deleted regions. Ordinary ambient nullity is insufficient even
  for a disjoint embedded torus and sphere in R⁴. For R₂=unit
  S²⊂R³×{0}, R₁={(δcos s,δsin s,1+εcos t,εsin t)} with
  0<δ≪ε<1/4 and δ²<2ε−ε², the t-generator at s=0 bounds the
  transverse normal disk, meeting R₂ exactly once; it has linking
  ±1 and cannot bound in R⁴\R₂ despite ordinary contractibility
  of R⁴. Resolving sphere self crossings to handles makes new
  accessory loops, not closed lifts to the original S². Thus
  ambient generator fills do not suffice to produce the disjoint
  torus support factory.

## Concrete non-vacuity (including a nonempty terminal family)

All of the following are compiled. These are actual geometric
witnesses, not instances on an empty family.

* Core/OAI_P1C_CornerModelDomain4D.lean:
  `p1cCornerRays_isClosed`, `p1cCornerRegion_isOpen`,
  `p1cCornerRays_countablyParametrized`, `p1cCornerRegion_inessential`.
  The ambient V is C² minus the two nonnegative real coordinate
  rays. Codimension-three avoidance supplies inessentiality.
  Log: corner-domain-build.log.
* Core/OAI_P1C_CornerModelCollar4D.lean:
  `p1cCornerCollar_condition`, `p1cCornerCollar_ambientTowerDomain`,
  `p1cCornerAffine_diskInterior`, `p1cCornerCollar_nonvacuous`.
  Genuine positive-quadrant open-ended collar around an affine
  disk, OAI CornerTorusCondition and AmbientTowerDomain.
  Log: corner-model-collar-build-3.log (earlier two logs failed).
* Core/OAI_P1C_PreparedDomainNonVacuity4D.lean:
  `exists_preparedRootTorusGeometry_of_exterior_P1C`,
  `exists_preparedRootTorusGeometry_of_ambientTowerDomain_P1C`,
  `p1c_preparedRootTorusGeometry_nonvacuous`. Actual I=Unit
  three-level tower family and Fin 2 disjoint transverse tori.
  The first witness does not assert a nonempty set of terminals.
  This is the witness behind the lead gate.
* Core/OAI_P1C_PositiveStageInsert4D.lean:
  `exists_positiveStage_model_P1C`,
  `exists_positiveStage_inserted_P1C`. If a stage is an embedded
  disk, insert a genuine positive-genus A8 model inside a local
  ball retaining all outer germ and support-control fields.
  Log: positive-stage-insert-build.log.
* Core/OAI_P1C_PositiveTowerWitness4D.lean:
  `exists_positive_nextTower_P1C`; using the insertion, preserve
  a nonempty terminal branch through each of the first three
  levels, retaining the exterior and root support data.
  **`p1c_preparedRootTorusGeometry_positiveBranch_nonvacuous`**
  (line 243) proves actual I=Unit, Nonempty G.Terminal, and
  Fin 2 disjoint tori with distinct centers. A stronger
  non-vacuity witness than the initial model, now imported
  by Accept/P1C.lean. Log: positive-tower-witness-build.log.

## Other compiled geometric progress after initial report

* Core/OAI_P1C_AmbientGenericCores4D.lean:25,
  `exists_ambientGenericCore_with_fixedCollar_P1C`.
  Paste a continuous fill of a smaller circle to its actual
  regular smooth outer core collar, then controlled relative
  approximation and generic perturbation yield an immersed
  smooth disc, literal prescribed outer core collar, finite
  self-transverse interior DP, obstacle clearance and control
  diameter. Works intrinsically in M without a common chart.
  Does NOT establish full prescribed normal framing, no triple
  points, or avoidance of first-layer caps / other second cores.
  Log: ambient-generic-core-build.log.
* Core/OAI_P1C_ParallelTorusGeneratorTransport4D.lean:27,
  `exists_parallelTori_with_relativeGenerators_P1C` (final
  in-flight theorem, compiled just before pause). Suppose an
  actual injective continuous product χ of a torus with a
  2-dimensional normal ball is given, with every slice carrying
  the required transverse-square data, both coordinate loops
  clear of W, and an infinite good set P of nonzero offsets.
  If the two mother generator fillings miss every slice in P,
  select any finite number of distinct offsets therein. Their
  tori are disjoint. Transport each mother generator to its
  slice along a normal-parameter path avoiding all the other
  selected offsets (ball minus finite points path connected).
  This gives both generator nullhomotopies in the precise
  relative complement needed by TorusFillings or the weaker
  compact-crossing-fills theorem. No mutual disjointness of
  the generator disks is assumed. This is a real relative
  transport construction, not a separation hypothesis in
  disguise. It does not produce χ or the good offsets P
  for the actual V3 geometry. Log: parallel-tori-build-2.log.

## Single next step at resume (not compiled)

Work with P1A's lead-approved additive pre-contraction torus
retention: extend the actual `Q.transverseSurface k` by its
`Q.torusPuncture k` to a closed transverse torus with a regular
normal product in the ACTUAL new body / cap complement.
Reserve clearance of this product during the stage-4 tubing,
upper-stage construction, and subsequent selection of the
second fillers. Prove that the retained two cap-generator
fills avoid infinitely many nonzero normal slices of that
product (and other root products), then apply the newly
compiled relative transport theorem. This is the key missing
geometric step: neither clearance nor a global chart follows
from V3's existing contracted immersed sphere. Use the
compiled connected-seed propagation when the root patch
is not literally in the collar. If A8's common-chart extension
cannot be constructed for the selected geometry, use the
ambient-core lemma and prove the intrinsic last-layer analogue;
normal framing/spin parity and higher-stage push-down remain
genuine tasks (P1B requested to supply an arbitrary-disc
push-down variant). Do not assert arbitrary control-small
ambient sets admit charts.

## Build and axiom audit

All 14 new Core/_P1C_ files and Accept/P1C.lean have fresh
.olean files under Poincare4DModern/Accept/.direct. Serial
builds used the required P1B build-direct.sh recipe with the
process-count guard. Successful logs for machine-checked
progress above: claim-build.log, steps-build.log,
dual-supports-build.log, last-crossing-build.log, torus-fill-build.log,
selected-crossing-build.log, prepared-root-tori-build.log,
corner-domain-build.log, corner-model-collar-build-3.log,
positive-stage-insert-build.log, positive-tower-witness-build.log,
ambient-generic-core-build.log, parallel-tori-build-2.log,
accept-build.log. Domain non-vacuity object is fresh and
also independently checked by the lead. Successful
#print axioms outputs contain only
[propext, Classical.choice, Quot.sound].
The strong witness is transitively imported by the current
acceptance; the final accept-build.log reports exactly those
three axioms. No source contains a sorry/admit, added axiom
or anonymous instance. The earlier failed build logs are
retained for provenance; their objects have been replaced.

### IN PROGRESS, NOT COMPILED

None. All lane Lean source files are compiled and fresh.
Only the actual selected V3 producer and its dependencies
remain mathematical work; no incomplete proof was left in a
file that anyone imports.
