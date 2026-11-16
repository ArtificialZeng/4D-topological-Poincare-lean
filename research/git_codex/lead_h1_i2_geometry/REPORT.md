# Continuation 3 — current report (2026-11-16)

**The requested single-hypothesis reduction is proved.** New work is a candidate
for Claude's review, not a new acceptance gate. Unconditional NetInjectiveRouting
and the original theorem remain open; the sole remaining OWN input is the frozen
`Poincare4D.H1.Handle.H1I2.DisjointPaths U`. ArcSiteLeaf remains with the other
worker and was not worked on.

The exact compiled consumers in **H1I2R3Routing** are:

```lean
netInjectiveRouting_of_disjointPaths (R : OriginalRealization U) :
  DisjointPaths U → NetInjectiveRouting R

networkLeaf_holds' (R : OriginalRealization U) :
  DisjointPaths U → NetworkLeaf R

i2GeometryW_of_arc_disjointPaths (R : OriginalRealization U) :
  ArcSiteLeaf U → DisjointPaths U → i2GeometryW R
```

All names have prefix Poincare4D.H1.Handle.H1I2. The prime on networkLeaf_holds'
does not conceal an unconditional claim: the displayed hypothesis is explicit.
Neither DisjointPaths nor ArcSiteLeaf is asserted to hold.

## Proved route, including the corrections needed by the suggested argument

1. **H1I2R3SidePaths** proves sideRetract_mem/fix/control and
   joined_side_above_level. A path witnessing Joined in X is wholly inside X,
   so it cannot first be cut into outside-X pieces. Apply the physical-side
   retraction first. Since X lies above level(m+1), R.control m puts this
   projected path above level m, with its endpoints fixed in the chosen side.
   This supplies uniform margin **d=1**, independent of m,n,X,h and complexity.
2. **H1I2R3Connected** proves neat_all_joined: every two points of an arbitrary
   neat Inv1 tail containing an upper tail are Joined IN THAT SAME X.
   Inv1 first supplies escape in the same old component from a compact set
   controlling both the top deformation and a large Euclidean top ball.
   The deformation stays inside X and ends in one common exterior kernel.
   Properness of top ensures the low Morse sublevel is contained in a finite
   Euclidean ball, so that the exterior lies in X. H1I2R3Exterior proves this
   positive-radius closed exterior path connected using a radial map of the
   punctured normed space. The actual cap_euclidean and proper retraction data
   are used; no I2, NetworkLeaf or new end assumption is used.
3. **H1I2R3LocalStrata/Pullback/SideLocal** refine the ACCEPTED clamp proof to
   preserve both physical strata, and pull it back through the actual split
   boundary embeddings. The literal bottom and top preimages of X are locally
   path connected. Ambient finite branches alone were not substituted for SIDE
   finite branches.
4. **H1I2R3FiniteFrontier/SideFinite/Representatives** prove finite representatives
   for every Joined class on each entire side tail. A generic theorem proves
   that a closed locally path-connected subset of a connected space has finite
   components when its frontier lies in a compact set. Every component missing
   that compact set is ambient clopen, hence the whole connected ambient space;
   one extra representative handles it. For each side, continuity puts its
   frontier in the proper preimage of compact Fr X. Both side ambient domains
   are connected images of the contractible W under the actual retractions.
5. Choose all pairs of the finite side representatives. Since old X is Joined,
   every pair admits the projected path of step 1. This finite complete-pair
   list is permitted by the frozen statement, which has no minimal-edge or
   acyclicity requirement. It avoids any unproved assertion about merging
   different ambient components: old X has been proved to have only one.
   H1I2R3FiniteBand/GenericBand bound the entire finite union of path images in
   one actual compact exhaustion stage k; take b=max h (k+1). Thus the common
   upper b exists with h<=b and all paths stay strictly inside band R m b.
6. The frozen DisjointPaths input acts ONLY on this already chosen finite path
   family. It supplies finite exterior requests, pairwise disjoint path images
   inside the same open band, and preserves each given side endpoint connection.
   H1I2R3DisjointPaths.requests_disjoint_supports uses the already proved compact
   separation theorem to obtain disjoint OPEN supports AFTER path separation.
   Changing the support fields leaves networkGraph definitionally unchanged.
7. **H1I2R3NetworkPaths** proves every point of either new side graph reaches an
   old point on that SAME side. This uses the stratum dichotomy, not just ambient
   reachability. The finite representative links therefore join ALL old side
   points and then ALL new side points. This is stronger than the requested
   implication from ambient Joined to side Joined, and proves simultaneous
   injectivity for both sides.

All selection, component algebra, uniform-depth and band/support arguments in
this list are proved. The only open assertion is step 6, explicitly frozen as
a relative general-position AND finite-frontier-cutting hypothesis.

## Exact frozen remaining input

# Continuation 3: frozen remaining input DisjointPaths U

This is a proposition definition, NOT an asserted axiom or a proved fact.
The exact compiled source is source/H1I2R3DisjointPaths.lean, pinned by
STATEMENT_FREEZE.sha256 after its successful probe and official build.

For every old X, every neat frontier N, every open ambient support B, every
finite index type, every assignment of physical sides and every already chosen
finite continuous path family lying in B on those sides with endpoints in X,
the input asks for finitely many exterior ArcRequests with disjoint closed path
images inside B. It must reproduce EACH given endpoint connection inside the
new network's corresponding physical side.

This is relative general position WITH finite frontier cutting. It includes
no branch selection, spanning forest existence, Inv1, OriginalRealization,
uniform depth, pi0 injectivity, NetworkLeaf, or NetInjectiveRouting assertion.
No smooth HandleSite is constructed. The independent ArcSiteLeaf task is untouched.

```lean
def DisjointPaths (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (ι : Type) [Finite ι] (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i)),
      (∀ i, p i ∈ X ∧ q i ∈ X) →
      (∀ i t, γ i t ∈ B ∩ sideSet U (s i)) →
      ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i k => Disjoint (range (A i).path) (range (A k).path)) ∧
        (∀ i, range (A i).path ⊆ B) ∧
        ∀ i, JoinedIn (networkGraph X A ∩ sideSet U (s i)) (p i) (q i)
```

Theorems in H1I2R3Routing prove, without other open input:
- netInjectiveRouting_of_disjointPaths R : DisjointPaths U -> NetInjectiveRouting R
- networkLeaf_holds' R : DisjointPaths U -> NetworkLeaf R
- i2GeometryW_of_arc_disjointPaths R : ArcSiteLeaf U -> DisjointPaths U -> i2GeometryW R

Uniform d=1 is proved from R.control; b depends on the finite path family via
its compact image union and actual exhaustion, as permitted by the frozen target.


The existing 4D finite-disjoint-regular-arc and off-level transversality sources
are promising suppliers for the remaining input. They were not assumed to
provide a finite cut into ArcRequests with frontier endpoints and preserved
inside-X side connections. DisjointPaths requests that precise additional
normalization, for arbitrary given finite side paths inside an open support.
No smooth HandleSite construction was attempted in continuation 3.

## Small independently reconstructable sub-lemmas

- H1I2R3FiniteFrontier.finite_components_compact_frontier: exact statement is in
  source/H1I2R3FiniteFrontier.lean. Hints: apply the accepted finite compact-set
  component cover to the frontier; a component missing the frontier is open
  as an ambient set and closed by closedness of S, so ambient connectedness
  makes it universal. This handles the extra component without a hidden
  nonempty-frontier premise.
- H1I2R3Exterior.pathConnected_exterior: exact statement is in the source.
  Hints: map the punctured space by x -> (max r ||x|| / ||x||) times x. Its
  image is exactly {x | r<=||x||}; use rank>1 for punctured-space path connectivity.
  No manifold or h-cobordism theorem is needed.
- H1I2R3Pullback.localRetraction_preimage: a local retraction preserving the
  range of a split embedding pulls back to the preimage. Hints: apply the
  continuous left inverse to each local retract and use its range preservation
  to prove membership in the old preimage.

## Official verification

Every mathematical module below passed an IDENTICAL-SOURCE exit-0 probe BEFORE
its official -001 build. All are <=300 lines. No official strike was consumed
by an unpassed probe, and no new official failure occurred.

| New module | Official exit |
|---|---:|
| H1I2Audit3 | 0 |
| H1I2R3Connected | 0 |
| H1I2R3DisjointPaths | 0 |
| H1I2R3Exterior | 0 |
| H1I2R3FiniteBand | 0 |
| H1I2R3FiniteFrontier | 0 |
| H1I2R3GenericBand | 0 |
| H1I2R3LocalStrata | 0 |
| H1I2R3NetworkPaths | 0 |
| H1I2R3Pullback | 0 |
| H1I2R3Representatives | 0 |
| H1I2R3Routing | 0 |
| H1I2R3SideFinite | 0 |
| H1I2R3SideLocal | 0 |
| H1I2R3SidePaths | 0 |

H1I2Audit3 probe 086 passed: 14 exact-type checks; 153 owned roots;
61,670 transitive constants; exactly propext/Classical.choice/Quot.sound.
It rejects imports of the three excluded failed modules and any accidental
unconditional netInjectiveRouting_holds/disjointPaths_holds claim.
Official **H1I2Audit3-001 exited 0**, peak RSS 4,920,976 KiB. All 15 new
modules (14 mathematical modules plus Audit3) have verified identical-source
exit-0 probes preceding their official -001 exit-0 builds. ZERO new official
failures. All 56 receipt snapshot/log/environment hashes and all 47 successful
source/olean pairs verified, with all four freeze entries intact.
H1I2ModuleManifest3.json and H1I2R3ProbeFirst.json pin the results.
The remaining geometric statement is also documented in H1I2R3SPEC.md.

Original accepted source files, all prior frozen declarations and the three
old failed files remain unchanged. DisjointPaths was additionally pinned in
STATEMENT_FREEZE.sha256. No network, subagents, Git state changes, environment
edits, installations or writes outside the task scope occurred.

---

# Preserved report through continuation 2 (superseded above where indicated)

# LEAD-CX-H1-I2 continuation 2 — current report, 2026-11-16

**GraphReplacementLeaf and ComponentTransferLeaf are now proved unconditionally.**
NetworkLeaf is still OPEN, with its remaining controlled finite routing input
isolated below. ArcSiteLeaf belongs to another worker and was not worked on.
The original theorem and unconditional I2 remain incomplete. New results are
proved candidates for Claude to review; no new acceptance gate is claimed.

All new declarations use namespace Poincare4D.H1.Handle.H1I2. The accepted
first-run report is preserved below; its older open-transfer status is superseded.

## Closed in this continuation

### Arbitrary neat-tail local geometry and network prerequisites

- **H1I2LocalRetract**: a local retraction in the explicit HasLocalRetraction
  sense gives a basis of path-connected neighbourhoods of the subspace.
- **H1I2LocalNeat**: ambient W is locally path connected using its actual open
  subset model in P times the closed interval. For N : NeatFrontier U X, the
  ACCEPTED hcCompactLevelCollarsTarget_holds yields the local clamp
  `w ↦ C.fflow (w, max (N.c - N.ρ w) 0)`. Its source is open, its clock is
  strictly within the allowed interval, its image lies in X, and it fixes all
  X-points in its source. Thus **neat_locallyPathConnected N** is unconditional.
  No inverse/product-coordinate field absent from HCLevelCollars is assumed.
  A complete local product chart is not separately claimed: the actual flow
  data give the required neighbourhood basis directly via local retractions.
- **H1I2NetComponents**: all components of arbitrary neat X are clopen. If
  Inv1 X, every point can be joined in X to a point outside ANY given compact
  ambient set, in its SAME component. Compact sets in an open piece of X meet
  only finitely many components of that piece.
- **H1I2NetFrontier**: if X is above level m and contains the h-tail, its compact
  frontier lies inside band R m (h+1). The literal subtype X intersect that band
  has only finitely many components meeting Fr X. No original-stage replacement.
- **H1I2NetSurjective**: BOTH physical end maps onto the Joined classes of X
  are surjective, with no routing hypothesis. The exact input from InvUpTo 1 is
  `hInv.1 (by omega) : Inv1 X`. It gives noncompactness, not a path directly.
  Closedness and compact exhaustion give an escaping point; the newly proved
  local path connectivity converts same-connected-component membership into
  Joined; R.control h keeps the whole bottom/top deformation above level h,
  hence inside X. This proves the automatic end-surjectivity argument formally.
  Inv1 never asserts that different components of X are joined.
- **H1I2NetAugment**: every point of any finite request-path graph can reach X.
  Consequently finite path augmentation preserves Inv1 and both end-surjectivity
  clauses, even though the thin graph need not itself have a neat frontier.
- **H1I2NetSupports**: finitely many pairwise disjoint compact subsets admit
  pairwise disjoint open supports inside any given open band containing them.
  The proof separates each pair of compact sets and takes finite intersections.
  It assumes the paths themselves are already disjoint.

### The frozen transfer leaf — CLOSED

H1I2NetGraph.graphReplacementLeaf_holds has EXACT type

```lean
∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, GraphReplacementLeaf U
```

The proof uses all frozen quantifiers and no ArcSiteLeaf or NetworkLeaf input.
It does not smooth any path or construct a HandleSiteR2. It reasons only about
the GIVEN cores and paths in GraphReplacementLeaf.

1. Each realized core is compact and path connected, lies in the same physical
   stratum, and intersects X at precisely the two requested endpoints. The two
   families have disjoint pieces, by the frozen disjoint-support hypotheses.
2. Urysohn on a compact Hausdorff path image supplies a scalar map to [0,1]
   fixing the two endpoints. Composing a path in the target piece gives a
   continuous map between pieces, with no injectivity assumption on the source
   path. Finite CLOSED-cover pasting glues these maps to identity on X.
3. Do this in both directions. Each composite remains in the corresponding
   connected edge, so it is joined to identity. For bottom/top it remains in
   that same stratum, using the uniform-stratum dichotomy and disjoint ends.
   The two pair maps transfer precisely both EndComponents Joined clauses.
4. For Inv1, a compact target component would pull its old component into the
   union of its compact ambient image and the finitely many compact old edges.
   The old component is ambient closed, so this would make it compact, contrary
   to Inv1. No false homotopy-invariance of noncompactness is used.

The supporting proved modules are H1I2NetGlue, H1I2NetAttachMaps,
H1I2NetComparison, H1I2NetPairMaps, H1I2NetInvariantMaps, H1I2NetComposite and
H1I2NetCoreFacts. **componentTransferLeaf_holds_unconditional** then applies
the previously accepted actual core-to-tail transfer.

## Exact remaining boundary: finite controlled simultaneous injectivity

H1I2NetRouting freezes the following remaining proposition. It is NOT proved.
Inv1 and both surjectivity clauses have been removed from this routing input
only because H1I2NetAugment proves them unconditionally.

```lean
def NetInjectiveRouting (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    IsClosed X → InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b : ℕ, h ≤ b ∧ ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i k => Disjoint (A i).support (A k).support) ∧
        (∀ i, (A i).support ⊆ band R m b) ∧
        ∀ s : Side, ∀ x y : {w : networkGraph X A | w.val ∈ sideSet U s},
          Joined x.val y.val → Joined x y
```

The compiled theorem **networkLeaf_of_injectiveRouting** proves that this
proposition suffices for the ORIGINAL frozen NetworkLeaf R, unchanged. The
compiled current I2 status is

```lean
i2GeometryW_of_arc_and_injectiveRouting (R : OriginalRealization U) :
  ArcSiteLeaf U → NetInjectiveRouting R → i2GeometryW R
```

A theorem with ONLY ArcSiteLeaf U as hypothesis was not obtained, because finite
routing has not been proved. There is no unconditional NetworkLeaf theorem.
The probe-only H1I2NetRoutingAttempt (064) used the actual finite frontier-band
component theorem, both actual end-surjectivity theorems and R.control; the
finite path-family/injectivity construction remained open. It had NO official
build. The failed first-run modules remain unchanged and unimported.

### What extra geometric work is actually needed

Disjointness of paths does not follow from shrinking supports around intersecting
paths. It also does not follow from local path connectivity alone: in the real
line any paths from 0 to 2 and from 1 to 3 both pass through 3/2 by the
intermediate value theorem, despite the four endpoints being distinct.

For this four/five-dimensional problem the remaining route is finite controlled
relative path routing: choose finite boundary component connections in the
shallower band, realize them without mutual intersections, cut the paths at
finitely many transverse crossings with rho=c, and verify that the resulting
outside-X subpaths enforce injectivity for BOTH physical end inclusions in the
final graph. The exact required output, including all support and margin
quantifiers, is NetInjectiveRouting above. A sufficient geometric supplier must
provide that output, not just arbitrary paths inside a connected component.

The source of `FiniteDisjointRegularArcFamily.exists_finite_disjoint_regular_arcs`
was inspected in codex-3/research/git_codex/finite_disjoint_regular_arc_family/source.
It is a useful FOUR-dimensional open-manifold supplier from JoinedIn in an open
set and pairwise distinct endpoints. It does not directly give the finite
rho=c cutting and simultaneous boundary component routing for arbitrary neat X.
No unavailable five-dimensional supplier or finite-cutting theorem was assumed.
This is a narrower remaining geometry problem than the former local-connectivity
blocker; that blocker is now closed.

## Short Mathlib-level tasks for independent reconstruction

Both files below are proved and compile using Mathlib alone. They are suitable
for a weaker prover to reconstruct independently; each complete file is 40–70
lines. The exact statements, including all hypotheses, are included.

**Task A (42 lines): local retractions imply local path connectivity.** Hints:
choose a path-connected neighbourhood in the open source, map it by the
retraction, and use the identity section to show its image is a neighbourhood
in the subspace. The source neighbourhood need not be invariant under r.

```lean
import Mathlib.Topology.Connected.LocallyPathConnected
noncomputable section
open Set Function Topology Filter
namespace Poincare4D.H1.Handle.H1I2
universe u
/-- A local retraction may land beyond its own source neighbourhood. -/
def HasLocalRetraction {Z : Type u} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ a : A, ∃ O : Set Z, IsOpen O ∧ a.val ∈ O ∧
    ∃ r : O → A, Continuous r ∧ ∀ x : O, x.val ∈ A → (r x).val = x.val

/-- Local retractions supply a basis of path-connected neighbourhoods. -/
theorem locallyPathConnected_of_localRetraction
    {Z : Type u} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
    {A : Set Z} (h : HasLocalRetraction A) : LocallyPathConnectedSpace A := by
  constructor
  intro a
  rw [hasBasis_self]
  intro t ht
  obtain ⟨O, hO, ha, r, hr, hfix⟩ := h a
  let o : O := ⟨a.val, ha⟩
  have hro : r o = a := Subtype.ext (hfix o a.property)
  letI : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hpre : r ⁻¹' t ∈ 𝓝 o := by
    apply hr.continuousAt.preimage_mem_nhds
    rwa [hro]
  obtain ⟨V, ⟨hV, hpV⟩, hVsub⟩ := (path_connected_basis o).mem_iff.mp hpre
  refine ⟨r '' V, ?_, hpV.image hr, ?_⟩
  · obtain ⟨B, hBV, hB, hoB⟩ := mem_nhds_iff.mp hV
    have hb : IsOpen ((Subtype.val : O → Z) '' B) :=
      hO.isOpenMap_subtype_val B hB
    have hnb : (Subtype.val : A → Z) ⁻¹' ((Subtype.val : O → Z) '' B) ∈ 𝓝 a :=
      (hb.preimage continuous_subtype_val).mem_nhds ⟨o, hoB, rfl⟩
    apply mem_of_superset hnb
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨y, hBV hy, ?_⟩
    apply Subtype.ext
    have hyA : y.val ∈ A := by rw [hxy]; exact x.property
    exact (hfix y hyA).trans hxy
  · rintro _ ⟨x, hx, rfl⟩
    exact hVsub hx
end Poincare4D.H1.Handle.H1I2
```

**Task B (45 lines): finite closed-cover gluing and endpoint maps.** Hints:
use Set.liftCover with locallyFinite_of_finite for gluing; for the second
theorem install CompactSpace on K and use the normal-space Urysohn function
with values in [0,1], then compose with the given path. Source paths may self-intersect.

```lean
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Connected.PathConnected
noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2
universe u v w
/-- Finite closed-cover gluing does not require interiors of the pieces to cover. -/
theorem glue_finite_closed {Z : Type u} {T : Type v}
    [TopologicalSpace Z] [TopologicalSpace T] {ι : Type w} [Finite ι]
    (C : ι → Set Z) (hC : ∀ i, IsClosed (C i)) (hcover : ⋃ i, C i = univ)
    (φ : ∀ i, C(C i, T))
    (hφ : ∀ i j z (hi : z ∈ C i) (hj : z ∈ C j), φ i ⟨z,hi⟩ = φ j ⟨z,hj⟩) :
    ∃ f : C(Z,T), ∀ i (z : C i), f z.val = φ i z := by
  let f : Z → T := Set.liftCover C (fun i => φ i) hφ hcover
  have heq (i : ι) (z : C i) : f z.val = φ i z := Set.liftCover_coe _
  have hf : Continuous f := (locallyFinite_of_finite C).continuous hcover hC (fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (φ i).continuous.congr (fun z => (heq i z).symm))
  exact ⟨⟨f,hf⟩, heq⟩

/-- A compact Hausdorff path-image can be sent continuously along another path
with the same prescribed endpoints, even if the first path is not injective. -/
theorem exists_endpoint_map {Z : Type u} {T : Type v}
    [TopologicalSpace Z] [T2Space Z] [TopologicalSpace T]
    {K : Set Z} (hK : IsCompact K) (a b : K) (hab : a ≠ b)
    {p q : T} (γ : Path p q) :
    ∃ f : C(K,T), f a = p ∧ f b = q ∧ range f ⊆ range γ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg0, hg1, hgb⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({a} : Set K))
    (isClosed_singleton : IsClosed ({b} : Set K)) (disjoint_singleton.mpr hab)
  let τ : C(K,unitInterval) := ⟨fun z => ⟨g z, hgb z⟩, g.continuous.subtype_mk _⟩
  refine ⟨γ.toContinuousMap.comp τ, ?_, ?_, ?_⟩
  · have hta : τ a = 0 := Subtype.ext (hg0 (by simp))
    change γ (τ a) = p
    rw [hta]
    exact γ.source
  · have htb : τ b = 1 := Subtype.ext (hg1 (by simp))
    change γ (τ b) = q
    rw [htb]
    exact γ.target
  · rintro z ⟨x, rfl⟩
    exact ⟨τ x, rfl⟩
end Poincare4D.H1.Handle.H1I2
```

A useful NEXT open sub-lemma for finite cutting (not proved here) has exact target:

```lean
∀ (f : ℝ → ℝ) (c : ℝ), ContDiff ℝ 1 f →
  (∀ t ∈ Set.Icc (0 : ℝ) 1, f t = c → deriv f t ≠ 0) →
  Set.Finite {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t = c}
```

Hints: the zero set is compact; continuity of the derivative and its nonzero
value make each crossing isolated (strict monotonicity on a small interval).
A compact discrete set is finite. A separate ordered-subdivision lemma must
then identify the finitely many outside intervals; this target alone is not
the entire routing theorem.

## Verification and boundaries

Every new Local/Net module is at most 89 lines (bound 300); Audit2 is 140 lines.
Each official new build had an IDENTICAL-SOURCE exit-0 probe completed before
the build started. H1I2ProbeFirst2.json records the 16 mathematical module checks.
All 16 official mathematical modules passed on -001, exit 0; no official failed
leaf build was attempted in this continuation. H1I2Audit2 probe 065 passed 10
exact-type checks, exclusions and all-owned standard-axiom closure: 121 roots,
61,469 transitive constants, exactly propext/Classical.choice/Quot.sound.
Official **H1I2Audit2-001 exited 0**, peak RSS 4,903,808 KiB; the same checks
passed. All 17 new modules, including Audit2, have identical-source successful
probes completed before their official -001 exit-0 builds. This continuation
has ZERO official failures. The nine first-run failures remain historical.
All 41 receipt snapshots/logs/environment hashes and all 32 successful
source/olean pairs were verified. All three frozen source digests are intact.
H1I2ModuleManifest2.json and H1I2ProbeFirst2.json pin the current receipts and
probe-first checks. No watchdog kill has occurred.

Original frozen statements and all three excluded failed-source files are
unchanged. H1I2NetRouting was additionally pinned in STATEMENT_FREEZE.sha256.
No network, subagent, installation, environment edit, Git mutation or write
outside the allowed scope occurred. References and other workers' tasks were
read-only. ArcSiteLeaf was not worked on.

---

# Archived report from the accepted first run (superseded where stated above)

# LEAD-CX-H1-I2 report — 2026-11-16

The original four-dimensional topological Poincare theorem remains INCOMPLETE.
I2 geometry is NOT proved unconditionally. Claude is the lead; this packet makes
no allocation or acceptance decision. All new declarations are under
`Poincare4D.H1.Handle.H1I2` (apart from the audit's nested namespace).

## Results

`improveTargets_of_geometry` in H1I2Status is proved by a single composition of
`improveTargets_of_splitR21` with the seven requested accepted suppliers.
Its declaration name is `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry`;
its hypotheses are precisely the four weak geometry targets and stagesMeetFrontier.
The requested names are all importable. modelRetractTarget_holds is in namespace HM.
No additional H1 handle hypothesis remains.

The following statements are also proved with no geometric leaf hypothesis:

- Path images in ArcRequest are compact and meet the old closed X exactly at
  their two specified frontier endpoints. Finite path graphs over closed X are closed.
- Each requested endpoint has rho=N.c and actual compatible level collars;
  negative collar time moves it outside X. The off-level endpoint hypotheses
  of the available transversality supplier are incompatible with these endpoints.
- The upper-tail inclusion alone implies compact Fr X for the literal arbitrary
  input X. This uses the actual compact exhaustion, not a substitute tail.
- An EndComponents pair-map lemma transfers both Joined conditions using
  continuous maps and ambient/boundary joining paths.
- StratRetract gives an actual continuous endpoint map and paths on its trace,
  including paths in each boundary stratum.
- **global_core_map** pastes the trace endpoint map to the identity on X across
  the closed cover of the new tail. It provides a continuous map into X union
  actual cores and ambient/bottom/top paths, without a gluing hypothesis.
- **invUpTo_two_core_to_tail** transfers Inv1 and BOTH EndComponents properties
  from X union actual cores to EVERY attaching HandleResultR2. This closes the
  actual handle-result part of the third frozen leaf. In particular no-compact-
  component preservation is proved, not assumed to follow from homotopy equivalence.
- The 43-line Mathlib-only component enumeration lemma below is proved with
  explicit local-connectivity and compact-meeting premises.

## Frozen statements and compiled reductions

PLAN.md predates new Lean and covers every HandleSiteR2 field, all I2 quantifiers,
source provenance, component geometry, supplier boundaries and risk order.
STATEMENT_FREEZE.sha256 pins H1I2Statements and the subsequently added, smaller
H1I2GraphStatements. The original frozen file has not been edited since freezing.
Every mathematical module and failed leaf attempt is below 400 lines.

`i2GeometryW_of_leaves` and `i2GeometryR2_of_leaves` are compiled conditional
reductions using ArcSiteLeaf, NetworkLeaf and ComponentTransferLeaf. The latter
uses the accepted unconditional handle chain and has actual nonempty results.

`componentTransferLeaf_of_graphReplacement` is now proved, and
`i2GeometryW_of_arc_network_graph` is a compiled finer reduction. Its exact
remaining sufficient inputs are the following; none is asserted to hold:

```lean
ArcSiteLeaf U
NetworkLeaf R
GraphReplacementLeaf U
```

With the standard P/U ambient instances in H1I2Statements, their full definitions are:

```lean
def ArcSiteLeaf (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (A : ArcRequest X),
    ∃ S : HandleSiteR2 X N .attach, Realizes A S

def NetworkLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    IsClosed X → InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b : ℕ, h ≤ b ∧ ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i i' => Disjoint (A i).support (A i').support) ∧
        (∀ i, (A i).support ⊆ band R m b) ∧ InvUpTo 2 n (networkGraph X A)

def GraphReplacementLeaf (U : Opens P) : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (j : ℕ) (A : Fin j → ArcRequest X) (S : Fin j → HandleSiteR2 X N .attach),
      Pairwise (fun i i' => Disjoint (A i).support (A i').support) →
      (∀ i, Realizes (A i) (S i)) → InvUpTo 2 n (networkGraph X A) →
      InvUpTo 2 n (X ∪ ⋃ i, (S i).disk)
```

ArcRequest includes a continuous joining path, distinct frontier endpoints,
interior outside X, an open support, placement interior or half bottom/top, and
path containment in that stratum. Realizes requires k=1, that placement and
support, and equality of the attaching endpoint set. Thus GraphReplacementLeaf
is an incidence/component problem for disjoint closed path images and disks;
it contains no handle-result conclusion.

## Attempts in prescribed risk order

1. H1I2Arc: three failed official attempts. First, the existing regular embedded
   four-dimensional arc theorem could not be applied to five-dimensional W.
   Second, accepted endpoint collars were actually supplied, but global joining
   and smoothing did not follow. Third, the exact smooth embedded core conditions
   were isolated; the subsequent HandleSiteR2 constructor elaborated, leaving
   relative smoothing with fixed endpoints and the rho radial signs open.
   The existing off-level transversality theorem fixes endpoints OFF the level;
   a proved endpoint-height lemma prevents using it at these endpoints.
2. H1I2Network: three failed official attempts. Actual compact Fr X is proved.
   Original-tail component enumeration does not enumerate arbitrary neat X;
   its local connectivity is not an instance supplied merely by the subspace.
   The final attempt isolated path-connected neighborhoods of a neat regular
   frontier and used R.control and the two deformation data, but did not derive
   the finite disjoint controlled network. Automatic surjectivity via ends and
   the placement of finitely many paths still need proof.
3. H1I2Transfer: three failed official attempts. Between attempts, trace paths,
   actual closed-cover gluing, pair-map transfer and noncompact-component
   transfer were PROVED in the successful modules. The final attempt isolates
   Inv1 and Inv2 for the replacement core graph, with exact old/new endpoint
   incidence available. Both graph-replacement goals remain open.

Failed files H1I2Arc.lean, H1I2Network.lean and H1I2Transfer.lean are preserved
uncompiled attempts. Their three snapshots and logs remain under build/.
They are deliberately absent from the audit import graph; none has an olean.
Their failed searches do not constitute proved declarations or new axioms.
No further attempts beyond the per-module limit are made.

## Source qualification

The literal requested F:3476–3500 in the supplied freedman1982.txt was read; it
concerns Theorems 10.1/10.2 in this copy. The actual improvement-2 text is
F:3559–3584, printed pages 440–441. It describes back and forth 1-handle exchanges
and index-one (5,4) handle pairs, and argues automatic surjectivity using ends.
The old SPEC line references are offset. No network was accessed to change them.
H1I1Components gives compact-component deletion and original-tail component
lemmas; this report does not turn those into arbitrary-neat-tail suppliers.

## A self-contained short Mathlib task for a weaker prover

The following 43-line file is independently compiled, uses only Mathlib, and is
suitable for independent reconstruction. The exact target is the first theorem;
the second gives the intended finite-enumeration consumer. Hints: cover the
compact set by open connected components, take a finite subcover, and use
connectedComponent_eq; then compose component equalities for the consumer.
No manifold, Freedman, or unproved geometry interface is needed.

```lean
import Mathlib.Topology.Connected.LocallyConnected

open Set Topology TopologicalSpace
namespace Poincare4D.H1.Handle.H1I2
universe u

/-- Compactness yields finitely many component representatives once components
are open. This lemma applies to X only after its local connectivity is proved. -/
theorem finite_components_meeting_compact
    {Z : Type u} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    {K : Set Z} (hK : IsCompact K) :
    ∃ s : Finset Z, ∀ x ∈ K, ∃ y ∈ s,
      connectedComponent x = connectedComponent y := by
  classical
  have hcover : K ⊆ ⋃ y : Z, connectedComponent y := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_connectedComponent⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun y : Z => connectedComponent y)
    (fun _ => isOpen_connectedComponent) hcover
  refine ⟨s, ?_⟩
  intro x hx
  have hmem := hs hx
  simp only [mem_iUnion] at hmem
  obtain ⟨y, hys, hxy⟩ := hmem
  exact ⟨y, hys, (connectedComponent_eq hxy).symm⟩

/-- If every component reaches that compact set, the same finite list covers
all components; no finiteness of compact components is substituted here. -/
theorem finite_components_of_compact_meeting
    {Z : Type u} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    {K : Set Z} (hK : IsCompact K)
    (hmeet : ∀ z : Z, ∃ x ∈ K, connectedComponent z = connectedComponent x) :
    ∃ s : Finset Z, ∀ z : Z, ∃ y ∈ s,
      connectedComponent z = connectedComponent y := by
  obtain ⟨s, hs⟩ := finite_components_meeting_compact hK
  refine ⟨s, ?_⟩
  intro z
  obtain ⟨x, hx, hzx⟩ := hmeet z
  obtain ⟨y, hy, hxy⟩ := hs x hx
  exact ⟨y, hy, hzx.trans hxy⟩

end Poincare4D.H1.Handle.H1I2
```

## Official verification

Receipts are in build/<module>-<attempt>.json, with source/log/olean hashes,
process exit codes, peak RSS, environment digest, and archived source snapshots.
Only the supplied build/probe wrappers were used for Lean. Every proof module
was probed first. The mathematical failed modules are capped at three each.
No watchdog kill has occurred. Audit and final integrity results follow below.

| Module | Receipt stem | Exit |
|---|---|---:|
| H1I2Arc | H1I2Arc-001 | 1 |
| H1I2Arc | H1I2Arc-002 | 1 |
| H1I2Arc | H1I2Arc-003 | 1 |
| H1I2Audit | H1I2Audit-001 | 0 |
| H1I2CompactFrontier | H1I2CompactFrontier-001 | 0 |
| H1I2Components | H1I2Components-001 | 0 |
| H1I2CoreMap | H1I2CoreMap-001 | 0 |
| H1I2CoreTransfer | H1I2CoreTransfer-001 | 0 |
| H1I2EndpointCollars | H1I2EndpointCollars-001 | 0 |
| H1I2FiniteComponents | H1I2FiniteComponents-001 | 0 |
| H1I2GraphReduction | H1I2GraphReduction-001 | 0 |
| H1I2GraphStatements | H1I2GraphStatements-001 | 0 |
| H1I2Network | H1I2Network-001 | 1 |
| H1I2Network | H1I2Network-002 | 1 |
| H1I2Network | H1I2Network-003 | 1 |
| H1I2Noncompact | H1I2Noncompact-001 | 0 |
| H1I2Prelim | H1I2Prelim-001 | 0 |
| H1I2Reduction | H1I2Reduction-001 | 0 |
| H1I2Statements | H1I2Statements-001 | 0 |
| H1I2Status | H1I2Status-001 | 0 |
| H1I2TracePaths | H1I2TracePaths-001 | 0 |
| H1I2Transfer | H1I2Transfer-001 | 1 |
| H1I2Transfer | H1I2Transfer-002 | 1 |
| H1I2Transfer | H1I2Transfer-003 | 1 |

Audit probe 038 passed: five exact-type checks; 66 owned declarations; 61,348
constants in their transitive dependency closure; exactly propext,
Classical.choice and Quot.sound. The throwing audit also rejects owned axioms,
unsafe/partial/compiler replacement declarations, missing modules and any
accidentally imported claimed proof of the three open frozen leaves.
Official H1I2Audit-001: exit 0, peak RSS 4,878,656 KiB. The same throwing
checks passed. All 24 source snapshots, logs and environment hashes verified;
all 15 successful source/olean hashes match their receipts; both frozen source
hashes are unchanged. No watchdog kills. H1I2ModuleManifest.json pins the results.
The three open leaf modules have no olean; all nine official failures are exit 1.
This run stops at the specified per-leaf limits. Claude retains the decision
on the next proof packet.

## Execution note

Writes stayed inside the assigned directory; references and all environments
were read-only. No Git state-changing command, installation, network access,
subagent, or external message was used. An initial inventory/read output exceeded
the requested 8 KB output cap; later outputs were bounded. This is an execution
deviation, not a mathematical or receipt claim. The initial relative-path write
failed before creating a source; its empty local probe-run directory is preserved.
