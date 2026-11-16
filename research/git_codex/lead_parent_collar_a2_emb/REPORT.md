# Continuation 2 completed, 2026-11-16

Both requested declarations are proved in namespace
`Poincare4D.ParentCollarLead.PCE` and compiled in PCEGlue.

```lean
theorem continuousProduced_holds (hJ : junctionSmallTarget) :
    PCE.ContinuousProduced hJ

theorem embProduced_of_inj (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ) : PCA2.EmbProduced hJ
```

The embedding theorem has exactly the requested junction and fundamental
injectivity inputs. Whole-parent continuity is discharged by the new proof.
The declarations build on the accepted gate AcceptPCollA2Emb, supplied commit
867bca7b00. Independent review of this continuation remains pending.

| Module | Result | Lines | Official attempt |
|---|---|---|---|
| PCEPieces | Continuous closed-piece formulas, including both cone endpoints and the singular core limit | 228 | 001, exit 0 |
| PCEAgree | Actual pieceMap equals each closed formula, and formulas agree on their overlaps | 212 | 001, exit 0 |
| PCEPeriodic | Integer-shift invariance, phase-1/phase-0 agreement, and transport from the fundamental interval | 91 | 001, exit 0 |
| PCEGlue | Finite closed gluing, continuousProduced_holds and embProduced_of_inj | 89 | 001, exit 0 |
| PCEAudit2 | Cumulative throwing audit of the full dependency chain | 62 | 001, exit 0 |

## Final verification result

PCEAudit2 probe 043 and official attempt 001 both exited 0. The throwing
cumulative audit passed for 12 proof modules, 129 owned declarations, 108 theorem
constants including generated/private declarations, and 59,799 transitive closure
constants. Both requested final declarations use propext, Classical.choice and
Quot.sound. Imported library compiler overrides are recorded in the audit log,
and owned overrides are rejected as in the accepted first packet.

Final hash verification passed for all five new source files, official source
snapshots, compiled objects, logs and environment receipts. All seventeen
recorded supplier-object hashes and six reference-source hashes also passed the
final readback. VERIFICATION2.json records these checks. Independent review of
the continuation remains pending.

## Closed-piece continuity

PCEPieces defines closedCone for each junction, closedLocal and closedOutside
on the actual parent side. Its formulas retain depth zero and the full closed
transverse disk. The corrected local formula is continuous through zero depth.
The outside block formula is continuous through the embedding of its original
outside coordinates.

The cone proof handles three regimes. On the non-core open junction box it
uses the prepared smoothness theorem. At the closed eta endpoint the weight
vanishes locally and the map agrees with continuous jLocalR2. At zero
regularized depth the local-side weight also vanishes locally away from the
junction slice. At the slice the two branches agree, and the accepted bounded
interpolation lemma supplies the limit. Outside polar continuity there uses
slice_mem_goodB and cda_jOut on their actual domains.

The closed eta endpoint retains port-disk membership. Its radial parameters
have norm at most eta, and the preparation gives eta at most half the control
radius. The resulting strict radial bounds and closed normal bound supply
membership in cReg.

## Pointwise identities and overlaps

PCEAgree extends the original attaching trace to the closed local and outside
formulas. These arguments are adapted with attribution from the read-only
PCA2CoreCase9 source and are reproved in the present scope. The regularized
polar conversion adapts JunctionFormula.patchCoord_jLocal.

The cone is identified with the actual map on its entire closed phase piece,
including the core and eta endpoint. At eta, jPolarR2_local and the regularized
polar conversion identify its block value with the local formula. Core values
use jLocalR2_core, the exact junction slice identity, and the original attaching
map. The local and outside identities include both of their phase endpoints.

cone_local_agreement and cone_outside_agreement establish equality for every
shared point of the corresponding closed pieces. seam_formula_agreement
identifies the outside formula at phase 1 with the false-cone formula at phase
0, with the same depth and transverse coordinate.

## Closed gluing and periodicity

The exact Mathlib gluing lemma is ContinuousOn.union_of_isClosed, from
Mathlib/Topology/ContinuousOn.lean. PCEGlue uses it on the parent-domain subtype
for the four closed phase bands [0,eta], [eta,1/2-eta], [1/2-eta,1/2] and [1/2,1].
The core is included in those bands through the proved closed extensions.

PCEPeriodic proves invariance under subtraction of any integer from the lifted
phase using Int.fract_sub_intCast and pieceMap_phaseReduce. For each parent
point it glues two adjacent translated closed strips. Their union contains a
relative neighborhood of that point. This proves whole-parent continuity
across the phaseReduce seam, including integer phases.

## Verification and provenance

Successful source probes precede each official build. All five new modules
are below the 300-line bound. The supplied wrappers enforce 240 seconds,
8 GiB and 8,000,000 heartbeats. Source snapshots, logs and official receipts
are preserved under build. Probe history continues from run 025.

INPUTS2.json records six read-only reference sources and seventeen
first-resolved object hashes. It includes attribution sources, the exact
Mathlib gluing source and the accepted topology dependencies. All writes for
this continuation are inside the assigned scope.

The prior report follows as a chronological record. Its continuity gap is
resolved by this continuation.

---

# LEAD-CX-PCOLL-A2-EMB report

## Outcome

The requested two-input theorem `embProduced_of_inj hJ hI` remains open.
The compiled final theorem is

```lean
Poincare4D.ParentCollarLead.PCE.embProduced_of_inj_of_continuous
  (hJ : junctionSmallTarget)
  (hI : PCA2.FundamentalInjectivityProduced hJ)
  (hC : PCE.ContinuousProduced hJ) : PCA2.EmbProduced hJ
```

Its single additional input is whole-parent continuity of the actual chosen map.
The full definition is

```lean
def ContinuousProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    ContinuousOn (PCA2.producedMap hJ sign k N ε₀ hε₀)
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k)
        (PCA2.chosenTube hJ sign k ε₀ hε₀).coordinates.ε)
```

All names in the actual module use the enclosing ParentCollarLead.PCE namespace
and `open PCA2`. The displayed hypotheses expand to that exact declaration.

## Route check

| Step | Result | Evidence or remaining work |
|---|---|---|
| 1, continuity | Partial | PCEContinuous proves continuous regularized depth at zero, the entire closed-core attaching branch including its rim, and every prepared negative polar cone. Whole-parent continuity remains open. |
| 2, invariance of domain | Proved and localized | PCEHalfSpaceID proves product half-space reflection. PCEManifoldID localizes to arbitrary boundary-reading target charts. PCEWindowGeometry supplies actual window coordinates and open embeddings of relative open half-space domains. |
| 3, block boundary | Proved | PCEBlockBoundary provides an H4 chart at every actual block point with exact boundary-height-zero equivalence. Boundary charts come from SBase. Interior charts come from blockPatch.half. |
| 4, final consumer | Conditional | PCEMain combines actual window injectivity, actual boundary law and the proved topology. Only ContinuousProduced is added to hJ and hI. |
| 5, audit | Passed | PCEAudit checks all declarations from eight owned proof modules and their transitive closure. |

The phase window is `abs (q.1.re - τ) < 1/4`, so its width is 1/2.
PCA2.phase_window_injective eliminates the integer shift from fundamental
injectivity. The final proof uses this existing theorem.

## Exact continuity gap and next proof

The restriction of pieceMap to its closed core is continuous. This leaves the
limit as non-core points approach the core. The prepared cone embedding handles
strictly negative-depth polar coordinates. Closed depth-zero annulus points,
core approach limits and interface gluing require further proofs.

A direct continuation should establish continuous closed-piece extensions of the
actual core, false cone, local, true cone and outside formulas. Match the core
trace to each adjacent formula, including the disk rim. Prove continuity of the
cone at regularized depth zero using the bounded interpolation lemma below and
the exact branch agreement on the junction slice. Glue on the fundamental
phase interval by a finite closed cover. Finally use periodic endpoint agreement
to remove the discontinuity introduced by Int.fract in phaseReduce.

The requested closed-cover argument has therefore been investigated and split
into compiled ingredients. Assembly into ContinuousProduced remains open.
PCEMain lists whole-parent continuity explicitly.

## Local invariance-of-domain dependency

The supplied environment imports
`DifferentialGeometry.Topology.InvarianceOfDomainManifold` successfully. Its
HasInvarianceOfDomain class belongs to `DifferentialGeometry.Topology`.
An initial unqualified name check failed and was corrected by that namespace.

The local DifferentialGeometry source also contains
`DifferentialGeometry/Topology/HalfSpaceInvarianceOfDomain.lean`.
Probe 004 failed because the first supplier overlay lacks its .olean.
The exact missing object was

```
/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_signed_corner_coordinates/supplier_overlay/DifferentialGeometry/Topology/HalfSpaceInvarianceOfDomain.olean
```

PCEHalfSpaceID adapts that existing reflection proof with explicit attribution and
a local namespace. INPUTS.json records the original source hash. This choice
enables local compilation through the supplied wrapper. Its theorem needs equal finite dimensions,
continuity, injection and the exact boundary-height equivalence. The actual
consumer discharges all those inputs except whole-map continuity.

## Self-contained lemma for a weaker prover

The following complete 47-line Mathlib module is compiled as PCEInterpolation.
The precise within-set theorem also applies on closed phase pieces. The proof
uses subtraction, the norm bound for scalar multiplication and squeeze_zero'.
Continuity of the weight has no role in its hypotheses.

```lean
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Poincare4D.ParentCollarLead.PCE

/-- A bounded interpolation weight preserves continuity where its branches agree.
The weight itself may be discontinuous at the point. -/
theorem continuousAt_bounded_interpolation
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : X → V} {w : X → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀)
    (heq : b x₀ = a x₀) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ContinuousAt (fun x => a x + w x • (b x - a x)) x₀ := by
  have hd : Tendsto (fun x => b x - a x) (𝓝 x₀) (𝓝 (0 : V)) := by
    simpa only [heq, sub_self] using (hb.tendsto.sub ha.tendsto)
  have hnorm : Tendsto (fun x => ‖b x - a x‖) (𝓝 x₀) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hd.norm
  have hbound : ∀ x, ‖w x • (b x - a x)‖ ≤ ‖b x - a x‖ := by
    intro x
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)).trans_eq (one_mul _)
  have hnormzero : Tendsto (fun x => ‖w x • (b x - a x)‖) (𝓝 x₀) (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall hbound) hnorm
  have hz : Tendsto (fun x => w x • (b x - a x)) (𝓝 x₀) (𝓝 (0 : V)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnormzero
  have hsum : Tendsto (fun x => a x + w x • (b x - a x)) (𝓝 x₀) (𝓝 (a x₀)) := by
    simpa only [add_zero] using ha.tendsto.add hz
  simpa only [ContinuousAt, heq, sub_self, smul_zero, add_zero] using hsum

/-- The same limit applies along a closed phase piece or the closed parent side. -/
theorem continuousWithinAt_bounded_interpolation
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set X} {a b : X → V} {w : X → ℝ} {x₀ : X} (hx₀ : x₀ ∈ s)
    (ha : ContinuousWithinAt a s x₀) (hb : ContinuousWithinAt b s x₀)
    (heq : b x₀ = a x₀) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) :
    ContinuousWithinAt (fun x => a x + w x • (b x - a x)) s x₀ := by
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ hx₀).mpr
  exact continuousAt_bounded_interpolation
    ((continuousWithinAt_iff_continuousAt_domRestrict a hx₀).mp ha)
    ((continuousWithinAt_iff_continuousAt_domRestrict b hx₀).mp hb)
    heq (fun x => hw x.val x.property)

end Poincare4D.ParentCollarLead.PCE
```

For the junction application take a = jLocalR2, b = jOut and w = jWeightR.
PCA2.jWeightR_bounds supplies the weight bound. The remaining application needs
continuity of the two branches and equality of their values at the singular
junction point. PCEInterpolation supplies the limit implication once these
specific geometric inputs have been proved.

## Official verification

Every official build used attempt 001 and exited 0. Each had a successful source
probe before the official build. The supplied wrappers enforce 240 seconds,
8 GiB and 8,000,000 heartbeats.

| Module | Receipt | Exit | Peak RSS KiB |
|---|---|---|---|
| PCEAudit | build/PCEAudit-001.json | 0 | 4608368 |
| PCEBlockBoundary | build/PCEBlockBoundary-001.json | 0 | 4076656 |
| PCEContinuous | build/PCEContinuous-001.json | 0 | 3944112 |
| PCEHalfCoordinates | build/PCEHalfCoordinates-001.json | 0 | 4139296 |
| PCEHalfSpaceID | build/PCEHalfSpaceID-001.json | 0 | 2911024 |
| PCEInterpolation | build/PCEInterpolation-001.json | 0 | 1832912 |
| PCEMain | build/PCEMain-001.json | 0 | 4130064 |
| PCEManifoldID | build/PCEManifoldID-001.json | 0 | 3010400 |
| PCEWindowGeometry | build/PCEWindowGeometry-001.json | 0 | 4071936 |

A final file check verified source-before/source-after, source snapshots,
objects, logs and environment hashes against all nine official receipts.
INPUTS.json records ten first-resolved external objects and ten read-only
references. The ten recorded object hashes were rechecked after compilation.
External libraries were reused from the supplied environment.

The throwing audit reports 8 proof modules, 69 owned declarations, 59 theorem
constants including generated/private declarations, and 59,631 closure
constants. The only transitive axioms are propext, Classical.choice and Quot.sound.
Owned declarations are checked for axioms, unsafe/partial declarations and
implementation overrides. Unsafe/partial declarations and nonstandard axioms
are rejected throughout the closure. Existing library implementation overrides
are recorded by the audit for Lean.Name.num, Lean.Name.str, Lean.Name.anonymous,
Nat.repr, List.attachWith and Array.foldlM. Their kernel definitions participate
in the closure check. An initial over-broad audit rejected Lean.Name.num, and
the final audit records these imported compiler overrides explicitly.

PCEWindowGeometry has one deprecated-name warning for Set.mem_setOf_eq.
All nine source modules compiled successfully. Independent review
of this packet remains pending.

## Execution notes

Some early discovery outputs exceeded the requested 8 KB limit.
Later compiler outputs were bounded. All writes are under the assigned scope.
The reflection proof adaptation and the explicitly conditional final theorem
are the implementation decisions recorded for lead review.
