import H3AssemblyR3
import H3SanityR2

/-!
# §10 H3, revision 3 — compiled checks (LEAD-CL-H3-DESIGN)

Original theorem INCOMPLETE. No instance of `BlueprintR21` exists, so the checks are
conditional statements over an arbitrary blueprint.
* D-RR1: `zeroFlow_not_export`, `zeroFlow_no_package`: the re-review's stationary flow
  is the flow of no export, hence of no package, as soon as `W` has a non-critical point.
* FALSE VARIANT rejected: `constHeight_rejected` (an export with constant height).
* D-RR4a: `oneMove_trivial`: with no B towers and trivial Casson isotopies the one-move
  action exists, for ANY returned charts of both tracks.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.Sanity
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

section Flow
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

variable (R) in
/-- The stationary flow of the re-review (`RevH3CheckR2.zeroFlow`): zero field, identity
map, all times. -/
def zeroFlow : ThreadingContract.LocalMorseFlow R where
  height := fun _ => 0
  field := fun _ => 0
  map := fun _ w => w
  domain := univ
  domain_open := isOpen_univ
  continuous := continuous_snd.continuousOn
  zero := fun _ _ => rfl
  add := fun _ _ _ _ _ _ => rfl
  integral := fun w => by
    letI := @CappedBoundary.cappedChartedSpace Euclidean4 _ P _ _ U
    exact (isMIntegralCurve_const (I := NativeComparisonTransport.nativeModel)
      (M := ↥(ThreadingContract.RealW U)) (x := w) (v := fun _ => 0) rfl).isMIntegralCurveOn _

/-- D-RR1, COMPILED: the zero-flow trick no longer works. If some point of `W` is not a
chunk critical point, no flow export has the stationary flow. -/
theorem zeroFlow_not_export (F : FlowExportR3 B) (hnc : ∃ w, w ∉ criticalSet B) :
    F.flow ≠ zeroFlow R := by
  intro h
  obtain ⟨w, hw⟩ := hnc
  have h1 : ((1 : ℝ), w) ∈ F.flow.domain := by rw [h]; exact mem_univ _
  have h2 := F.strict w 1 h1 one_pos hw
  rw [h] at h2
  exact lt_irrefl _ h2

/-- D-RR1, COMPILED: hence no package (and no certificate with provenance) lives on
the stationary flow: a package is indexed by an export and uses `F.flow`. -/
theorem zeroFlow_no_package (F : FlowExportR3 B) (hnc : ∃ w, w ∉ criticalSet B)
    (hF : F.flow = zeroFlow R) : IsEmpty (PackageR3 B F) :=
  ⟨fun _ => zeroFlow_not_export F hnc hF⟩

/-- FALSE VARIANT, rejected: a flow export whose height is constant. Every point that
flows for a positive time would be critical. -/
theorem constHeight_rejected (F : FlowExportR3 B)
    (hconst : ∀ w w', F.flow.height w = F.flow.height w') (w : W U) (t : ℝ)
    (ht : (t,w) ∈ F.flow.domain) (hpos : 0 < t) : w ∈ criticalSet B := by
  by_contra hw
  have := F.strict w t ht hpos hw
  rw [hconst (F.flow.map t w) w] at this
  exact lt_irrefl _ this

end Flow

section OneMove
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- The constant ambient isotopy. -/
def idIsotopy (U : Opens P) : Section10SkeletonR2.AmbientIsotopyR2 U where
  map := fun _ => Homeomorph.refl _
  joint := continuous_snd
  inverse_joint := continuous_snd
  initial := fun _ => rfl
  support := ∅
  compact := isCompact_empty
  fixed_outside := fun _ _ _ => rfl
  bottom_fixed := fun _ _ => rfl
  top_fixed := fun _ _ => rfl

theorem idIsotopy_image (t : unitInterval) (S : Set (W U)) : (idIsotopy U).map t '' S = S := by
  ext x; simp [idIsotopy]

/-- D-RR4a, COMPILED: the one-move H5 action is satisfiable on the trivial instance.
With no B towers and trivial Casson isotopies, the identity motions form a
`OneMoveActionR3`, whatever the returned charts `H` (K⁺ track) and `Hm` (K⁻ track) are:
no chart of either track is asked for a formula it cannot have. -/
theorem oneMove_trivial (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    {A : H3aCertificateR3 T} {N : PassNormalization T} {C : PostPassConfiguration N}
    {X : PostPassTowers N C} {J : RequestFamily N C X} (D : H3dCertificateR3 Φ A X J)
    (H : ReturnedFamilyR3 J.toLegacy) (Hm : MinusReturned D.base)
    (h0 : ∀ m, (T.Bconstructed m).count = 0)
    (hc : ∀ m t x, (A.bsys m).casson.map t x = x) (hG : G0middleR3 Φ T A) :
    Nonempty (OneMoveActionR3 Φ D H Hm) := by
  refine ⟨{ Bmove := fun _ => idIsotopy U
            whitney := fun _ => idIsotopy U
            half_casson := fun m t x => (hc m t x).symm
            half_whitney := fun m t x => (hc m 1 x).symm
            formula0 := fun j => (Fin.cast (h0 0) j).elim0
            formula := fun i j => (Fin.cast (h0 (i+1)) j).elim0
            start0 := fun j => (Fin.cast (h0 0) j).elim0
            start := fun i j => (Fin.cast (h0 (i+1)) j).elim0
            action0 := fun j => (Fin.cast (h0 0) j).elim0
            action := fun i j => (Fin.cast (h0 (i+1)) j).elim0
            support := ⟨empty_subset _, fun i => empty_subset _⟩
            level := fun m t => idIsotopy_image t _
            offB := ?_
            plus_transport := fun m => (hG.2.2.2.1 m).some.plus }⟩
  intro m k j
  rw [idIsotopy_image, Set.disjoint_left]
  rintro p ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨s', rfl⟩, hEq⟩
  have e : (A.bsys m).d k s = (A.bsys m).a j s' :=
    Subtype.ext (by rw [(A.bsys m).d_eq, (A.bsys m).a_eq, hc]; exact hEq.symm)
  exact (Fin.cast (h0 m) ((A.bsys m).cover.coverage.symm ⟨k, j, ⟨s, s', e⟩⟩).1).elim0

end OneMove
end Poincare4D.H3.Sanity
