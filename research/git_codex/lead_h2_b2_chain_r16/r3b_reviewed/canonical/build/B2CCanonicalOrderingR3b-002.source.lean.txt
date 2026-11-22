import B2CIntrinsicOrderingR3b
import H2JStatements

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open OriginalCountableMorseDecomposition H2F H2L H2J

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {seed : OriginalRealization U} {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}

/-- The literal Q at the first canonical slab has a one-marked
quadrant. Even the old boundary data are impossible there. -/
theorem canonicalQ_zero_has_no_R3b_input (O : AnchoredOutput seed)
    (B X : ℕ → RelTriad U) :
    IsEmpty (Σ D : BoundaryData ((canonicalLayout O B X).Qplus 0), AdmissibleInputR3 D) :=
  ⟨fun x => (canonicalQ_no_boundaryData O).false x.1⟩

theorem canonical_R3b_family_impossible (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    IsEmpty (∀ i, Σ D : BoundaryData ((canonicalLayout O B X).Qplus i), AdmissibleInputR3 D) :=
  ⟨fun f => (canonicalQ_zero_has_no_R3b_input O B X).false (f 0)⟩

/-- The corrected marks supply the very same closed band and reference field
through the A3 protected-band producer. -/
def MarkedCollarSupply.r3bInput {Z : RelTriad U} (M : MarkedCollarSupply Z) :
    AdmissibleInputR3 M.bands.boundaryData :=
  (M.bands.admissibleR3 (a3_marked_residents M.side_nonempty).1
    (a3_marked_residents M.side_nonempty).2).toStandalone

/-- The precise physical-end extension for each corrected canonical slab.
It is used only on the compact intrinsic band. No regularity test is imposed
on exterior values of the extended height. -/
structure B2CCanonicalIntrinsicEndSupplyR3b (J : JointCorrection O B X)
    (M : JointMarkSupply J) where
  Y : ∀ i, B2CIntrinsicEndSupplyR3b (MarkedCollarSupply.r3bInput (M.Y i))
  Q : ∀ i, B2CIntrinsicEndSupplyR3b (MarkedCollarSupply.r3bInput (M.Q i))

/-- The actual ordering consumer uses the corrected canonical A2/A3
layout and the two local cutoff suppliers of those same carriers. -/
theorem b2s2R3b_on_joint_layout_of_intrinsic_cutoffs [SecondCountableTopology P]
    (J : JointCorrection O B X) (M : JointMarkSupply J)
    (Y : ∀ i, B2CIntrinsicInversionCutoffSupplyR3b (MarkedCollarSupply.r3bInput (M.Y i)))
    (Q : ∀ i, B2CIntrinsicInversionCutoffSupplyR3b (MarkedCollarSupply.r3bInput (M.Q i))) :
    (∀ i, B2S2R3b (Z := (jointLayoutFrom J).Yplus i) (MarkedCollarSupply.r3bInput (M.Y i))) ∧
    (∀ i, B2S2R3b (Z := (jointLayoutFrom J).Qplus i) (MarkedCollarSupply.r3bInput (M.Q i))) :=
  ⟨fun i => b2s2R3b_of_intrinsic_inversion_cutoffs (Y i),
    fun i => b2s2R3b_of_intrinsic_inversion_cutoffs (Q i)⟩

theorem b2s2R3b_on_joint_layout_of_separated_footprints [SecondCountableTopology P]
    (J : JointCorrection O B X) (M : JointMarkSupply J)
    (ends : B2CCanonicalIntrinsicEndSupplyR3b J M)
    (Y : ∀ i, B2CIntrinsicSeparationSupplyR3b (MarkedCollarSupply.r3bInput (M.Y i)))
    (Q : ∀ i, B2CIntrinsicSeparationSupplyR3b (MarkedCollarSupply.r3bInput (M.Q i))) :
    (∀ i, B2S2R3b (Z := (jointLayoutFrom J).Yplus i) (MarkedCollarSupply.r3bInput (M.Y i))) ∧
    (∀ i, B2S2R3b (Z := (jointLayoutFrom J).Qplus i) (MarkedCollarSupply.r3bInput (M.Q i))) :=
  ⟨fun i => b2s2R3b_of_intrinsic_separation _ (ends.Y i) (Y i),
    fun i => b2s2R3b_of_intrinsic_separation _ (ends.Q i) (Q i)⟩

end Poincare4D.B2S.StandaloneR3b
