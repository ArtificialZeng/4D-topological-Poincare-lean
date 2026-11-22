import B2CRemainingSuppliesR3b
import B2CSeparatedIsolationSupplyR3b
import B2CIntrinsicChartOrbitsR3b
import B2CLocalPhysicalEndsR3b
import B2CCanonicalOrderingR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton
open OriginalCountableMorseDecomposition H2F H2L H2J

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
  {U : Opens P} {Z : RelTriad U} {D : BoundaryData Z}

/-- Local geometry still to be produced on the given marked carrier. -/
structure B2CLocalGeometricSuppliesR3b (A : AdmissibleInputR3 D) : Prop where
  seed : Nonempty (B2CBandedSeedHeightR3b A)
  ends : B2CLocalPhysicalEndsR3b A
  orbits : B2CIntrinsicNoCoreOrbitSupplyR3b A
  isolation : B2CSeparatedZeroOneIsolationSupplyR3b A
  trade : B2CTradeCrossingSupplyR3b A
  dual_isolation : B2CSeparatedZeroOneIsolationSupplyR3b (reverseInputR3b A)
  dual_trade : B2CTradeCrossingSupplyR3b (reverseInputR3b A)

theorem b2R3b_of_local_geometric_supplies {A : AdmissibleInputR3 D}
    (H : B2CLocalGeometricSuppliesR3b A) : B2R3b A := by
  let : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  obtain ⟨seed⟩ := H.seed
  exact b2R3b_of_remaining_supplies A seed (intrinsicEnds_of_local_referenceR3b H.ends)
    (intrinsic_separation_of_chart_orbit_supplyR3b H.orbits)
    (supported_zero_one_isolation_of_separated_heightR3b H.isolation) H.trade
    (supported_zero_one_isolation_of_separated_heightR3b H.dual_isolation) H.dual_trade

variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}

/-- Use A3 marks supplied by the owner of the joint layout on the literal
corrected Y and Q slabs at every index. -/
theorem b2R3b_on_joint_layout_of_local_geometric_supplies
    (J : JointCorrection O B X) (M : JointMarkSupply J)
    (Y : ∀ i, B2CLocalGeometricSuppliesR3b (MarkedCollarSupply.r3bInput (M.Y i)))
    (Q : ∀ i, B2CLocalGeometricSuppliesR3b (MarkedCollarSupply.r3bInput (M.Q i))) :
    (∀ i, B2R3b (Z := (jointLayoutFrom J).Yplus i) (MarkedCollarSupply.r3bInput (M.Y i))) ∧
    (∀ i, B2R3b (Z := (jointLayoutFrom J).Qplus i) (MarkedCollarSupply.r3bInput (M.Q i))) :=
  ⟨fun i => b2R3b_of_local_geometric_supplies (Y i),
    fun i => b2R3b_of_local_geometric_supplies (Q i)⟩

end Poincare4D.B2S.StandaloneR3b
