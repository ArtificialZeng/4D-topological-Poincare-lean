import B2CJointRemainingSuppliesR3b
import B2CPhysicalEndGermR3b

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

theorem b2s2R3b_of_end_germ_and_core_orbits {A : AdmissibleInputR3 D}
    (ends : B2CPhysicalEndGermSupplyR3b A) (orbits : B2CIntrinsicNoCoreOrbitSupplyR3b A) :
    B2S2R3b A := by
  let : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  exact b2s2R3b_of_intrinsic_separation A (intrinsicEnds_of_physical_end_germR3b ends)
    (intrinsic_separation_of_chart_orbit_supplyR3b orbits)

variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}

/-- The owner supplies incidence and the exterior normal-speed germ
on the corrected Y and Q layouts. -/
theorem b2s2R3b_on_joint_layout_of_local_ends_and_core_orbits
    (J : JointCorrection O B X) (M : JointMarkSupply J)
    (endsY : ∀ i, B2CPhysicalEndGermSupplyR3b (MarkedCollarSupply.r3bInput (M.Y i)))
    (endsQ : ∀ i, B2CPhysicalEndGermSupplyR3b (MarkedCollarSupply.r3bInput (M.Q i)))
    (orbitsY : ∀ i, B2CIntrinsicNoCoreOrbitSupplyR3b (MarkedCollarSupply.r3bInput (M.Y i)))
    (orbitsQ : ∀ i, B2CIntrinsicNoCoreOrbitSupplyR3b (MarkedCollarSupply.r3bInput (M.Q i))) :
    (∀ i, B2S2R3b (Z := (jointLayoutFrom J).Yplus i) (MarkedCollarSupply.r3bInput (M.Y i))) ∧
    (∀ i, B2S2R3b (Z := (jointLayoutFrom J).Qplus i) (MarkedCollarSupply.r3bInput (M.Q i))) :=
  ⟨fun i => b2s2R3b_of_end_germ_and_core_orbits (endsY i) (orbitsY i),
    fun i => b2s2R3b_of_end_germ_and_core_orbits (endsQ i) (orbitsQ i)⟩

end Poincare4D.B2S.StandaloneR3b
