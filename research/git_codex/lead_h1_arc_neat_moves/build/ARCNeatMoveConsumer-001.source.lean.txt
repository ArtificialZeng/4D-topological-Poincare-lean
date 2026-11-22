import ARCNeatMoves
import ARCTransportReduction
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- Membership in the move orbit is locally constant in the exterior of the
given neat frontier. The inverse of the actual move proves the reverse. -/
theorem neat_orbit_local (N : NeatFrontier U X) (z x : St A) (hx : x ∈ exterior A) :
    ∃ V : Set (St A), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, (x ∈ orbit z ↔ y ∈ orbit z) := by
  obtain ⟨V,hV,hxV,_,hmove⟩ := neatMoveTarget_holds N A x hx
  refine ⟨V,hV,hxV,?_⟩
  intro y hy
  obtain ⟨m,hmxy⟩ := hmove y hy
  constructor
  · rintro ⟨ms,hms⟩
    refine ⟨ms++[m],?_⟩
    rw [composite_append_apply,hms]
    exact hmxy
  · rintro ⟨ms,hms⟩
    refine ⟨ms++[m.symm],?_⟩
    rw [composite_append_apply,hms]
    change m.homeo.symm y = x
    rw [← hmxy,m.homeo.symm_apply_apply]

theorem neat_orbit_joined (N : NeatFrontier U X) (z x : St A)
    (hjoin : JoinedIn (exterior A) z x) : x ∈ orbit z := by
  obtain ⟨γ,hγ⟩ := hjoin
  have hγO : range γ ⊆ exterior A := by rintro _ ⟨t,rfl⟩; exact hγ t
  have hseed : z ∈ orbit z := ⟨[],rfl⟩
  have hsub : range γ ⊆ orbit z := by
    apply ARC.propagate_open (isPreconnected_range γ.continuous) _
      (show z ∈ range γ from ⟨0,γ.source⟩) hseed
    intro y hy
    obtain ⟨V,hV,hyV,hloc⟩ := neat_orbit_local N z y (hγO hy)
    exact ⟨V,hV,hyV,fun w hw _ => hloc w hw⟩
  exact hsub ⟨1,γ.target⟩

/-- Reach on the actual supplied frontier, from a joined pair of tips. -/
theorem neat_reach_of_joinedTips (N : NeatFrontier U X)
    (B : Seed N A) (C : TargetCollar N A)
    (hj : JoinedIn (exterior A) B.tip (C.axis (3*C.ε))) :
    ∃ ms : List (ChartMove A), composite ms B.tip = C.axis (3*C.ε) :=
  neat_orbit_joined N B.tip (C.axis (3*C.ε)) hj

/-- The accepted seed supplier and the new neat moves discharge the first two
geometric inputs to the unchanged exact arc-core target. -/
theorem exactArcCoreTarget_of_neat_transport
    (hj : JoinedTipsTarget U) (he : EndTarget U)
    (hc : ConnectorTarget U) (ha : AssemblyTarget U) :
    exactArcCoreTarget U := by
  intro X N A
  obtain ⟨⟨B⟩,⟨C⟩⟩ := seedTarget_holds N A
  obtain ⟨ms,hms⟩ := neat_reach_of_joinedTips N B C (hj N A B C)
  obtain ⟨D,_,_⟩ := he N A B C ms hms
  obtain ⟨c⟩ := hc N A C D
  exact ha N A C D c

theorem arcSiteLeaf_of_neat_transport
    (hj : JoinedTipsTarget U) (he : EndTarget U)
    (hc : ConnectorTarget U) (ha : AssemblyTarget U) :
    ArcSiteLeaf U :=
  arcSiteLeaf_of_exactCore (exactArcCoreTarget_of_neat_transport hj he hc ha)
end Poincare4D.H1.Handle.H1I2.ARCTransport
