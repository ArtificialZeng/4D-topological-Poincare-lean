import ARCTransportMoves
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff
namespace ARC
theorem propagate_open {E : Type*} [TopologicalSpace E] {S R : Set E}
    (hS : IsPreconnected S)
    (hloc : ∀ x ∈ S, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      y ∈ S → (x ∈ R ↔ y ∈ R))
    {z : E} (hz : z ∈ S) (hzR : z ∈ R) : S ⊆ R := by
  let U := interior (R ∪ Sᶜ)
  let V := interior (Rᶜ ∪ Sᶜ)
  have hU : ∀ x ∈ S, x ∈ R → x ∈ U := by
    intro x hx hxR
    obtain ⟨V, hV, hxV, hδloc⟩ := hloc x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hV.mem_nhds hxV] with y hy
    by_cases hyS : y ∈ S
    · exact Or.inl ((hδloc y hy hyS).mp hxR)
    · exact Or.inr hyS
  have hV : ∀ x ∈ S, x ∉ R → x ∈ V := by
    intro x hx hxR
    obtain ⟨V, hV, hxV, hδloc⟩ := hloc x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hV.mem_nhds hxV] with y hy
    by_cases hyS : y ∈ S
    · exact Or.inl (fun hyR => hxR ((hδloc y hy hyS).mpr hyR))
    · exact Or.inr hyS
  intro y hy
  by_contra hyR
  have hcover : S ⊆ U ∪ V := by
    intro x hx
    by_cases hxR : x ∈ R
    · exact Or.inl (hU x hx hxR)
    · exact Or.inr (hV x hx hxR)
  obtain ⟨x, hxS, hxU, hxV⟩ := hS U V isOpen_interior isOpen_interior hcover
    ⟨z, hz, hU z hz hzR⟩ ⟨y, hy, hV y hy hyR⟩
  have hxR := (interior_subset hxU).resolve_right (notMem_compl_iff.mpr hxS)
  have hxnR := (interior_subset hxV).resolve_right (notMem_compl_iff.mpr hxS)
  exact hxnR hxR
end ARC
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {A : ArcRequest X}

def orbit (z : St A) : Set (St A) := {x | ∃ ms : List (ChartMove A), composite ms z = x}

theorem orbit_local (hm : MoveTarget U) (z x : St A) (hx : x ∈ exterior A) :
    ∃ V : Set (St A), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, (x ∈ orbit z ↔ y ∈ orbit z) := by
  obtain ⟨V,hV,hxV,hVO,hmove⟩ := hm A x hx
  refine ⟨V,hV,hxV,?_⟩
  intro y hy
  obtain ⟨m,hmxy⟩ := hmove y hy
  constructor
  · rintro ⟨ms,hms⟩
    refine ⟨ms++[m],?_⟩
    rw [composite_append_apply, hms]
    exact hmxy
  · rintro ⟨ms,hms⟩
    refine ⟨ms++[m.symm],?_⟩
    rw [composite_append_apply, hms]
    change m.homeo.symm y = x
    rw [← hmxy, m.homeo.symm_apply_apply]

theorem orbit_joined (hm : MoveTarget U) (z x : St A)
    (hjoin : JoinedIn (exterior A) z x) : x ∈ orbit z := by
  obtain ⟨γ,hγ⟩ := hjoin
  have hγO : range γ ⊆ exterior A := by rintro _ ⟨t,rfl⟩; exact hγ t
  have hseed : z ∈ orbit z := ⟨[],rfl⟩
  have hsub : range γ ⊆ orbit z := by
    apply ARC.propagate_open (isPreconnected_range γ.continuous) _
      (show z ∈ range γ from ⟨0,γ.source⟩) hseed
    intro y hy
    obtain ⟨V,hV,hyV,hloc⟩ := orbit_local hm z y (hγO hy)
    exact ⟨V,hV,hyV,fun w hw _ => hloc w hw⟩
  exact hsub ⟨1,γ.target⟩

/-- All orbit propagation is proved; the remaining reach input is exactly the
collar half-ball comparison with the actual request path. -/
theorem reachTarget_of_joinedTips (hj : JoinedTipsTarget U) : ReachTarget U := by
  intro hm X N A B C
  exact orbit_joined hm B.tip (C.axis (3*C.ε)) (hj N A B C)
end Poincare4D.H1.Handle.H1I2.ARCTransport
