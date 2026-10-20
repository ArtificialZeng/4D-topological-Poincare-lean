import BoundaryActiveCornerParameters

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootCornerPullback
open NativeArcNormalLift NativeSmoothEndCollar ActualOpenHalfhandleFootPairChart
  ActualFootAdjoiningRegion ActualFootCornerStraightening ActualActiveSlotCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A K : Set X} {r c : ℝ}

/-- Actual clock-INTERIOR topological halfspace chart. The affine coordinates,
finite min/max map and same original B are all really composed. -/
theorem exists_interior_halfspace_chart (hr : 0<r)
    (B : OpenFootPairChart old A r c)
    (hwhole : ∀ z∈B.chart.source,B.chart z∈K ↔ wholeBox r c z)
    (z₀ : ArcEndParameters) (hz₀ : z₀∈B.chart.source)
    (hbox : ‖z₀.1.2‖≤r ∧ (z₀.2:ℝ)≤1/2)
    (hactive : (ActiveFoot.active r z₀).Nonempty)
    (hclock : 0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) :
    ∃ φ : OpenPartialHomeomorph (CornerParameters r z₀) X,
      B.chart z₀∈φ.target ∧
        ∀ y∈φ.source,φ y∈adjoiningUnion A K ↔ y.1.1≤0 := by
  let : Nonempty (Active r z₀) := ⟨⟨hactive.choose,hactive.choose_spec⟩⟩
  let V := B.chart.source ∩ ActiveFoot.inactiveNeighborhood r z₀
  have hV : IsOpen V := B.chart.open_source.inter (ActiveFoot.isOpen_inactiveNeighborhood r z₀)
  let θ := (interiorParameters r hr z₀ c).restrOpen V hV
  have hθ₀ : z₀∈θ.source :=
    ⟨(interiorParameters_source r hr z₀ c z₀).mpr hclock,
      hz₀,ActiveFoot.mem_inactiveNeighborhood r hr.le z₀ hbox⟩
  have hparam : ∀ z∈θ.source,B.chart z∈adjoiningUnion A K ↔ (θ z).1.1≤0 := by
    intro z hz
    exact (actual_union_local_active hr.le B hwhole z₀ z hz.2).trans
      (interiorParameters_halfspace r hr z₀ c z).symm
  exact ⟨throughFoot θ B,(throughFoot_at θ B z₀ hθ₀ hz₀).2.2,
    throughFoot_membership θ B (adjoiningUnion A K) (fun y=>y.1.1≤0) hparam⟩

/-- At original nativeclock0 the target is an explicit halfspace SUBTYPE in
one inactive coordinate, and Aplus contributes the second closed face.
This is a genuine two-face topological corner, not smooth rounding. -/
theorem exists_physical_zero_corner_chart (hr : 0<r)
    (B : OpenFootPairChart old A r c)
    (hwhole : ∀ z∈B.chart.source,B.chart z∈K ↔ wholeBox r c z)
    (z₀ : ArcEndParameters) (hz₀ : z₀∈B.chart.source)
    (hbox : ‖z₀.1.2‖≤r ∧ (z₀.2:ℝ)≤1/2)
    (hactive : (ActiveFoot.active r z₀).Nonempty) (hzero : z₀.2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive r z₀ hzero
    ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters r z₀ hroof) X,
      B.chart z₀∈φ.target ∧
      (∀ y∈φ.source,φ y∈adjoiningUnion A K ↔ y.val.1.1≤0) ∧
      ∀ y∈φ.source,(B.chart.symm (φ y)).2=0 ↔
        y.val.2 (inactiveClock r z₀ hroof)=0 := by
  let hroof := ActiveFoot.physical_zero_roof_inactive r z₀ hzero
  let : Nonempty (Active r z₀) := ⟨⟨hactive.choose,hactive.choose_spec⟩⟩
  let V := B.chart.source ∩ ActiveFoot.inactiveNeighborhood r z₀
  have hV : IsOpen V := B.chart.open_source.inter (ActiveFoot.isOpen_inactiveNeighborhood r z₀)
  let θ := (boundaryParameters r hr z₀ c hroof).restrOpen V hV
  have hclock : (z₀.2:ℝ)<1 := by rw [hzero]; norm_num
  have hθ₀ : z₀∈θ.source :=
    ⟨(boundaryParameters_source r hr z₀ c hroof z₀).mpr hclock,
      hz₀,ActiveFoot.mem_inactiveNeighborhood r hr.le z₀ hbox⟩
  have hparam : ∀ z∈θ.source,B.chart z∈adjoiningUnion A K ↔ (θ z).val.1.1≤0 := by
    intro z hz
    exact (actual_union_local_active hr.le B hwhole z₀ z hz.2).trans
      (boundaryParameters_halfspace r hr z₀ c hroof z).symm
  refine ⟨throughFoot θ B,(throughFoot_at θ B z₀ hθ₀ hz₀).2.2,
    throughFoot_membership θ B (adjoiningUnion A K) (fun y=>y.val.1.1≤0) hparam,?_⟩
  intro y hy
  have he := boundaryParameters_zero_iff r hr z₀ c hroof (θ.symm y)
  have he' : (θ (θ.symm y)).val.2 (inactiveClock r z₀ hroof)=0 ↔ (θ.symm y).2=0 := he
  rw [θ.right_inv hy.1] at he'
  have hB : B.chart.symm (throughFoot θ B y)=θ.symm y := B.chart.left_inv hy.2
  rw [hB]
  exact he'.symm

end Poincare4D.ActualFootCornerPullback
