import FreeFaceParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualHalfhandleFreeFaceCharts
open NativeArcNormalLift NativeSmoothEndCollar ActualFootCornerStraightening
  ActualActiveSlotCoordinates ActualFootCornerPullback

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def throughNative (θ : OpenPartialHomeomorph ArcEndParameters Y)
    (χ : OpenPartialHomeomorph ArcEndParameters X) : OpenPartialHomeomorph Y X := θ.symm.trans χ

theorem throughNative_at (θ : OpenPartialHomeomorph ArcEndParameters Y)
    (χ : OpenPartialHomeomorph ArcEndParameters X) (z : ArcEndParameters)
    (hθ : z∈θ.source) (hχ : z∈χ.source) : χ z∈(throughNative θ χ).target := by
  have hs : θ z∈(throughNative θ χ).source := by
    refine ⟨θ.map_source hθ,?_⟩
    change θ.symm (θ z)∈χ.source
    rw [θ.left_inv hθ]
    exact hχ
  have he : throughNative θ χ (θ z)=χ z := by
    change χ (θ.symm (θ z))=χ z
    rw [θ.left_inv hθ]
  rw [←he]
  exact (throughNative θ χ).map_source hs

theorem throughNative_membership (θ : OpenPartialHomeomorph ArcEndParameters Y)
    (χ : OpenPartialHomeomorph ArcEndParameters X) (K : Set X) (Q : Y→Prop)
    (hparam : ∀z∈θ.source,χ z∈K ↔ Q (θ z)) :
    ∀y∈(throughNative θ χ).source,throughNative θ χ y∈K ↔ Q y := by
  intro y hy
  have he := hparam (θ.symm y) (θ.map_target hy.1)
  rw [θ.right_inv hy.1] at he
  exact he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H X]
  {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A K : Set X} {r : ℝ}

theorem exists_free_interior_halfspace_chart (hr : 0<r) (hA : IsClosed A)
    (hwhole : ∀z∈old.source,old z∈K ↔
      z.1.1∈Icc (0:ℝ) 1 ∧ ‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2)
    (z₀ : ArcEndParameters) (hz₀ : z₀∈(freeNativeChart old A hA).source)
    (hbox : ‖z₀.1.2‖≤r ∧ (z₀.2:ℝ)≤1/2)
    (hactive : (ActiveFoot.active r z₀).Nonempty)
    (hclock : 0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) :
    letI : Nonempty (Active r z₀) := ⟨⟨hactive.choose,hactive.choose_spec⟩⟩
    ∃φ : OpenPartialHomeomorph (FreeFaceParameters r z₀) X,
      old z₀∈φ.target ∧ ∀y∈φ.source,
        (φ y∈K ↔ y.2.1 (reference r z₀)≤0) ∧ φ y∉A := by
  let : Nonempty (Active r z₀) := ⟨⟨hactive.choose,hactive.choose_spec⟩⟩
  let χ := freeNativeChart old A hA
  let V := χ.source ∩ ActiveFoot.inactiveNeighborhood r z₀
  have hV : IsOpen V := χ.open_source.inter (ActiveFoot.isOpen_inactiveNeighborhood r z₀)
  let θ := (interiorFreeParameters r hr z₀).restrOpen V hV
  have hθ₀ : z₀∈θ.source := ⟨(interiorFreeParameters_source r hr z₀ z₀).mpr hclock,
    hz₀,ActiveFoot.mem_inactiveNeighborhood r hr.le z₀ hbox⟩
  have hparam : ∀z∈θ.source,χ z∈K ↔ (θ z).2.1 (reference r z₀)≤0 := by
    intro z hz
    exact ((hwhole z hz.2.1.1.1).trans
      (and_iff_right ⟨hz.2.1.2.1.le,hz.2.1.2.2.le⟩)).trans
      ((ActiveFoot.local_box_iff_active r hr.le z₀ z hz.2.2).trans
        (interiorFreeParameters_halfspace r hr z₀ z).symm)
  refine ⟨throughNative θ χ,throughNative_at θ χ z₀ hθ₀ hz₀,?_⟩
  intro y hy
  exact ⟨throughNative_membership θ χ K (fun y=>y.2.1 (reference r z₀)≤0) hparam y hy,
    (hy.2.1.2 : χ (θ.symm y)∉A)⟩

theorem exists_free_zero_corner_chart (hr : 0<r) (hA : IsClosed A)
    (hwhole : ∀z∈old.source,old z∈K ↔
      z.1.1∈Icc (0:ℝ) 1 ∧ ‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2)
    (z₀ : ArcEndParameters) (hz₀ : z₀∈(freeNativeChart old A hA).source)
    (hbox : ‖z₀.1.2‖≤r ∧ (z₀.2:ℝ)≤1/2)
    (hactive : (ActiveFoot.active r z₀).Nonempty) (hzero : z₀.2=0) :
    letI : Nonempty (Active r z₀) := ⟨⟨hactive.choose,hactive.choose_spec⟩⟩
    let hroof := ActiveFoot.physical_zero_roof_inactive r z₀ hzero
    ∃φ : OpenPartialHomeomorph (BoundaryFreeFaceParameters r z₀ hroof) X,
      old z₀∈φ.target ∧ ∀y∈φ.source,
        (φ y∈K ↔ y.val.2.1 (reference r z₀)≤0) ∧ φ y∉A ∧
        ((old.symm (φ y)).2=0 ↔ y.val.2.2 (inactiveClock r z₀ hroof)=0) := by
  let : Nonempty (Active r z₀) := ⟨⟨hactive.choose,hactive.choose_spec⟩⟩
  let hroof := ActiveFoot.physical_zero_roof_inactive r z₀ hzero
  let χ := freeNativeChart old A hA
  let V := χ.source ∩ ActiveFoot.inactiveNeighborhood r z₀
  have hV : IsOpen V := χ.open_source.inter (ActiveFoot.isOpen_inactiveNeighborhood r z₀)
  let θ := (boundaryFreeParameters r hr z₀ hroof).restrOpen V hV
  have hclock : (z₀.2:ℝ)<1 := by rw [hzero]; norm_num
  have hθ₀ : z₀∈θ.source := ⟨(boundaryFreeParameters_source r hr z₀ hroof z₀).mpr hclock,
    hz₀,ActiveFoot.mem_inactiveNeighborhood r hr.le z₀ hbox⟩
  have hparam : ∀z∈θ.source,χ z∈K ↔ (θ z).val.2.1 (reference r z₀)≤0 := by
    intro z hz
    exact ((hwhole z hz.2.1.1.1).trans
      (and_iff_right ⟨hz.2.1.2.1.le,hz.2.1.2.2.le⟩)).trans
      ((ActiveFoot.local_box_iff_active r hr.le z₀ z hz.2.2).trans
        (boundaryFreeParameters_halfspace r hr z₀ hroof z).symm)
  refine ⟨throughNative θ χ,throughNative_at θ χ z₀ hθ₀ hz₀,?_⟩
  intro y hy
  have hmem := throughNative_membership θ χ K
    (fun y=>y.val.2.1 (reference r z₀)≤0) hparam y hy
  have hn : throughNative θ χ y∉A := hy.2.1.2
  have he := boundaryFreeParameters_zero_iff r hr z₀ hroof (θ.symm y)
  have he' : (θ (θ.symm y)).val.2.2 (inactiveClock r z₀ hroof)=0 ↔ (θ.symm y).2=0 := he
  rw [θ.right_inv hy.1] at he'
  have hi : old.symm (throughNative θ χ y)=θ.symm y := old.left_inv hy.2.1.1
  exact ⟨hmem,hn,by rw [hi]; exact he'.symm⟩

/-- With no normal/roof boundary, the whole image is an actual ambient
neighborhood, even when nativeclock0 is the original physical boundary. -/
theorem exists_free_whole_neighborhood (hA : IsClosed A)
    (hwhole : ∀z∈old.source,old z∈K ↔
      z.1.1∈Icc (0:ℝ) 1 ∧ ‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2)
    (z₀ : ArcEndParameters) (hz₀ : z₀∈(freeNativeChart old A hA).source)
    (hn : ‖z₀.1.2‖<r) (hs : (z₀.2:ℝ)<1/2) :
    ∃φ : OpenPartialHomeomorph ArcEndParameters X,
      old z₀∈φ.target ∧ ∀z∈φ.source,φ z=old z ∧ φ z∈K ∧ φ z∉A := by
  let χ := freeNativeChart old A hA
  let V : Set ArcEndParameters := {z | ‖z.1.2‖<r ∧ (z.2:ℝ)<1/2}
  have hV : IsOpen V := by
    have hn : Continuous (fun z : ArcEndParameters=>‖z.1.2‖) := by fun_prop
    have hs : Continuous (fun z : ArcEndParameters=>(z.2:ℝ)) := by fun_prop
    exact (isOpen_lt hn continuous_const).inter (isOpen_lt hs continuous_const)
  let φ := χ.restrOpen V hV
  refine ⟨φ,φ.map_source ⟨hz₀,hn,hs⟩,?_⟩
  intro z hz
  exact ⟨rfl,(hwhole z hz.1.1.1).mpr
    ⟨⟨hz.1.2.1.le,hz.1.2.2.le⟩,hz.2.1.le,hz.2.2.le⟩,hz.1.1.2⟩

end Poincare4D.ActualHalfhandleFreeFaceCharts
