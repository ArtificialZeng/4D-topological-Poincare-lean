import TriadR5CylinderSide

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.Cylinder
open CompactTriadInterface

theorem intervalFaceChart (x : unitInterval) : ∃ top : Bool,
    ∀ y ∈ (chartAt (EuclideanHalfSpace 1) x).source,
      (y = 0 ↔ top = false ∧ (chartAt (EuclideanHalfSpace 1) x y).val 0 = 0) ∧
      (y = 1 ↔ top = true ∧ (chartAt (EuclideanHalfSpace 1) x y).val 0 = 0) := by
  by_cases hx : (x:ℝ) < 1
  · refine ⟨false,?_⟩
    intro y hy
    have hy' : (y:ℝ) < 1 := by simpa [Icc_chartedSpaceChartAt,hx,IccLeftChart] using hy
    have hn : (chartAt (EuclideanHalfSpace 1) x y).val 0 = (y:ℝ) := by
      simp [Icc_chartedSpaceChartAt,hx,IccLeftChart]
    rw [hn]
    constructor
    · simp only [true_and]
      exact ⟨fun h => by simp [h],fun h => Subtype.ext h⟩
    · simp only [Bool.false_eq_true,false_and,iff_false]
      intro h; rw [h] at hy'; norm_num at hy'
  · refine ⟨true,?_⟩
    intro y hy
    have hy' : (0:ℝ) < y := by simpa [Icc_chartedSpaceChartAt,hx,IccRightChart] using hy
    have hn : (chartAt (EuclideanHalfSpace 1) x y).val 0 = 1-(y:ℝ) := by
      simp [Icc_chartedSpaceChartAt,hx,IccRightChart]
    rw [hn]
    constructor
    · simp only [Bool.true_eq_false,false_and,iff_false]
      intro h; rw [h] at hy'; norm_num at hy'
    · simp only [true_and]
      exact ⟨fun h => by simp [h],fun h => Subtype.ext (by change (y:ℝ) = 1; linarith)⟩

theorem baseChart_normal (p q : P) : (chartAt (EuclideanHalfSpace 4) p q).val 0 =
    (chartAt (EuclideanHalfSpace 1) p.1 q.1).val 0 := rfl

theorem baseChart_source (p q : P) (hq : q ∈ (chartAt (EuclideanHalfSpace 4) p).source) :
    q.1 ∈ (chartAt (EuclideanHalfSpace 1) p.1).source := hq.1.1

theorem face_normal_form (x : X) : ∃ topChart : Bool,
    ∀ y ∈ (chartAt Corner5 x).source,
      (y ∈ (ProductTopology.faces (P := P)).lower ↔ topChart = false ∧
        (chartAt Corner5 x y).2.val 0 = 0) ∧
      (y ∈ (ProductTopology.faces (P := P)).upper ↔ topChart = true ∧
        (chartAt Corner5 x y).2.val 0 = 0) ∧
      (y ∈ side ↔ (chartAt Corner5 x y).1.val 0 = 0) := by
  obtain ⟨b,hb⟩ := intervalFaceChart x.2
  refine ⟨b,?_⟩
  intro y hy
  obtain ⟨hl,hu⟩ := hb y.2 hy.2
  refine ⟨hl,hu,?_⟩
  change (y.1.1 = 0 ∨ y.1.1 = 1) ↔ (chartAt (EuclideanHalfSpace 4) x.1 y.1).val 0 = 0
  rw [baseChart_normal]
  obtain ⟨c,hc⟩ := intervalFaceChart x.1.1
  obtain ⟨hc0,hc1⟩ := hc y.1.1 (baseChart_source _ _ hy.1)
  rw [hc0,hc1]
  cases c <;> simp

end Poincare4D.TriadContractR5.Cylinder
