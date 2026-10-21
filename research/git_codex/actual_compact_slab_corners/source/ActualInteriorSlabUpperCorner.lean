import InteriorHeightOpenCoordinates
import SlabUpperQuarterCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart DifferentialGeometry.Manifold.RegularLevel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- At an actual interior point of the lower regular cut, the pointwise
IFT and a positive free coordinate produce a closed-slab corner chart.
Its unused physical normal is strictly positive on its entire source. -/
theorem exists_actual_interior_upper_slab_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (x₀ : Slab R n m) (hx₀ : R.function x₀.val=R.inputs.level m)
    (hphys : (x₀.val.val.2:ℝ)∈Ioo (0:ℝ) 1) :
    ∃ θ : PartialDiffeomorph nativeModel 𝓘(ℝ,ℝ×Euclidean4)
      (CappedCylinder (U:Set P)) (ℝ×Euclidean4) ∞,
    ∃ C : OpenPartialHomeomorph (Slab R n m) Corner5,
      (∀w∈θ.source,(θ w).1=R.function w) ∧
      (∀w∈θ.source,(w.val.2:ℝ)∈Ioo (0:ℝ) 1) ∧ x₀∈C.source ∧
      (∀w : Slab R n m,w∈C.source ↔ w.val∈θ.source ∧
        0<(splitFour (θ w.val).2).1+1 ∧ R.inputs.level n<R.function w.val) ∧
      (∀w∈C.source,(C w).1.val 0=R.inputs.level m-R.function w.val ∧
        (C w).2.1=(splitFour (θ w.val).2).2 ∧
        (C w).2.2.val 0=(splitFour (θ w.val).2).1+1) ∧
      (∀u∈C.target,(C.symm u).val=θ.symm
        (R.inputs.level m-u.1.val 0,splitFour.symm (u.2.2.val 0-1,u.2.1))) := by
  have hi : nativeModel.IsInteriorPoint x₀.val := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x₀.val).mpr
    change x₀.val∉nativeModel.boundary (CappedCylinder (U:Set P))
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    rintro (hb|ht)
    · have h := (native_mem_bottom_iff U x₀.val).mp hb
      exact hphys.1.ne' h
    · have h := (actual_mem_top_iff x₀.val).mp ht
      exact hphys.2.ne h
  have hr := R.inputs.regular m x₀.val
    (show R.function x₀.val∈Icc (R.inputs.level m) (R.inputs.buffer m) from
      ⟨hx₀.ge,hx₀.le.trans (R.inputs.lower m).le⟩)
  obtain ⟨φ,hφ,hheight,hzero⟩ :=
    exists_actual_interior_height_coordinates R.function R.data.smooth x₀.val hi hr
  let V : Set (CappedCylinder (U:Set P)) := {w | (w.val.2:ℝ)∈Ioo (0:ℝ) 1}
  have hV : IsOpen V := isOpen_Ioo.preimage (by fun_prop)
  let θ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict φ V hV
  have hθ : x₀.val∈θ.source := ⟨hφ,hphys⟩
  have hθh : ∀w∈θ.source,(θ w).1=R.function w := fun w hw => hheight w hw.1
  have hθzero : (θ x₀.val).2=0 := hzero
  let a := R.inputs.level n
  let b := R.inputs.level m
  let T := interiorHeightOpenCoordinates a 1
  let e := θ.toOpenPartialHomeomorph.trans T
  have he (w : CappedCylinder (U:Set P)) : w∈e.source ↔
      w∈θ.source ∧ 0<(splitFour (θ w).2).1+1 := Iff.rfl
  have hread : ∀w∈e.source,(e w).1.1=R.function w-a := by
    intro w hw
    change (θ w).1-a=R.function w-a
    rw [hθh w hw.1]
  have he₀ : x₀.val∈e.source := by
    refine ⟨hθ,?_⟩
    change 0<(splitFour (θ x₀.val).2).1+1
    rw [hθzero,map_zero]
    norm_num
  let L := closedBandRestriction e R.function a b hread x₀.val he₀ x₀.property
  let Q := quarterRightChart (b-a) (sub_pos.mpr hab)
  let C := L.trans Q
  have hL (w : Slab R n m) : w∈L.source ↔ w.val∈e.source :=
    closedBandRestriction_source _ _ _ _ _ _ _ _ w
  have hLv (w : Slab R n m) (hw : w.val∈e.source) : (L w).val=e w.val :=
    closedBandRestriction_apply_val _ _ _ _ _ _ _ _ w hw
  have hsrc (w : Slab R n m) : w∈C.source ↔ w.val∈e.source ∧ a<R.function w.val := by
    change (w∈L.source ∧ L w∈Q.source) ↔ _
    constructor
    · rintro ⟨hw,hq⟩
      have hew := (hL w).mp hw
      have hq' := (quarterRightChart_source (b-a) (sub_pos.mpr hab) (L w)).mp hq
      rw [hLv w hew,hread w.val hew] at hq'
      exact ⟨hew,by linarith⟩
    · rintro ⟨hw,hwb⟩
      refine ⟨(hL w).mpr hw,?_⟩
      apply (quarterRightChart_source (b-a) (sub_pos.mpr hab) (L w)).mpr
      rw [hLv w hw,hread w.val hw]
      linarith
  refine ⟨θ,C,hθh,(fun _ hw => hw.2),?_,?_,?_,?_⟩
  · exact (hsrc x₀).mpr ⟨he₀,hab.trans_eq hx₀.symm⟩
  · intro w
    rw [hsrc,he]
    tauto
  · intro w hw
    have hew := ((hsrc w).mp hw).1
    have hq := quarterRightChart_readout (b-a) (sub_pos.mpr hab) (L w)
    rw [hLv w hew] at hq
    refine ⟨?_,hq.2.1,?_⟩
    · have hh := hread w.val hew
      change (Q (L w)).1.val 0=b-R.function w.val
      linarith [hq.1]
    · exact hq.2.2.trans (max_eq_left hew.2.le)
  · intro u hu
    have hinv := closedBandRestriction_inverse_val e R.function a b hread
      x₀.val he₀ x₀.property (Q.symm u) hu.2
    have hqinv := quarterRightChart_inverse_readout (b-a) (sub_pos.mpr hab) u hu.1
    change (L.symm (Q.symm u)).val=_
    rw [hinv,hqinv]
    change θ.symm (a+(b-a-u.1.val 0),splitFour.symm (u.2.2.val 0-1,u.2.1))=_
    have hh : a+(b-a-u.1.val 0)=b-u.1.val 0 := by ring
    rw [hh]

end Poincare4D.ActualCompactSlabCorners
