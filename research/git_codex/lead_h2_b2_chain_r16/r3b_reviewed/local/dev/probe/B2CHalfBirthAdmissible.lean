import B2CHalfBirthLine
import B2CPhysicalEndGermR3b

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ HW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ HW
  infer_instance

def lowOpen : Set HW := baseHeight ⁻¹' Iio (1/8)
def highOpen : Set HW := baseHeight ⁻¹' Ioi (7/8)
def sideOpen : Set HW := ⋃ i : Fin 3, (fun x => read x i) ⁻¹' (Iio (-3/4) ∪ Ioi (3/4))

theorem lowOpen_open : IsOpen lowOpen := isOpen_Iio.preimage baseHeight_smooth.continuous
theorem highOpen_open : IsOpen highOpen := isOpen_Ioi.preimage baseHeight_smooth.continuous
theorem sideOpen_open : IsOpen sideOpen :=
  isOpen_iUnion (fun i => (isOpen_Iio.union isOpen_Ioi).preimage (read_continuous i))

def boundaryData : BoundaryData triad where
  base := baseHeight
  smooth := baseHeight_smooth
  N := lowOpen ∪ highOpen ∪ sideOpen
  open_N := (lowOpen_open.union highOpen_open).union sideOpen_open
  faces_in := by
    rintro x (h | h)
    · exact Or.inl (Or.inl (by change baseHeight x < 1/8; rw [(show baseHeight x = 0 from h.2)]; norm_num))
    · exact Or.inl (Or.inr (by change 7/8 < baseHeight x; rw [(show baseHeight x = 1 from h.2)]; norm_num))
  lower := fun _ hx => hx.2
  upper := fun _ hx => hx.2
  side := fun x => False.elim x.property
  regular := fun x _ => baseHeight_regular x
  range := fun _ hx => hx.1
  Vref := ref
  Vref_smooth := ref_smooth
  Vref_negative := fun x _ => (ref_rate x).trans_lt (by norm_num)
  side_tangent := fun _ hx => hx.1.elim

theorem interior_of_strict_box {x : HW} (h : baseHeight x ∈ Ioo 0 1)
    (hR : ∀ i : Fin 3, read x i ∈ Ioo (-1) 1) : x ∈ interior carrier := by
  let G := baseHeight ⁻¹' Ioo (0 : ℝ) 1 ∩ ⋂ i : Fin 3, (fun y => read y i) ⁻¹' Ioo (-1) 1
  have hG : IsOpen G := (isOpen_Ioo.preimage baseHeight_smooth.continuous).inter
    (isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (read_continuous i)))
  have hsub : G ⊆ carrier := fun _ hy => ⟨Ioo_subset_Icc_self hy.1,
    fun i => Ioo_subset_Icc_self (mem_iInter.mp hy.2 i)⟩
  have hx : x ∈ G := ⟨h,mem_iInter.mpr hR⟩
  exact (interior_maximal hsub hG) hx

theorem frontier_in_N : frontier triad.carrier ⊆ boundaryData.N := by
  intro x hx
  by_contra hn
  have h1 : ¬ baseHeight x < 1/8 := fun h => hn (Or.inl (Or.inl h))
  have h2 : ¬ 7/8 < baseHeight x := fun h => hn (Or.inl (Or.inr h))
  have hread (i : Fin 3) : read x i ∈ Ioo (-1) 1 := by
    have hl : ¬ read x i < -3/4 := fun h => hn (Or.inr (mem_iUnion.mpr ⟨i,Or.inl h⟩))
    have hh : ¬ 3/4 < read x i := fun h => hn (Or.inr (mem_iUnion.mpr ⟨i,Or.inr h⟩))
    exact ⟨lt_of_lt_of_le (by norm_num) (le_of_not_gt hl),
      lt_of_le_of_lt (le_of_not_gt hh) (by norm_num)⟩
  exact hx.2 (interior_of_strict_box
    ⟨lt_of_lt_of_le (by norm_num) (le_of_not_gt h1),lt_of_le_of_lt (le_of_not_gt h2) (by norm_num)⟩ hread)

theorem low_height_bound : closure lowOpen ⊆ baseHeight ⁻¹' Iic (1/8) :=
  closure_minimal (preimage_mono Iio_subset_Iic_self)
    (isClosed_Iic.preimage baseHeight_smooth.continuous)

theorem high_height_bound : closure highOpen ⊆ baseHeight ⁻¹' Ici (7/8) :=
  closure_minimal (preimage_mono Ioi_subset_Ici_self)
    (isClosed_Ici.preimage baseHeight_smooth.continuous)

theorem side_closure_ride (a : ℝ) {x : HW} (hx : x ∈ closure sideOpen) :
    ride a x ∈ closure sideOpen := by
  have hc : Continuous (ride a) := ride_continuous.comp (continuous_const.prodMk continuous_id)
  have hm : MapsTo (ride a) sideOpen sideOpen := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,hi⟩
  exact (hm.closure hc) hx

def originAt (s : ℝ) : HW := lift (writeBase s 0,0)

def admissible : StandaloneR3b.AdmissibleInputR3 boundaryData where
  toAdmissibleInput := {
    lower_nonempty := ⟨originAt 0,⟨⟨by change (0 : ℝ) ∈ Icc 0 1; exact ⟨le_rfl, zero_le_one⟩,
      fun i => by change (0 : ℝ) ∈ Icc (-1) 1; constructor <;> norm_num⟩,rfl⟩⟩
    upper_nonempty := ⟨originAt 1,⟨⟨by change (1 : ℝ) ∈ Icc 0 1; exact ⟨zero_le_one, le_rfl⟩,
      fun i => by change (0 : ℝ) ∈ Icc (-1) 1; constructor <;> norm_num⟩,rfl⟩⟩
    frontier_descent := fun x _ => (ref_rate x).trans_lt (by norm_num)
    closed_collar_descent := fun x _ => (ref_rate x).trans_lt (by norm_num) }
  frontier_in := frontier_in_N
  δ := 1/8
  δ_pos := by norm_num
  δ_lt_half := by norm_num
  low := closure lowOpen ∩ carrier
  high := closure highOpen ∩ carrier
  side := closure sideOpen ∩ carrier
  partition := by
    change closure (lowOpen ∪ highOpen ∪ sideOpen) ∩ carrier = _
    rw [closure_union,closure_union,union_inter_distrib_right,union_inter_distrib_right]
  low_height := fun _ hx => low_height_bound hx.1
  high_height := by
    intro x hx
    change 1-(1/8:ℝ) ≤ baseHeight x
    have h : 7/8 ≤ baseHeight x := high_height_bound hx.1
    linarith
  low_fiber := by
    intro x hx
    have h0 : 0 ≤ baseHeight x := hx.2.1.1
    have h1 : baseHeight x ≤ 1/8 := low_height_bound hx.1
    refine ⟨baseHeight x,h0,line x,line_zero x,?_,?_,(line_integral x).isMIntegralCurveOn _⟩
    · exact ⟨ride_carrier hx.2 (by rw [sub_self]; exact ⟨le_rfl,zero_le_one⟩),
        by change baseHeight (line x (baseHeight x)) = 0; rw [line_height,sub_self]⟩
    · intro t ht
      by_cases hz : t = 0
      · simpa only [hz,line_zero]
      refine ⟨subset_closure ?_,ride_carrier hx.2 ⟨sub_nonneg.mpr ht.2,by linarith [ht.1,h1]⟩⟩
      change baseHeight (line x t) < 1/8
      rw [line_height]
      exact (sub_lt_self _ (lt_of_le_of_ne ht.1 (Ne.symm hz))).trans_le h1
  high_fiber := by
    intro x hx
    have h0 : 7/8 ≤ baseHeight x := high_height_bound hx.1
    have h1 : baseHeight x ≤ 1 := hx.2.1.2
    let T := baseHeight x-1
    refine ⟨T,sub_nonpos.mpr h1,line x,line_zero x,?_,?_,(line_integral x).isMIntegralCurveOn _⟩
    · exact ⟨ride_carrier hx.2 (by dsimp [T]; rw [sub_sub_cancel]; exact ⟨zero_le_one,le_rfl⟩),
        by change baseHeight (line x T) = 1; rw [line_height]; dsimp [T]; ring⟩
    · intro t ht
      by_cases hz : t = 0
      · simpa only [hz,line_zero]
      refine ⟨subset_closure ?_,ride_carrier hx.2 ⟨by linarith [ht.2,h0],sub_le_comm.mp ht.1⟩⟩
      change 7/8 < baseHeight (line x t)
      rw [line_height]
      have ht0 : t < 0 := lt_of_le_of_ne ht.2 hz
      linarith
  side_fiber := by
    intro x hx
    refine ⟨line x,line_zero x,?_,(line_integral x).isMIntegralCurveOn _,fun t _ => line_height x t⟩
    intro t ht
    exact ⟨side_closure_ride _ hx.1,ride_carrier hx.2 ⟨sub_nonneg.mpr ht.2,sub_le_comm.mp ht.1⟩⟩
  side_unit := fun x _ => ref_rate x

theorem exists_unmarked_active_physical_point :
    ∃ x ∈ triad.carrier, x ∈ range (bottom (cap : Set Base)) ∧
      boundaryData.base x ∈ Ioo admissible.δ (1-admissible.δ) ∧ x ∉ boundaryData.N := by
  let x := originAt (1/2)
  have hC : x ∈ carrier := by
    refine ⟨?_,fun i => ?_⟩
    · change (1/2:ℝ) ∈ Icc 0 1
      constructor <;> norm_num
    · change (0:ℝ) ∈ Icc (-1) 1
      constructor <;> norm_num
  have hm : boundaryData.base x ∈ Ioo admissible.δ (1-admissible.δ) := by
    change (1/2:ℝ) ∈ Ioo (1/8) (1-1/8)
    constructor <;> norm_num
  refine ⟨x,hC,⟨writeBase (1/2) 0,Subtype.ext rfl⟩,hm,?_⟩
  rintro ((hl | hh) | hs)
  · change (1/2:ℝ) < 1/8 at hl
    norm_num at hl
  · change (7/8:ℝ) < 1/2 at hh
    norm_num at hh
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    change (0:ℝ) ∈ Iio (-3/4) ∪ Ioi (3/4) at hi
    norm_num at hi

theorem admissible_does_not_mark_physical_end :
    ¬ StandaloneR3b.B2CPhysicalEndGermSupplyR3b admissible := by
  intro H
  obtain ⟨x,hx,he,_,hn⟩ := exists_unmarked_active_physical_point
  exact hn (H.marked ⟨Or.inl he,hx⟩)

end Poincare4D.B2S.HalfBirth
