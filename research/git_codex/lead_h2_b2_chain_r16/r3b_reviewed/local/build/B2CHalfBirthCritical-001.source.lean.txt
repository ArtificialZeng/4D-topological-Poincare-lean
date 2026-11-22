import B2CHalfBirthDeriv
import B2CHalfBirthChart
import B2CHalfBirthBounds

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts ZeroOne
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "ρ" => (1/64 : ℝ)
local notation "Template" => ZeroOne.LiteralSupportedHeight (ball (0:E5) ρ)

def halfHeight (L : Template) (x : HW) : ℝ := L.h (readBirth x) + 1/2

theorem halfHeight_smooth (L : Template) : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (halfHeight L) :=
  (L.smooth.contMDiff.comp readBirth_smooth).add contMDiff_const

def minimum (L : Template) : HW := writeBirth (axis L.r)

theorem radius_lt (L : Template) : L.r < ρ := by
  have hl := L.inside (axis_mem_supported_height L ⟨by linarith [L.positive],le_rfl⟩)
  have h := norm_le_pi_norm (axis L.r) (0 : Fin 5)
  rw [mem_ball,dist_zero_right] at hl
  change ‖(if (0:Fin 5) = 0 then L.r else 0)‖ ≤ ‖axis L.r‖ at h
  simpa [Real.norm_eq_abs,abs_of_pos L.positive] using h.trans_lt hl

theorem min_in_chart (L : Template) : axis L.r ∈ coordDomain := by
  change axis L.r 0 + axis L.r 1 ∈ Ioo (0:ℝ) 1
  simp only [axis,if_pos rfl,show (1 : Fin 5) ≠ 0 by decide,if_false,add_zero]
  exact ⟨L.positive,(radius_lt L).trans (by norm_num)⟩

theorem read_minimum (L : Template) : readBirth (minimum L) = axis L.r :=
  halfChart.left_inv (min_in_chart L)

private theorem negative_axis_impossible (L : Template) (x : HW) :
    readBirth x ≠ axis (-L.r) := by
  intro h
  have h0 := congrFun h (0 : Fin 5)
  have h1 := congrFun h (1 : Fin 5)
  have ha₀ : axis (-L.r) 0 = -L.r := by simp [axis]
  have ha₁ : axis (-L.r) 1 = 0 := by simp [axis]
  simp only [readBirth_zero, ha₀] at h0
  simp only [readBirth_one, ha₁] at h1
  linarith [x.val.2.property.1,L.positive]

theorem halfHeight_critical (L : Template) (x : HW) :
    IsCriticalPointAt nativeModel (halfHeight L) x ↔ x = minimum L := by
  unfold halfHeight
  rw [half_critical_iff L.smooth,L.critical_exact]
  constructor
  · rintro (h | h)
    · exact (writeBirth_readBirth x).symm.trans (congrArg writeBirth h)
    · exact (negative_axis_impossible L x h).elim
  · intro h
    subst x
    exact Or.inl (read_minimum L)

theorem half_minimum_index (L : Template) :
    IsNondegenerateCriticalPointAt nativeModel (halfHeight L) (minimum L) ∧
      morseIndex nativeModel (halfHeight L) (minimum L) = 0 := by
  have hc := (halfHeight_critical L (minimum L)).mpr rfl
  have ht := (nativeBirthChart_critical_data halfChart (halfHeight_smooth L) (min_in_chart L)).2 hc
  have hEq : (halfHeight L ∘ halfChart) =ᶠ[𝓝 (axis L.r)] (fun y => L.h y+ (1/2:ℝ)) := by
    filter_upwards [halfChart.open_source.mem_nhds (min_in_chart L)] with y hy
    change L.h (readBirth (halfChart y))+1/2 = L.h y+1/2
    rw [show readBirth (halfChart y) = y from halfChart.left_inv hy]
  have hp : fderiv ℝ L.h (axis L.r) = 0 := (L.critical_exact _).mpr (Or.inl rfl)
  refine ⟨ht.1.mpr ?_,ht.2.trans ?_⟩
  · exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds hEq).mpr
      ((DistinctValues.isNondegenerateCriticalPointAt_add_const_iff L.smooth.contMDiff (1/2) _).mpr
        (L.nondegenerate hp))
  · exact (MonotoneShift.morseIndex_congr_nhds hEq).trans
      ((DistinctValues.morseIndex_add_const L.h (1/2) _).trans L.index_zero)

theorem readBirth_small (x : HW) (hx : readBirth x ∈ ball (0:E5) ρ) (i : Fin 5) :
    |readBirth x i| < ρ := by
  have h : ‖readBirth x‖ < ρ := by simpa only [mem_ball,dist_zero_right] using hx
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (readBirth x) i).trans_lt h

end Poincare4D.B2S.HalfBirth
