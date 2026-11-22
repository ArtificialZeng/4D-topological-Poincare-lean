import B2CHalfBirthCritical
import B2CHalfBirthAdmissible
import B2CBandedPhysicalSeedHeight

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

private theorem side_bound :
    closure sideOpen ⊆ ⋃ i : Fin 3, (fun x => read x i) ⁻¹' (Iic (-3/4) ∪ Ici (3/4)) := by
  apply closure_minimal
  · exact iUnion_mono (fun _ => preimage_mono (union_subset_union Iio_subset_Iic_self Ioi_subset_Ici_self))
  · exact isClosed_iUnion_of_finite (fun i =>
      (isClosed_Iic.union isClosed_Ici).preimage (read_continuous i))

theorem small_read_room {x : HW} (hx : readBirth x ∈ ball (0:E5) ρ) :
    x ∈ originalCancellationRoom boundaryData := by
  have h0 := abs_lt.mp (readBirth_small x hx 0)
  rw [readBirth_zero] at h0
  have hi (i : Fin 3) : read x i ∈ Ioo (-3/4) (3/4) := by
    have hj := abs_lt.mp (readBirth_small x hx i.succ.succ)
    rw [readBirth_read] at hj
    exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  refine ⟨interior_of_strict_box ⟨by linarith [h0.1],by linarith [h0.2]⟩
    (fun i => ⟨by linarith [(hi i).1],by linarith [(hi i).2]⟩),?_⟩
  intro hn
  change x ∈ closure (lowOpen ∪ highOpen ∪ sideOpen) at hn
  rw [closure_union,closure_union] at hn
  rcases hn with (hl | hh) | hs
  · have hv : baseHeight x ≤ 1/8 := low_height_bound hl
    linarith [h0.1]
  · have hv : 7/8 ≤ baseHeight x := high_height_bound hh
    linarith [h0.2]
  · obtain ⟨i,hi'⟩ := mem_iUnion.mp (side_bound hs)
    exact hi'.elim (fun h => (hi i).1.not_ge h) (fun h => (hi i).2.not_ge h)

private theorem minimum_small (L : Template) :
    readBirth (minimum L) ∈ ball (0:E5) ρ := by
  rw [read_minimum]
  exact L.inside (axis_mem_supported_height L ⟨by linarith [L.positive],le_rfl⟩)

theorem minimum_carrier (L : Template) : minimum L ∈ carrier :=
  interior_subset (small_read_room (minimum_small L)).1

private theorem support_compact (L : Template) : IsCompact (readBirth ⁻¹' L.K) := by
  let C : Set E5 := {y | y 0+y 1 ∈ Icc (0:ℝ) 1}
  have hc : IsClosed C := isClosed_Icc.preimage ((continuous_apply 0).add (continuous_apply 1))
  have he : readBirth ⁻¹' L.K = writeBirth '' (L.K ∩ C) := by
    ext x
    constructor
    · intro hx
      have ht : readBirth x ∈ C := by
        change readBirth x 0 + readBirth x 1 ∈ Icc (0:ℝ) 1
        rw [readBirth_zero,readBirth_one,show baseHeight x - 1/2 + ((x.val.2 : ℝ) - (baseHeight x - 1/2)) = x.val.2 by ring]
        exact x.val.2.property
      exact ⟨readBirth x,⟨hx,ht⟩,writeBirth_readBirth x⟩
    · rintro ⟨y,hy,rfl⟩
      change readBirth (writeBirth y) ∈ L.K
      rw [readBirth_writeBirth y hy.2]
      exact hy.1
  rw [he]
  exact (L.compact.inter_right hc).image writeBirth_continuous

theorem half_height_small (L : Template) {x : HW} (hx : readBirth x ∈ ball (0:E5) ρ) :
    halfHeight L x ∈ Ioo (1/4:ℝ) (3/4) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (half_birth_height_bound L (by norm_num) (by norm_num) hx)
  unfold halfHeight
  exact ⟨by linarith,by linarith⟩

private theorem half_height_eq_off (L : Template) {x : HW} (hx : readBirth x ∉ L.K) :
    halfHeight L x = baseHeight x := by
  unfold halfHeight
  rw [L.outside hx]
  change readBirth x 0 + 1/2 = baseHeight x
  rw [readBirth_zero]
  ring

def halfSeedHeight (L : Template) : StandaloneR3b.B2CBandedPhysicalSeedHeight admissible where
  f := halfHeight L
  smooth := halfHeight_smooth L
  range := by
    intro x hx
    by_cases h : readBirth x ∈ L.K
    · have hh := half_height_small L (L.inside h)
      exact ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans hh.1.le,hh.2.le.trans (by norm_num)⟩
    · exact (half_height_eq_off L h).symm ▸ hx.1
  K := readBirth ⁻¹' L.K
  compact := support_compact L
  clear := fun _ hx => small_read_room (L.inside hx)
  critical_physical := by
    intro x hx hc
    obtain rfl := (halfHeight_critical L x).mp hc
    exact physicalInterior_native (halfChart.map_source (min_in_chart L))
  eq_off := fun _ hx => half_height_eq_off L hx
  descent_off := fun x _ _ => (ref_rate x).trans_lt (by norm_num)
  finite := by
    apply (finite_singleton (minimum L)).subset
    exact fun x hx => (halfHeight_critical L x).mp hx.2
  critical_in := by
    intro x hx hc
    obtain rfl := (halfHeight_critical L x).mp hc
    change readBirth (minimum L) ∈ L.K
    rw [read_minimum]
    exact axis_mem_supported_height L ⟨by linarith [L.positive],le_rfl⟩
  nondegenerate := by
    intro x hx hc
    obtain rfl := (halfHeight_critical L x).mp hc
    exact (half_minimum_index L).1
  middle := by
    intro x hx hc
    obtain rfl := (halfHeight_critical L x).mp hc
    have hp := half_height_small L (minimum_small L)
    change halfHeight L (minimum L) ∈ Ioo (1/8:ℝ) (1-1/8)
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

end Poincare4D.B2S.HalfBirth
