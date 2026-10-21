import ActualSlabBottomLowerSmooth
import ActualSlabBottomUpperSmooth
import ActualSlabTopLowerSmooth
import ActualSlabTopUpperSmooth
import ActualInteriorSlabLowerSmooth
import ActualInteriorSlabUpperSmooth

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Every point of the WHOLE original closed slab has a smooth marked
corner chart. The endpoint cases use only the original three-stratum
endpoint regularity; strict-window boundary critical points use ordinary
native charts. No physical side is deleted and no whole-window
noncriticality or side product is assumed. -/
theorem exists_actual_slab_smooth_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (x : Slab R n m) : Nonempty (MarkedSlabCornerChart R n m x) := by
  by_cases ha : R.function x.val=R.inputs.level n
  · by_cases hbot : (x.val.val.2:ℝ)=0
    · obtain ⟨p,hp⟩ := (native_mem_bottom_iff U x.val).mpr hbot
      have hcut : R.bottom_function p=R.inputs.level n := by
        rw [← R.bottom_baseline,hp]; exact ha
      obtain ⟨C,_,_⟩ := exists_actual_bottom_lower_smooth_corner R n m hab p hcut
      have he : (⟨bottom (U:Set P) p,by
          change R.function (bottom (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
          rw [R.bottom_baseline,hcut]; exact ⟨le_rfl,hab.le⟩⟩ : Slab R n m)=x := Subtype.ext hp
      exact ⟨he ▸ C⟩
    · by_cases htop : (x.val.val.2:ℝ)=1
      · obtain ⟨p,hp⟩ := (actual_mem_top_iff x.val).mpr htop
        have hcut : R.top_function p=R.inputs.level n := by
          rw [← R.top_baseline,hp]; exact ha
        obtain ⟨C,_,_⟩ := exists_actual_top_lower_smooth_corner R n m hab p hcut
        have he : (⟨top (U:Set P) p,by
            change R.function (top (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
            rw [R.top_baseline,hcut]; exact ⟨le_rfl,hab.le⟩⟩ : Slab R n m)=x := Subtype.ext hp
        exact ⟨he ▸ C⟩
      · exact exists_actual_interior_lower_smooth_corner R n m hab x ha
          ⟨lt_of_le_of_ne x.val.val.2.property.1 (Ne.symm hbot),
            lt_of_le_of_ne x.val.val.2.property.2 htop⟩
  · by_cases hb : R.function x.val=R.inputs.level m
    · by_cases hbot : (x.val.val.2:ℝ)=0
      · obtain ⟨p,hp⟩ := (native_mem_bottom_iff U x.val).mpr hbot
        have hcut : R.bottom_function p=R.inputs.level m := by
          rw [← R.bottom_baseline,hp]; exact hb
        obtain ⟨C,_,_⟩ := exists_actual_bottom_upper_smooth_corner R n m hab p hcut
        have he : (⟨bottom (U:Set P) p,by
            change R.function (bottom (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
            rw [R.bottom_baseline,hcut]; exact ⟨hab.le,le_rfl⟩⟩ : Slab R n m)=x := Subtype.ext hp
        exact ⟨he ▸ C⟩
      · by_cases htop : (x.val.val.2:ℝ)=1
        · obtain ⟨p,hp⟩ := (actual_mem_top_iff x.val).mpr htop
          have hcut : R.top_function p=R.inputs.level m := by
            rw [← R.top_baseline,hp]; exact hb
          obtain ⟨C,_,_⟩ := exists_actual_top_upper_smooth_corner R n m hab p hcut
          have he : (⟨top (U:Set P) p,by
              change R.function (top (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
              rw [R.top_baseline,hcut]; exact ⟨hab.le,le_rfl⟩⟩ : Slab R n m)=x := Subtype.ext hp
          exact ⟨he ▸ C⟩
        · exact exists_actual_interior_upper_smooth_corner R n m hab x hb
            ⟨lt_of_le_of_ne x.val.val.2.property.1 (Ne.symm hbot),
              lt_of_le_of_ne x.val.val.2.property.2 htop⟩
    · exact exists_actual_strict_window_smooth_corner R n m x
        ⟨lt_of_le_of_ne x.property.1 (Ne.symm ha),lt_of_le_of_ne x.property.2 hb⟩

end Poincare4D.ActualCompactSlabCorners
