import NativeBoundarySourceControlMain
import NativeBoundaryDataResident

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ActualNativeBoundarySourceControl
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation ActualNativeBoundaryDataAssembly

/-- All of the old generic contract follows by choosing the whole source. -/
theorem original_native_boundary_data_contract : nativeBoundaryDataAssemblyTarget := by
  intro X M _ _ _ S g b hbtarget Um Us hUm hUs hKm hKs F d hzero hpre hclean
    Jb hJb hIJb hmoving
  obtain ⟨D,hd,hpatch,hrange,_hP,hmove⟩ := nativeBoundarySourceControlTarget_holds
    S g b hbtarget Um Us hUm hUs hKm hKs F d hzero hpre hclean
      Jb hJb hIJb hmoving univ isOpen_univ (by intro t ht; trivial)
  exact ⟨D,hd,hpatch,hrange,hmove⟩

/-- An actual standard model with a proper bounded source neighborhood.
No chart-wide source or already successful patch is supplied. -/
theorem standard_source_control_resident :
    ∃ D : BoundaryData stationaryModel standardMoving,
      (∀ z : Base D.η, D.disk z = (z.val,0)) ∧
      (∀ y, D.patch y = (⟨y.val 0,y.val 2⟩ : Plane)) ∧
      range D.patch ⊆ ball (0 : Plane) 2 := by
  have hclean (z : Plane) (hz : ‖z‖ < 1) (_hi : 0 < z.im) :
      standardDisk z ∉ stationaryModel := by
    intro h
    have hs : Complex.normSq z = 1 := h.1
    have hn := norm_nonneg z
    have he := Complex.sq_norm z
    nlinarith
  have haxis (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      (OpenPartialHomeomorph.refl Plane).symm (t : Plane) ∈ ball (0 : Plane) 2 := by
    change (t : Plane) ∈ ball (0 : Plane) 2
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_le_of_lt (abs_le.mpr ht) (by norm_num)
  obtain ⟨D,hd,hpatch,_hsource,hP,_hmove⟩ := nativeBoundarySourceControlTarget_holds
    stationaryModel standardMoving (OpenPartialHomeomorph.refl Plane)
    (by intro t ht; trivial) univ univ isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) standardBand standardDisk
    (by intro z hz; rfl) (by intro p; rfl) hclean univ isOpen_univ
    (subset_univ _) (by intro t u ht hp hc; rfl)
    (ball (0 : Plane) 2) isOpen_ball haxis
  exact ⟨D,hd,hpatch,hP⟩

end Poincare4D.ActualNativeBoundarySourceControl

#print axioms Poincare4D.ActualNativeBoundarySourceControl.original_native_boundary_data_contract
#print axioms Poincare4D.ActualNativeBoundarySourceControl.standard_source_control_resident
