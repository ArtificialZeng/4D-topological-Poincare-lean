import I5XCollarExtendRead

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A punctured smooth read of an interior null-homotopic circle has a
global smooth representative with its original boundary germ. -/
theorem smooth_disk2_read_of_null_germ {V : Set (W U)} {a : Disk 2 → W U}
    (ha : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ a ({0} : Set (Disk 2))ᶜ)
    (hV : MapsTo a ({0} : Set (Disk 2))ᶜ V) (hVI : V ⊆ interiorStratum U)
    (f : C(CollarSphere,V)) (hf : ∀ q : CollarSphere, (f q).val = a q.val)
    {p : V} (H : f.Homotopy (ContinuousMap.const CollarSphere p)) :
    ∃ m : Disk 2 → W U, ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ m ∧
      EqOn m a {z | (3/4 : ℝ) ≤ ‖z‖} := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  obtain ⟨d,hd,hdV,_,hda⟩ := paste_seed_inside_radial_read ha.continuousOn hV f hf H hr hr₁
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let E : ℂ →L[ℝ] Disk 2 := e.toContinuousLinearEquiv.toContinuousLinearMap
  let E' : Disk 2 →L[ℝ] ℂ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ContinuousOn (d ∘ E) (closedBall 0 1) := hd.comp E.continuous.continuousOn
    (fun z hz => by simpa only [mem_closedBall_zero_iff,show E z = e z from rfl,e.norm_map] using hz)
  have hm : MapsTo (d ∘ E) (ball 0 1) (interiorStratum U) := by
    intro z hz
    exact hVI (hdV (ball_subset_closedBall (by
      simpa only [mem_ball_zero_iff,show E z = e z from rfl,e.norm_map] using hz :
        E z ∈ ball 0 1)))
  have hsm : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (d ∘ E) {z | r < ‖z‖} := by
    have hsub : {z : Disk 2 | r < ‖z‖} ⊆ ({0} : Set (Disk 2))ᶜ := by
      intro z hz he
      have hne : z ≠ 0 := norm_pos_iff.mp (hr.trans hz)
      exact hne (mem_singleton_iff.mp he)
    exact ((ha.mono hsub).congr hda).comp E.contDiff.contMDiff.contMDiffOn
      (fun z hz => by change r < ‖e z‖; rwa [e.norm_map])
  obtain ⟨g,hg,hga⟩ := smooth_plane_read_of_interior_filling (d ∘ E) hr hr₁ hc hm hsm
  refine ⟨g ∘ E',hg.comp E'.contDiff.contMDiff,?_⟩
  intro z hz
  have hzE : (r+1)/2 ≤ ‖E' z‖ := by
    change (r+1)/2 ≤ ‖e.symm z‖
    rw [e.symm.norm_map]
    change (3/4 : ℝ) ≤ ‖z‖ at hz
    dsimp [r]
    linarith
  have hzR : r < ‖z‖ := by
    change (3/4 : ℝ) ≤ ‖z‖ at hz
    dsimp [r]
    linarith
  calc
    g (E' z) = d (e (e.symm z)) := hga hzE
    _ = d z := by rw [e.apply_symm_apply]
    _ = a z := hda hzR

end Poincare4D.H1.Handle.I5X
