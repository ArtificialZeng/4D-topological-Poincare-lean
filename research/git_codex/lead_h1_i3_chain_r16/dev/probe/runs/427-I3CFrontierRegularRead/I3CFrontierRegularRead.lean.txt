import I3CRelativeLevelRead
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3DiskSource
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Cut off the scalar update using the compact actual set of inner level
hits. A read already regular on the prescribed shell then has a smooth
frontier-regular replacement with that shell thinned and kept pointwise. -/
theorem frontier_regular_read_of_regular_shell (R : OriginalRealization U) (m b : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (f : ℂ → W U)
    (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f complexDisk)
    (hBand : MapsTo f complexDisk (H1.band R m b))
    {r : ℝ} (hr : r < 1)
    (hShell : ∀ z ∈ complexDisk, r ≤ ‖z‖ → N.ρ (f z) = N.c →
      fderivWithin ℝ (N.ρ ∘ f) complexDisk z ≠ 0) :
    ∃ (r' : ℝ) (g : ℂ → W U), r < r' ∧ r' < 1 ∧
      ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g complexDisk ∧ MapsTo g complexDisk (H1.band R m b) ∧
      EqOn g f {z | r' ≤ ‖z‖} ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ s : Side, g z ∈ sideSet U s ↔ f z ∈ sideSet U s) ∧
      ∀ z ∈ complexDisk, N.ρ (g z) = N.c → fderivWithin ℝ (N.ρ ∘ g) complexDisk z ≠ 0 := by
  let F : C(ClosedDisk,W U) := ⟨fun z => f z.val,continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  obtain ⟨O,ε,flow,hO,hε,hHits,hFlow,hZero,hValue,hStay,hSide⟩ :=
    levelMotion_near_disk_frontier R m b N F (fun z => hBand z.property)
  let r' := (r + 1) / 2
  have hrr : r < r' := by dsimp [r']; linarith
  have hr' : r' < 1 := by dsimp [r']; linarith
  let V := ball (0 : ℂ) r' ∩ f ⁻¹' O
  let K := closedBall (0 : ℂ) r ∩ (N.ρ ∘ f) ⁻¹' {N.c}
  have hClosed : closedBall (0 : ℂ) r ⊆ complexDisk := closedBall_subset_closedBall hr.le
  have hK : IsCompact K := by
    let B := closedBall (0 : ℂ) r
    let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let T : Set B := (fun z : B => N.ρ (f z.val)) ⁻¹' {N.c}
    have hcont : Continuous (fun z : B => N.ρ (f z.val)) :=
      N.smooth.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (hf.continuousOn.mono hClosed))
    have hT : IsCompact T := (isClosed_singleton.preimage hcont).isCompact
    have he : Subtype.val '' T = K := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.property,hx⟩
      · intro hz
        exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    exact he ▸ hT.image continuous_subtype_val
  have hV : IsOpen V :=
    (hf.continuousOn.mono (fun _ h => closedBall_subset_closedBall hr'.le
      (ball_subset_closedBall h))).isOpen_inter_preimage isOpen_ball hO
  have hKV : K ⊆ V := by
    intro z hz
    exact ⟨closedBall_subset_ball hrr hz.1,
      hHits ⟨z,hClosed hz.1⟩ (mem_singleton_iff.mp hz.2)⟩
  obtain ⟨G,hG,hKG,hGV,hGc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hG hK.isClosed hKG (n := (⊤ : ℕ∞))
  have hSupport : tsupport χ ⊆ V := by rw [tsupport,hχsupp]; exact hGV
  have hFixed (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (h0 : χ z = 0) (hLevel : N.ρ (f z) = N.c) :
      fderiv ℝ (N.ρ ∘ f) z ≠ 0 := by
    have hh : r < ‖z‖ := by
      by_contra! ht
      have hm : z ∈ K := ⟨mem_closedBall_zero_iff.mpr ht,mem_singleton_iff.mpr hLevel⟩
      exact zero_ne_one (h0.symm.trans ((hχone z).mp hm))
    have h := hShell z (ball_subset_closedBall hz) hh.le hLevel
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)] at h
  obtain ⟨g,hg,hEq,hMap,hSame,hRegular⟩ :=
    relative_levelRead_on_open_disk R m b N f (hf.mono ball_subset_closedBall)
      (hBand.mono_left ball_subset_closedBall) hO hε flow hFlow hZero hValue
      (fun q h => hStay q.1 h.1 q.2 h.2) hSide χ hχ
      (fun z => hχrange (mem_range_self z)) (fun z hz => (hSupport hz.1).2) hFixed
  have hOut (z : ℂ) (hz : r' ≤ ‖z‖) : g z = f z := by
    apply hEq
    exact notMem_support.mp
      (fun hx => (not_lt_of_ge hz) (mem_ball_zero_iff.mp (hSupport (subset_closure hx)).1))
  have hOutN (z : ℂ) (hz : r' < ‖z‖) : g =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact hOut w hw.le
  refine ⟨r',g,hrr,hr',?_,?_,hOut,hSame,?_⟩
  · intro z hz
    by_cases h : z ∈ ball (0 : ℂ) 1
    · exact ((hg z h).contMDiffAt (isOpen_ball.mem_nhds h)).contMDiffWithinAt
    · have hn : r' < ‖z‖ := hr'.trans_le (le_of_not_gt (fun hc => h (mem_ball_zero_iff.mpr hc)))
      exact (hf z hz).congr_of_eventuallyEq_of_mem ((hOutN z hn).filter_mono nhdsWithin_le_nhds) hz
  · intro z hz
    by_cases h : z ∈ ball (0 : ℂ) 1
    · exact hMap h
    · rw [hOut z (hr'.le.trans (le_of_not_gt (fun hc => h (mem_ball_zero_iff.mpr hc))))]
      exact hBand hz
  · intro z hz hLevel
    by_cases h : z ∈ ball (0 : ℂ) 1
    · rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds h) ball_subset_closedBall)]
      exact hRegular z h hLevel
    · have hn : r' < ‖z‖ := hr'.trans_le (le_of_not_gt (fun hc => h (mem_ball_zero_iff.mpr hc)))
      have he : (N.ρ ∘ g) =ᶠ[𝓝 z] N.ρ ∘ f := (hOutN z hn).fun_comp N.ρ
      rw [he.fderivWithin_eq_of_nhds]
      exact hShell z hz (hrr.le.trans hn.le) ((congrArg N.ρ (hOut z hn.le)).symm.trans hLevel)

end Poincare4D.H1.Handle.I3C
