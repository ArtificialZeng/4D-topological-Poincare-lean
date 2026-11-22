import I3CContourHalfChart
import I3CContourLocalCharts

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev contourIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

theorem scalar_read_on_upper_circle {X : Set (W U)} {N : NeatFrontier U X} {s : Side}
    {f : Disk 2 → W U} (M : ExchangeBoundaryMark N s f) :
    ∀ x ∈ Ioo (-1) 1,
      (N.ρ ∘ f ∘ contourIso) (upperPolar (0,x)) = (N.ρ ∘ M.upper) (upperClock x) := by
  intro x hx
  let t : unitInterval := ⟨(x+1)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  have hAff : 2*(t:ℝ)-1 = x := by dsimp [t]; ring
  have hSrc : (upperSemicircle t : ℂ) = upperPolar (0,x) := by
    rw [upperSemicircle_coe,hAff]
    simp [upperPolar,upperUnit]
  have hClock : (longitude t : ℝ) = upperClock x := by
    change Real.arccos (1-2*(t:ℝ))/Real.pi = Real.arccos (-x)/Real.pi
    rw [show 1-2*(t:ℝ) = -x by linarith [hAff]]
  change N.ρ (f (contourIso (upperPolar (0,x)))) = N.ρ (M.upper (upperClock x))
  rw [← hSrc,M.upper_exact t,hClock]


/-- The accepted regularity on the disk and the upper boundary produces
an actual smooth half chart at every point of the frontier preimage. -/
theorem marked_contour_has_half_chart {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    {s : Side} (M : ExchangeBoundaryMark N s G.read) {z : ℂ}
    (hz : contourIso z ∈ diskFrontierPreimage N G.read) :
    let Z := contourIso ⁻¹' diskFrontierPreimage N G.read
    ∃ (C : Set ℂ) (d : HalfChart_BCF C Z), z ∈ d.O ∧
      (d.L z + d.κ = 0 ↔ z ∈ sphere (0 : ℂ) 1) := by
  let f := N.ρ ∘ G.read
  let F := f ∘ contourIso
  let Z := contourIso ⁻¹' diskFrontierPreimage N G.read
  have hNorm (v : ℂ) : ‖contourIso v‖ = ‖v‖ := contourIso.norm_map v
  have hD (v : ℂ) : contourIso v ∈ cutDisk ↔ v ∈ closedBall (0 : ℂ) 1 := by
    change contourIso v ∈ closedBall _ _ ↔ _
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,hNorm]
  have hSmooth : ContDiffOn ℝ ∞ F (closedBall 0 1) :=
    (contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn G.smooth)).comp
      contourIso.toContinuousLinearMap.contDiff.contDiffOn (fun v hv => (hD v).mpr hv)
  have hzD := (hD z).mp hz.1
  have hzL : F z = N.c := hz.2
  by_cases hIn : z ∈ ball (0 : ℂ) 1
  · have hIso : contourIso z ∈ cutBall := by
      rw [mem_ball_zero_iff,hNorm]
      exact mem_ball_zero_iff.mp hIn
    have hFs : ContDiffOn ℝ ∞ f cutDisk :=
      contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn G.smooth)
    have hFA := hFs.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hIso) ball_subset_closedBall)
    have hReg : fderiv ℝ f (contourIso z) ≠ 0 := by
      have h := G.regular _ hz.1 hz.2
      rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hIso)
        ball_subset_closedBall)] at h
    have hNew : fderiv ℝ F z ≠ 0 := by
      intro h
      have he := ((hFA.differentiableAt (by simp)).hasFDerivAt.comp z
        contourIso.toContinuousLinearMap.hasFDerivAt).fderiv
      change fderiv ℝ F z = _ at he
      rw [h] at he
      apply hReg
      ext v
      obtain ⟨x,rfl⟩ := contourIso.surjective v
      exact (DFunLike.congr_fun he x).symm
    obtain ⟨W,hW⟩ := complex_linear_complement _ hNew
    have hzSphere : z ∉ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact (mem_ball_zero_iff.mp hIn).ne
    exact complex_half_chart_of_scalar_pair (Z := Z) (g := F) (w := W)
      isOpen_ball hIn (hSmooth.mono ball_subset_closedBall) W.contDiff.contDiffOn
      (by simpa only [W.fderiv] using hW) (z ∈ sphere (0 : ℂ) 1) (by
        intro y hy
        have hyD := (hD y).mpr (ball_subset_closedBall hy)
        change (contourIso y ∈ cutDisk ∧ F y = N.c) ↔
          F y = F z ∧ (z ∈ sphere (0 : ℂ) 1 → W y ≤ W z)
        simp [hyD,hzL,hzSphere])
  · have hzNorm : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hzD)
      (le_of_not_gt fun h => hIn (mem_ball_zero_iff.mpr h))
    have hIm : 0 < z.im := by
      by_contra! h
      let u : ClosedDisk := ⟨z,hzD⟩
      have hu : u ∈ range lowerSemicircle := range_lowerSemicircle.symm ▸ ⟨hzNorm,h⟩
      obtain ⟨t,ht⟩ := hu
      have he : (lowerSemicircle t).val = z := congrArg Subtype.val ht
      exact (M.lower_strict t).ne' ((congrArg F he).trans hzL)
    have hzS := mem_sphere_zero_iff_norm.mpr hzNorm
    obtain ⟨T,g,w,hT,hzT,hg,hw,hgZ,hwZ,hInd,hMatch,_⟩ :=
      local_extended_upper_level hSmooth (scalar_read_on_upper_circle M) M.upper_regular hzS hIm hzL
    apply complex_half_chart_of_scalar_pair (Z := Z) hT hzT hg hw hInd (z ∈ sphere (0 : ℂ) 1)
    intro y hy
    change (contourIso y ∈ cutDisk ∧ F y = N.c) ↔ g y = g z ∧ (_ → w y ≤ w z)
    rw [hD y,hMatch y hy,hgZ,hwZ]
    simp [hzS]

end Poincare4D.H1.Handle.I3C
