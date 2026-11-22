import I3CUpperLevelChart
import I3CInteriorLevelChart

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

private abbrev dIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

private theorem scalar_upper_exact {X : Set (W U)} {N : NeatFrontier U X} {s : Side}
    {f : Disk 2 → W U} (M : ExchangeBoundaryMark N s f) :
    ∀ x ∈ Ioo (-1) 1,
      (N.ρ ∘ f ∘ dIso) (upperPolar (0,x)) = (N.ρ ∘ M.upper) (upperClock x) := by
  intro x hx
  let t : unitInterval := ⟨(x+1)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  have hAff : 2*(t:ℝ)-1 = x := by dsimp [t]; ring
  have hSrc : (upperSemicircle t : ℂ) = upperPolar (0,x) := by
    rw [upperSemicircle_coe,hAff]
    simp [upperPolar,upperUnit]
  have hClock : (longitude t : ℝ) = upperClock x := by
    change Real.arccos (1-2*(t:ℝ))/Real.pi = Real.arccos (-x)/Real.pi
    rw [show 1-2*(t:ℝ) = -x by linarith [hAff]]
  change N.ρ (f (dIso (upperPolar (0,x)))) = N.ρ (M.upper (upperClock x))
  rw [← hSrc,M.upper_exact t,hClock]

private theorem marked_disk_level_connected_patch {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    {s : Side} (M : ExchangeBoundaryMark N s G.read) {p : Disk 2}
    (hp : p ∈ diskFrontierPreimage N G.read) {W : Set (Disk 2)} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ O : Set (Disk 2), IsOpen O ∧ p ∈ O ∧ O ⊆ W ∧
      IsPreconnected (O ∩ diskFrontierPreimage N G.read) := by
  let f := N.ρ ∘ G.read
  have hDiff : ContDiffOn ℝ ∞ f cutDisk :=
    contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn G.smooth)
  by_cases hInside : p ∈ cutBall
  · let T := W ∩ cutBall
    have hT : IsOpen T := hW.inter isOpen_ball
    have hpT : p ∈ T := ⟨hpW,hInside⟩
    have hD : cutDisk ∈ 𝓝 p := mem_of_superset (isOpen_ball.mem_nhds hInside) ball_subset_closedBall
    have hReg : fderiv ℝ f p ≠ 0 := by
      have h := G.regular p hp.1 hp.2
      rwa [fderivWithin_of_mem_nhds hD] at h
    obtain ⟨O,hO,hpO,hOT,hConn⟩ := interior_level_connected_patch hT hpT
      (hDiff.mono (fun _ hx => ball_subset_closedBall hx.2)) hp.2 hReg
    have he : O ∩ {x | f x = N.c} = O ∩ diskFrontierPreimage N G.read := by
      ext x
      exact ⟨fun h => ⟨h.1,ball_subset_closedBall (hOT h.1).2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    exact ⟨O,hO,hpO,hOT.trans inter_subset_left,he ▸ hConn⟩
  · have hpNorm : ‖p‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hp.1)
      (le_of_not_gt fun h => hInside (mem_ball_zero_iff.mpr h))
    let z : ℂ := dIso.symm p
    have hzp : dIso z = p := dIso.apply_symm_apply p
    have hzNorm : ‖z‖ = 1 := (dIso.symm.norm_map p).trans hpNorm
    have hzDisk : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hzNorm.le
    let F : ℂ → ℝ := f ∘ dIso
    have hzLevel : F z = N.c := by change f (dIso z) = N.c; rw [hzp]; exact hp.2
    have hIm : 0 < z.im := by
      by_contra! h
      let u : ClosedDisk := ⟨z,hzDisk⟩
      have hu : u ∈ range lowerSemicircle := range_lowerSemicircle.symm ▸ ⟨hzNorm,h⟩
      obtain ⟨t,ht⟩ := hu
      have hE : (lowerSemicircle t : ℂ) = z := congrArg Subtype.val ht
      have hL := M.lower_strict t
      change N.c < F (lowerSemicircle t).val at hL
      rw [hE,hzLevel] at hL
      exact (lt_irrefl N.c) hL
    have hFDiff : ContDiffOn ℝ ∞ F (closedBall (0 : ℂ) 1) :=
      hDiff.comp dIso.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn (DGP.diskMap dIso)
    have hs := mem_sphere_zero_iff_norm.mpr hzNorm
    obtain ⟨C,hC,hzC,hCW,hCC⟩ := upper_level_connected_patch hFDiff (scalar_upper_exact M)
      M.upper_regular hs hIm hzLevel (hW.preimage dIso.continuous) (by
        change dIso z ∈ W
        rwa [hzp])
    let O := dIso '' C
    have hO : IsOpen O := dIso.toHomeomorph.isOpenMap C hC
    have hpO : p ∈ O := ⟨z,hzC,hzp⟩
    have hOW : O ⊆ W := by
      rintro _ ⟨x,hx,rfl⟩
      exact hCW hx
    have hImEq : dIso '' (C ∩ {x | x ∈ closedBall 0 1 ∧ F x = N.c}) =
        O ∩ diskFrontierPreimage N G.read := by
      ext x
      constructor
      · rintro ⟨y,⟨hyC,hyD,hyF⟩,rfl⟩
        exact ⟨⟨y,hyC,rfl⟩,DGP.diskMap dIso hyD,hyF⟩
      · rintro ⟨⟨y,hy,rfl⟩,hD,hF⟩
        have hyD : y ∈ closedBall (0 : ℂ) 1 := by
          have h := DGP.diskMap dIso.symm hD
          simpa using h
        exact ⟨y,⟨hy,hyD,hF⟩,rfl⟩
    exact ⟨O,hO,hpO,hOW,hImEq ▸ hCC.image _ dIso.continuous.continuousOn⟩

theorem marked_disk_contour_locallyConnected {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    {s : Side} (M : ExchangeBoundaryMark N s G.read) :
    LocallyConnectedSpace (diskFrontierPreimage N G.read) := by
  let L := diskFrontierPreimage N G.read
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z V hV
  rw [nhds_induced,Filter.mem_comap] at hV
  obtain ⟨T,hT,hTV⟩ := hV
  obtain ⟨W,hWT,hW,hzW⟩ := _root_.mem_nhds_iff.mp hT
  obtain ⟨O,hO,hzO,hOW,hConn⟩ := marked_disk_level_connected_patch G M z.property hW hzW
  let A := (Subtype.val : L → Disk 2) ⁻¹' O
  have hA : A ∈ 𝓝 z := (hO.preimage continuous_subtype_val).mem_nhds hzO
  have hI : (Subtype.val : L → Disk 2) '' A = O ∩ L := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      rw [← hxy]
      exact ⟨hx,x.property⟩
    · intro h
      exact ⟨⟨y,h.2⟩,h.1,rfl⟩
  refine ⟨A,hA,?_,(preimage_mono (hOW.trans hWT)).trans hTV⟩
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (hI.symm ▸ hConn)

/-- Actual contours of the simultaneous anchored disks have one-sided
charts at every boundary hit and ordinary level charts in the interior. -/
theorem anchoredContourLocalChartsLeaf_holds (R : OriginalRealization U) :
    AnchoredContourLocalChartsLeaf R := by
  intro m b X N A D i
  exact ⟨marked_disk_contour_locallyConnected (D.disk i) (D.exchangeGeometry.boundary i)⟩

end Poincare4D.H1.Handle.I3C
