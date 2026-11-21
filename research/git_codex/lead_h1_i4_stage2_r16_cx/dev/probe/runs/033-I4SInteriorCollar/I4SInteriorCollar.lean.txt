import I4CStatementsR23
import I4SCollarPaste
import I3CDiskGeneralPosition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C I3C I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Use I5's level collar in the opposite defining scalar, so its positive
radial clock is negative for the original defining scalar. -/
theorem i4NullLoopInteriorCollar_holds : I4NullLoopInteriorCollar U := by
  intro X O N hX hO hOi g hgO hgF
  obtain ⟨C, F, hTrack, hFill⟩ := marked_circle_and_filling N hX hO hOi g hgO hgF
  let X' : Set (W U) := {x | N.ρ x ≤ N.c}
  let N' : NeatFrontier U X' := negNeat N
  have hFront : frontier X = frontier X' := by
    rw [neat_frontier_eq N, neat_frontier_eq N']
    ext w
    change N.ρ w = N.c ↔ -N.ρ w = -N.c
    exact neg_inj.symm
  let C' : I5MarkedRegularCircle X' O := {
    circle := {
      map := C.circle.map
      smooth := C.circle.smooth
      injOn := C.circle.injOn
      in_frontier := hFront ▸ C.circle.in_frontier
      in_band := C.circle.in_band
      in_interior := C.circle.in_interior }
    tangent := C.tangent }
  obtain ⟨d,a,hd,ha,haO,haC,haL',haRank⟩ :=
    i5_radial_candidate N' C' hO C.circle.in_band
  have haL (z : Disk 2) (hz : z ≠ 0) : N.ρ (a z) = N.c - collarClock d z := by
    have h := haL' z hz
    change -N.ρ (a z) = -N.c + collarClock d z at h
    linarith
  let Ω : Set (Disk 2) := ({0} : Set (Disk 2))ᶜ
  have hS : sphere (0 : Disk 2) 1 ⊆ Ω := fun _ hz => sphere_ne_zero hz
  have haI : a '' sphere (0 : Disk 2) 1 ⊆ interiorStratum U := by
    rintro _ ⟨z,hz,rfl⟩
    exact hOi (haO (hS hz))
  have haJ : InjOn a (sphere (0 : Disk 2) 1) := C.circle.injOn.congr haC.symm
  obtain ⟨r,hr,hr₁,_,hInj,hRank⟩ :=
    collar_shell_rank_inj isOpen_compl_singleton ha hS haI haJ haRank
  have haX (z : Disk 2) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) : a z ∈ interior X := by
    rw [neat_interior_eq N]
    change N.c < N.ρ (a z)
    rw [haL z hz]
    linarith [inward_clock_lt hd hz₁]
  have hFa (q : CollarSphere) : (F (sphereIntoDisk q)).val = a q.val :=
    (hFill q).trans (haC q.property).symm
  obtain ⟨G,hG⟩ := fill_inward_radius N hO hd hr hr₁ ha.continuousOn (fun _ hz => haO hz) haL F hFa
  obtain ⟨seed,hseed,hband,hinside,hExt⟩ :=
    paste_closed_inner_disk hr hr₁ ha.continuousOn (fun _ hz => haO hz) haX G hG
  let E : Set (Disk 2) := {z | r < ‖z‖}
  have hE : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hEΩ : E ⊆ Ω := by
    intro z hz hzero
    change z = 0 at hzero
    change r < ‖z‖ at hz
    rw [hzero,norm_zero] at hz
    exact hr.not_gt hz
  have hSE : sphere (0 : Disk 2) 1 ⊆ E := by
    intro z hz
    change r < ‖z‖
    rwa [mem_sphere_zero_iff_norm.mp hz]
  have hEq (z : Disk 2) (hz : z ∈ E) : seed =ᶠ[𝓝 z] a := by
    filter_upwards [hE.mem_nhds hz] with w hw
    exact hExt hw
  have hAttach (z : Disk 2) (hz : z ∈ sphere (0 : Disk 2) 1) : seed z = C.circle.map z :=
    (hExt (hSE hz)).trans (haC hz)
  let Q : InteriorDiskRequest O X N .subtract := {
    seed := seed
    continuous := hseed
    r := r
    r_nonneg := hr.le
    r_lt_one := hr₁
    support := hO
    band := hband
    stratum := hband.mono_right hOi
    attaching := by
      intro z hz
      rw [hAttach z hz]
      exact C.circle.in_frontier (mem_image_of_mem _ hz)
    side := hinside
    collar_smooth := (ha.mono hEΩ).congr hExt
    collar_inj := by
      have hSub : closedBall (0 : Disk 2) 1 ∩ E ⊆ DGP.shell (Disk 2) r := by
        intro w hw
        exact ⟨hw.1,(show r < ‖w‖ from hw.2).le⟩
      exact (hInj.mono hSub).congr (fun _ hz => (hExt hz.2).symm)
    collar_rank := by
      intro z hz
      rw [DGP.model_mfderiv_eq_of_eventuallyEq (hEq z hz.2)]
      exact hRank z ⟨hz.1,(show r < ‖z‖ from hz.2).le⟩
    collar_sign := by
      intro z hz
      change fderiv ℝ (N.ρ ∘ seed) z z < 0
      have he : N.ρ ∘ seed =ᶠ[𝓝 z] (fun w => N.c - collarClock d w) := by
        filter_upwards [hE.mem_nhds (hSE hz)] with w hw
        change N.ρ (seed w) = _
        rw [hExt hw, haL w (hEΩ hw)]
      have hc : DifferentiableAt ℝ (collarClock d) z :=
        (collarClock_smooth d).differentiable (by simp) z
      have hcc : DifferentiableAt ℝ (fun _ : Disk 2 => N.c) z := differentiableAt_const _
      rw [he.fderiv_eq]
      change (fderiv ℝ ((fun _ : Disk 2 => N.c) - collarClock d) z) z < 0
      rw [fderiv_sub hcc hc]
      change (fderiv ℝ (Function.const (Disk 2) N.c) z - fderiv ℝ (collarClock d) z) z < 0
      rw [fderiv_const, sub_apply]
      change 0 - fderiv ℝ (collarClock d) z z < 0
      rw [collarClock_radial d hz]
      linarith }
  refine ⟨Q, ?_⟩
  change (collarDiskBoundary g hgF).Homotopic _
  convert hTrack using 1
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  change seed q.val = C.circle.map (collarCircleToSphere (collarCircleToSphere.symm q)).val
  rw [collarCircleToSphere.apply_symm_apply]
  exact hAttach q.val q.property

/-- Turn the request into the literal single interior two-handle site by the
existing I3 general-position and site suppliers. -/
theorem interior_two_site_of_collar_request {X O : Set (W U)} {N : NeatFrontier U X}
    (Q : InteriorDiskRequest O X N .subtract) :
    ∃ S : HandleSiteR2 X N .subtract, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      EqOn (fun z : Disk 2 => S.core (cast (congrArg Disk hk.symm) z)) Q.seed (sphere 0 1) := by
  obtain ⟨S,hk,hp,hO,r,_,hr,hEq⟩ :=
    admittedInteriorSite_of_generalPosition (admittedInteriorGeneralPosition_holds (U := U)) Q
  refine ⟨S,hk,hp,hO,?_⟩
  intro z hz
  apply hEq
  rwa [mem_sphere_zero_iff_norm.mp hz]

end Poincare4D.H1.Handle.I4S
