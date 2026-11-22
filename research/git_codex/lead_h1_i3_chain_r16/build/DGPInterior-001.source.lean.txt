import DGPBasic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def interiorMoving (O X : Set (W U)) (mode : Mode) := O ∩ interiorStratum U ∩ coreSide X mode

theorem interiorMoving_open {O X : Set (W U)} (hO : IsOpen O) (N : NeatFrontier U X) (mode : Mode) :
    IsOpen (interiorMoving O X mode) := by
  apply (hO.inter interior_open).inter
  cases mode
  · exact (neat_isClosed N).isOpen_compl
  · exact isOpen_interior

def admittedDisk_of_interiorDiskRequest {O X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (Q : I3C.InteriorDiskRequest O X N mode) :
    AdmittedDisk N O (interiorMoving O X mode) (Disk 2) := by
  let r := (Q.r + 1) / 2
  have hr : Q.r < r := by dsimp [r]; linarith [Q.r_lt_one]
  have hr₁ : r < 1 := by dsimp [r]; linarith [Q.r_lt_one]
  have hr₀ := Q.r_nonneg.trans_lt hr
  have hSub : shell (Disk 2) r ⊆ {z | Q.r < ‖z‖} := fun z hz => hr.trans_le hz.2
  refine ⟨Q.seed,Q.continuous.continuousOn,Q.band,?_,r,hr₀,hr₁,
    Q.collar_smooth.mono hSub,?_,?_,?_⟩
  · intro z hz
    exact ⟨⟨Q.band (ball_subset_closedBall hz),Q.stratum (ball_subset_closedBall hz)⟩,Q.side hz⟩
  · exact Q.collar_inj.mono (show shell (Disk 2) r ⊆ closedBall 0 1 ∩ {z | Q.r < ‖z‖} from fun z hz => ⟨hz.1,hSub hz⟩)
  · intro z hz
    have hO : IsOpen {w : Disk 2 | Q.r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hd := ((Q.collar_smooth z (hSub hz)).contMDiffAt (hO.mem_nhds (hSub hz))).mdifferentiableAt (by simp)
    rw [mfderivWithin_eq_mfderiv ((shell_uniqueDiffOn hr₀ hr₁ z hz).uniqueMDiffWithinAt) hd]
    exact Q.collar_rank z ⟨hz.1,hSub hz⟩
  · intro z hz hlevel
    have hO : IsOpen {w : Disk 2 | Q.r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hs := (N.smooth.comp_contMDiffOn Q.collar_smooth) z (hSub hz)
    have hd : DifferentiableAt ℝ (N.ρ ∘ Q.seed) z :=
      (contMDiffAt_iff_contDiffAt.mp (hs.contMDiffAt (hO.mem_nhds (hSub hz)))).differentiableAt (by simp)
    rw [fderivWithin_eq_fderiv (shell_uniqueDiffOn hr₀ hr₁ z hz) hd]
    have hnorm := mem_closedBall_zero_iff.mp hz.1
    rcases eq_or_lt_of_le hnorm with h | h
    · have hsig := Q.collar_sign z (mem_sphere_zero_iff_norm.mpr h)
      intro hz0
      cases mode with
      | attach =>
        change 0 < fderiv ℝ (N.ρ ∘ Q.seed) z z at hsig
        rw [hz0,zero_apply] at hsig
        exact (lt_irrefl (0 : ℝ)) hsig
      | subtract =>
        change fderiv ℝ (N.ρ ∘ Q.seed) z z < 0 at hsig
        rw [hz0,zero_apply] at hsig
        exact (lt_irrefl (0 : ℝ)) hsig
    · exact (level_ne_on_coreSide N mode (Q.side (mem_ball_zero_iff.mpr h)) hlevel).elim

theorem admittedInteriorGeneralPosition_of_diskGeneralPosition
    (h : DiskGeneralPosition U) : I3C.AdmittedInteriorGeneralPosition U := by
  intro O X N mode Q
  let A := admittedDisk_of_interiorDiskRequest Q
  let V := interiorMoving O X mode
  obtain ⟨G,-⟩ := h (Disk 2) Complex.orthonormalBasisOneI.repr N O Q.support
    (k := 1) (fun _ => V) (fun _ => interiorMoving_open Q.support N mode)
    (fun _ => inter_subset_left) (fun _ => A)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  let D := G (0 : Fin 1)
  have hR : Q.r < A.r := by dsimp [A,admittedDisk_of_interiorDiskRequest]; linarith [Q.r_lt_one]
  obtain ⟨f,hf,hEq,hOuter,hRank,-⟩ := paste_exterior D
    (Q.collar_smooth.mono (fun _ hx => hR.trans hx))
  refine ⟨D.radius,f,hR.trans D.thin,D.radius_lt_one,hf,D.injOn.congr hEq.symm,hRank,?_,hOuter⟩
  intro z hz
  have hzb := closedBall_subset_ball D.radius_lt_one hz
  rw [hEq (ball_subset_closedBall hzb)]
  exact D.moving hzb

end Poincare4D.H1.Handle.DGP
