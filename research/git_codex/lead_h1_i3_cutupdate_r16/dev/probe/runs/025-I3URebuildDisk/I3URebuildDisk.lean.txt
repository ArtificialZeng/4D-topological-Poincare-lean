import DGPBasic
import I3CExchangeState

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {B V X Y : Set (W U)} {N : NeatFrontier U X} {L : NeatFrontier U Y}
  {Q : DGP.AdmittedDisk N B V (Disk 2)}

abbrev DiskRegularAt (L : NeatFrontier U Y) (f : Disk 2 → W U) :=
  ∀ z ∈ (closedBall (0 : Disk 2) 1), L.ρ (f z) = L.c → fderivWithin ℝ (L.ρ ∘ f) (closedBall (0 : Disk 2) 1) z ≠ 0

/-- A regular read can be retained verbatim as its own seed for the next tail. -/
def rebuildDiskInput (G : DGP.RelativeDiskResult Q) (h : DiskRegularAt L G.read) :
    DGP.AdmittedDisk L B V (Disk 2) where
  seed := G.read
  continuous := G.smooth.continuousOn
  band := G.band
  moving := G.moving
  r := 1/4
  r_pos := by norm_num
  r_lt_one := by norm_num
  collar_smooth := G.smooth.mono inter_subset_left
  collar_inj := G.injOn.mono inter_subset_left
  collar_rank := by
    intro z hz
    rw [((G.smooth z hz.1).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
      ((DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz).uniqueMDiffWithinAt)
      inter_subset_left]
    exact G.rank z hz.1
  collar_regular := by
    intro z hz hLevel
    have hδ := ((L.smooth.comp_contMDiffOn G.smooth).contDiffOn.differentiableOn
      (by simp)) z hz.1
    rw [(hδ.hasFDerivWithinAt.mono (fun _ h => h.1)).fderivWithin
      (DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz)]
    exact h z hz.1 hLevel

def rebuildDiskResult (G : DGP.RelativeDiskResult Q) (h : DiskRegularAt L G.read) :
    DGP.RelativeDiskResult (rebuildDiskInput G h) where
  read := G.read
  smooth := G.smooth
  injOn := G.injOn
  rank := G.rank
  regular := h
  radius := 1/2
  thin := by change (1:ℝ)/4 < 1/2; norm_num
  radius_lt_one := by norm_num
  exact_shell := fun _ _ => rfl
  phase := ⟨fun p => G.read p.2.val,
    (continuousOn_iff_continuous_domRestrict.mp G.smooth.continuousOn).comp continuous_snd⟩
  phase_zero := fun _ => rfl
  phase_one := fun _ => rfl
  phase_rel := fun _ _ _ => rfl
  phase_band := fun p => G.band p.2.property
  phase_moving := fun _ p hp => G.moving hp

end Poincare4D.H1.Handle.I3U
