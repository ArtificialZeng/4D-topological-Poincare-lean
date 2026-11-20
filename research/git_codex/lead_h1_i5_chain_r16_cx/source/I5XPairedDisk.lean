import I5CPeelFinite
import I5XRegularGerms
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem boundary_radial {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ}
    (hc : ∀ z ∈ sphere 0 1, g z = c) {z : Disk 2} (hz : z ∈ sphere 0 1)
    (hreg : fderiv ℝ g z ≠ 0) : fderiv ℝ g z z ≠ 0 := by
  have hnorm : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
  let f : Disk 2 → ℝ := fun v => ‖v‖ ^ 2
  have hf0 : ContDiff ℝ ∞ f := contDiff_norm_sq ℝ
  have hf : ContDiffAt ℝ ∞ f z := hf0.contDiffAt
  have hd : fderiv ℝ f z z = 2 := by
    change fderiv ℝ (fun v : Disk 2 => ‖v‖ ^ 2) z z = 2
    rw [fderiv_norm_sq_apply]
    simp [hnorm]
  have hdf : fderiv ℝ f z ≠ 0 := by
    intro he
    rw [he, zero_apply] at hd
    norm_num at hd
  have heq : ∀ᶠ v in 𝓝 z, f v = f z → g v = g z := Filter.Eventually.of_forall (by
    intro v hv
    have hvn : ‖v‖ = 1 := by dsimp [f] at hv; nlinarith [norm_nonneg v, hnorm]
    have hvs : v ∈ sphere (0 : Disk 2) 1 := by simpa [mem_sphere, dist_zero_right] using hvn
    exact (hc v hvs).trans (hc z hz).symm)
  obtain ⟨a, ha, h⟩ := derivative_proportional_of_regular_level_germ hf hg.contDiffAt hdf hreg heq
  rw [h, smul_apply, smul_eq_mul, hd]
  exact mul_ne_zero ha (by norm_num)

/-- The canonical packet supplies the actual input for the paired selector. -/
def FrontierDisk.toPaired {B X : Set (W U)} {N : NeatFrontier U X}
    (D : FrontierDisk B X N) : I5C.TransverseInteriorDisk X N B where
  map := D.core
  smooth := D.smooth
  injOn := D.injOn
  immersion := D.immersion
  in_band := fun _ hw => (D.in_band_interior hw).1
  in_interior := fun _ hw => (D.in_band_interior hw).2
  boundary_frontier := D.attaching
  transverse_level z hz hw := D.regular z hz (N.frontier_subset hw)
  transverse_boundary z hz := by
    apply boundary_radial (contMDiff_iff_contDiff.mp (N.smooth.comp D.smooth))
      (fun w hw => N.frontier_subset (D.attaching (mem_image_of_mem D.core hw))) hz
    exact D.regular z (sphere_subset_closedBall hz) (N.frontier_subset (D.attaching (mem_image_of_mem D.core hz)))

theorem paired_interiorMeet_eq {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) : I5C.interiorMeet X D = innerLevel N D.map := by
  rw [I5C.interiorMeet, neat_frontier_eq N]
  rfl

/-- Transfer the paired finiteness theorem rather than imposing another contour hypothesis. -/
def canonicalDiskOfPaired {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) : FrontierDisk B X N where
  core := D.map
  smooth := D.smooth
  injOn := D.injOn
  immersion := D.immersion
  in_band_interior := subset_inter D.in_band D.in_interior
  attaching := D.boundary_frontier
  regular := by
    intro z hz hL
    apply D.transverse_level z hz
    rw [neat_frontier_eq N]
    exact hL
  finitely_many := by
    have h := I5C.interiorMeetComps_finite D
    rw [← paired_interiorMeet_eq D]
    classical
    let exe := ConnectedComponents.surjective_coe (α := I5C.interiorMeet X D)
    let f : ConnectedComponents (I5C.interiorMeet X D) → I5C.interiorMeetComps X D :=
      fun a =>
        let z := (exe a).choose
        ⟨connectedComponentIn (I5C.interiorMeet X D) z.val, ⟨z.val, z.property, rfl⟩⟩
    let : Finite (I5C.interiorMeetComps X D) := h
    apply Finite.of_injective f
    intro a b he
    let z := (exe a).choose
    let w := (exe b).choose
    have hzw : connectedComponentIn (I5C.interiorMeet X D) z.val =
        connectedComponentIn (I5C.interiorMeet X D) w.val := congrArg Subtype.val he
    rw [connectedComponentIn_eq_image z.property, connectedComponentIn_eq_image w.property] at hzw
    have hcomp : connectedComponent z = connectedComponent w :=
      Set.image_injective.mpr Subtype.val_injective hzw
    rw [← (exe a).choose_spec, ← (exe b).choose_spec]
    exact ConnectedComponents.coe_eq_coe.mpr hcomp

end Poincare4D.H1.Handle.I5X
