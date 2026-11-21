import DGPConclusion
import I5XCollarSideInputs

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I5X I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def middle : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

private def linearFootprint : Disk 2 →L[ℝ] Euclidean4 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) +
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1)

private def footprint (z : Disk 2) : Euclidean4 :=
  (‖z‖^2-1) • EuclideanSpace.single 0 1 + linearFootprint z

private theorem footprint_level (z : Disk 2) : witnessCoord 0 (footprint z) = ‖z‖^2-1 := by
  simp [footprint,linearFootprint,witnessCoord,ContinuousLinearMap.smulRight_apply]

private theorem footprint_x (z : Disk 2) : witnessCoord 1 (footprint z) = EuclideanSpace.proj 0 z := by
  simp [footprint,linearFootprint,witnessCoord,ContinuousLinearMap.smulRight_apply]

private theorem footprint_y (z : Disk 2) : witnessCoord 2 (footprint z) = EuclideanSpace.proj 1 z := by
  simp [footprint,linearFootprint,witnessCoord,ContinuousLinearMap.smulRight_apply]

private def read (z : Disk 2) : W witnessU := witnessPoint (footprint z,middle)

private def projection : Euclidean4 →L[ℝ] Disk 2 :=
  (witnessCoord 1).smulRight (EuclideanSpace.single 0 1) +
  (witnessCoord 2).smulRight (EuclideanSpace.single 1 1)

private theorem projection_footprint (z : Disk 2) : projection (footprint z) = z := by
  ext i
  fin_cases i <;> simp [projection,ContinuousLinearMap.smulRight_apply,
    footprint_x,footprint_y]

private theorem read_smooth : ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ read := by
  have hf : ContDiff ℝ ∞ footprint :=
    (((contDiff_norm_sq ℝ).sub contDiff_const).smul contDiff_const).add linearFootprint.contDiff
  exact witnessPoint_smooth.comp (hf.contMDiff.prodMk contMDiff_const)

private theorem read_inj : Injective read :=
  (show LeftInverse (projection ∘ haPi witnessU) read from projection_footprint).injective

private theorem read_inside (z : Disk 2) : read z ∈ interiorStratum witnessU :=
  interiorStratum_of_depth (by change (0 : ℝ) < 1/2; norm_num)
    (by change (1/2 : ℝ) < 1; norm_num)

private theorem read_rank (z : Disk 2) : Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel read z) := by
  let D := projection ∘ haPi witnessU
  have hd : ContMDiff nativeModel 𝓘(ℝ,Disk 2) ∞ D :=
    projection.contDiff.contMDiff.comp haPi_smooth
  have he : D ∘ read = id := funext projection_footprint
  have h := mfderiv_comp z (hd.mdifferentiableAt (by simp)) (read_smooth.mdifferentiableAt (by simp))
  rw [he,mfderiv_id] at h
  intro x y hxy
  have hx := DFunLike.congr_fun h x
  have hy := DFunLike.congr_fun h y
  exact hx.trans ((congrArg (mfderiv nativeModel 𝓘(ℝ,Disk 2) D (read z)) hxy).trans hy.symm)

private theorem radial_nonzero {z : Disk 2} (hz : ‖z‖ = 1) :
    fderiv ℝ (boundaryWitnessNeat.ρ ∘ read) z z ≠ 0 := by
  have he : boundaryWitnessNeat.ρ ∘ read = fun w : Disk 2 => ‖w‖^2 - 1 := funext footprint_level
  rw [he]
  let L : ℝ →L[ℝ] Disk 2 := (1 : ℝ →L[ℝ] ℝ).smulRight z
  have hL (t : ℝ) : L t = t • z := by simp [L,ContinuousLinearMap.smulRight_apply]
  let f (w : Disk 2) := ‖w‖^2 - 1
  have hf : DifferentiableAt ℝ f z :=
    (((contDiff_norm_sq ℝ).sub contDiff_const : ContDiff ℝ ∞ f).differentiable (by simp)) z
  have hValue : L 1 = z := by rw [hL,one_smul]
  have hChain : fderiv ℝ (f ∘ L) 1 = (fderiv ℝ f z).comp L :=
    (show HasFDerivAt f (fderiv ℝ f z) (L 1) by rw [hValue]; exact hf.hasFDerivAt).comp 1 L.hasFDerivAt |>.fderiv
  have hRead : f ∘ L = fun t : ℝ => t^2-1 := by
    funext t
    change ‖L t‖^2 - 1 = _
    rw [hL,norm_smul,hz,mul_one,Real.norm_eq_abs,sq_abs]
  have hD : HasDerivAt (fun t : ℝ => t^2-1) 2 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).sub_const (1 : ℝ))
  have hDeriv := hD.hasFDerivAt.fderiv
  rw [hRead,hDeriv] at hChain
  have h := DFunLike.congr_fun hChain (1 : ℝ)
  change fderiv ℝ f z z ≠ 0
  intro hZ
  simp [hValue,hZ] at h

private def witnessGenerator : I5C.EmbeddedFrontierCircle witnessTail univ where
  map := read
  smooth := read_smooth
  injOn := read_inj.injOn
  in_frontier := by
    rintro _ ⟨z,hz,rfl⟩
    rw [neat_frontier_eq boundaryWitnessNeat]
    change witnessCoord 0 (footprint z) = 0
    rw [footprint_level,mem_sphere_zero_iff_norm.mp hz]
    norm_num
  in_band := subset_univ _
  in_interior := by rintro _ ⟨z,_,rfl⟩; exact read_inside z

private def witnessAdmission :
    AdmittedDisk boundaryWitnessNeat univ (univ ∩ interiorStratum witnessU) (Disk 2) where
  seed := read
  continuous := read_smooth.continuous.continuousOn
  band := fun _ _ => mem_univ _
  moving := fun z _ => ⟨mem_univ _,read_inside z⟩
  r := 1/2
  r_pos := by norm_num
  r_lt_one := by norm_num
  collar_smooth := read_smooth.contMDiffOn
  collar_inj := read_inj.injOn
  collar_rank := by
    intro z hz
    rw [mfderivWithin_eq_mfderiv ((shell_uniqueDiffOn (by norm_num) (by norm_num) z hz).uniqueMDiffWithinAt)
      (read_smooth.mdifferentiableAt (by simp))]
    exact read_rank z
  collar_regular := by
    intro z hz h
    have he : ‖z‖ ^ 2 - 1 = 0 := (footprint_level z).symm.trans h
    have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    rw [fderivWithin_eq_fderiv (shell_uniqueDiffOn (by norm_num) (by norm_num) z hz)
      (((contMDiff_iff_contDiff.mp (boundaryWitnessNeat.smooth.comp read_smooth)).differentiable
        (by simp)) z)]
    exact fun he => radial_nonzero hn (DFunLike.congr_fun he z)

/-- A positive I5 packet with a regular embedded generator circle and a
radially transverse admitted disk in the actual standard native cylinder. -/
def modelI5CollaredGenerators : I5CollaredGenerators boundaryWitnessNeat univ 1 where
  collar := fun _ => witnessAdmission
  disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
  generator := fun _ => witnessGenerator
  generates := by
    let := witnessFrontier_simplyConnected
    exact normal_generates_of_subsingleton _ _ (fun _ => inferInstance)
  boundary := fun _ _ _ => rfl
  extend_smooth := fun _ => read_smooth.contMDiffOn
  radial := fun _ _ hz => radial_nonzero (mem_sphere_zero_iff_norm.mp hz)

/-- The shared theorem can be applied to the positive I5 packet. -/
theorem modelI5CollaredGenerators_are_embeddable :
    ∃ G : ∀ i, RelativeDiskResult (modelI5CollaredGenerators.collar i),
      Pairwise (fun i j => Disjoint ((G i).read '' unitDisk (Disk 2)) ((G j).read '' unitDisk (Disk 2))) :=
  diskGeneralPosition_holds (Disk 2) Complex.orthonormalBasisOneI.repr boundaryWitnessNeat univ isOpen_univ
    (fun _ => univ ∩ interiorStratum witnessU) (fun _ => isOpen_univ.inter interior_open)
    (fun _ => Subset.rfl) modelI5CollaredGenerators.collar modelI5CollaredGenerators.disjoint

end Poincare4D.H1.Handle.DGP
