import I3CActualInteriorExchange
import DGPBasic
import I5XBoundaryWitnessModel

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I5X PlanarJordan

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def modelDepth : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
private def axis (i : Fin 4) : Euclidean4 := EuclideanSpace.single i 1

private def modelPoint (z : Disk 2) : Euclidean4 :=
  (‖z‖ ^ 2 - 1/4) • witnessNormal + z 0 • axis 1 + z 1 • axis 2

private def modelMap (z : Disk 2) : W witnessU := witnessPoint (modelPoint z,modelDepth)

private theorem modelMap_smooth : ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ modelMap := by
  have h₁ : ContDiff ℝ ∞ (fun z : Disk 2 => (‖z‖ ^ 2 - 1/4) • witnessNormal) :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).smul contDiff_const
  have h₂ (i : Fin 2) (v : Euclidean4) : ContDiff ℝ ∞ (fun z : Disk 2 => z i • v) :=
    (EuclideanSpace.proj i : Disk 2 →L[ℝ] ℝ).contDiff.smul contDiff_const
  exact witnessPoint_smooth.comp
    (((h₁.add (h₂ 0 (axis 1))).add (h₂ 1 (axis 2))).contMDiff.prodMk contMDiff_const)

private def coord (i : Fin 2) : Euclidean4 →L[ℝ] ℝ :=
  if i = 0 then witnessCoord 1 else witnessCoord 2

private theorem coord_modelPoint (i : Fin 2) (z : Disk 2) : coord i (modelPoint z) = z i := by
  fin_cases i <;>
    simp [coord, modelPoint, axis, witnessNormal, witnessCoord]

private theorem model_level : boundaryWitnessNeat.ρ ∘ modelMap = fun z => ‖z‖ ^ 2 - 1/4 := by
  funext z
  change witnessCoord 0 (modelPoint z) = ‖z‖ ^ 2 - 1/4
  simp [modelPoint, axis, witnessNormal, witnessCoord]

private theorem modelMap_injective : Injective modelMap := by
  intro x y h
  apply PiLp.ext
  intro i
  have hxy := congrArg (fun a : W witnessU => coord i a.val.1) h
  change coord i (modelPoint x) = coord i (modelPoint y) at hxy
  simpa only [coord_modelPoint] using hxy

private theorem modelMap_rank (z : Disk 2) :
    Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel modelMap z) := by
  intro x y h
  change (x : Disk 2) = (y : Disk 2)
  apply PiLp.ext
  intro i
  let F (w : W witnessU) := coord i w.val.1
  have hF : ContMDiff nativeModel 𝓘(ℝ) ∞ F := (coord i).contDiff.contMDiff.comp
    (contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen witnessU)))
  have he : F ∘ modelMap = (EuclideanSpace.proj i : Disk 2 →L[ℝ] ℝ) :=
    funext fun z => coord_modelPoint i z
  have hc := mfderiv_comp z (hF.mdifferentiableAt (by simp))
    (modelMap_smooth.mdifferentiableAt (by simp))
  rw [he,mfderiv_eq_fderiv,(EuclideanSpace.proj i : Disk 2 →L[ℝ] ℝ).fderiv] at hc
  have hx := congrArg (fun L : Disk 2 →L[ℝ] ℝ => L x) hc
  have hy := congrArg (fun L : Disk 2 →L[ℝ] ℝ => L y) hc
  exact hx.trans ((congrArg (mfderiv nativeModel 𝓘(ℝ) F (modelMap z)) h).trans hy.symm)

private theorem modelMap_inside (z : Disk 2) : modelMap z ∈ interiorStratum witnessU := by
  apply I3StrictLower.interiorStratum_of_depth
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 / 2 : ℝ) < 1
    norm_num

private theorem model_planar_radial (z : Disk 2) (hz : ‖z‖ = 1/2) :
    fderiv ℝ (boundaryWitnessNeat.ρ ∘ modelMap) z z ≠ 0 := by
  have hnorm : ContDiff ℝ ∞ (fun w : Disk 2 => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  have hD := ((hnorm.differentiable (by simp) z).hasFDerivAt.sub_const (1/4 : ℝ)).fderiv
  rw [model_level,hD,fderiv_norm_sq_apply]
  norm_num [hz]


private theorem model_zero_iff (z : Disk 2) :
    boundaryWitnessNeat.ρ (modelMap z) = boundaryWitnessNeat.c ↔ ‖z‖ = 1/2 := by
  change (boundaryWitnessNeat.ρ ∘ modelMap) z = 0 ↔ _
  rw [model_level]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    norm_num [h]

private theorem model_regular (z : Disk 2)
    (h : boundaryWitnessNeat.ρ (modelMap z) = boundaryWitnessNeat.c) :
    fderiv ℝ (boundaryWitnessNeat.ρ ∘ modelMap) z ≠ 0 := by
  intro h0
  exact model_planar_radial z ((model_zero_iff z).mp h) (by rw [h0,ContinuousLinearMap.zero_apply])

private def cutWitnessInput :
    DGP.AdmittedDisk boundaryWitnessNeat univ (interiorStratum witnessU) (Disk 2) where
  seed := modelMap
  continuous := modelMap_smooth.continuous.continuousOn
  band := fun _ _ => mem_univ _
  moving := fun z _ => modelMap_inside z
  r := 1/2
  r_pos := by norm_num
  r_lt_one := by norm_num
  collar_smooth := modelMap_smooth.contMDiffOn
  collar_inj := modelMap_injective.injOn
  collar_rank := by
    intro z hz
    rw [mfderivWithin_eq_mfderiv ((DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz).uniqueMDiffWithinAt)
      (modelMap_smooth.mdifferentiableAt (by simp))]
    exact modelMap_rank z
  collar_regular := by
    intro z hz he
    rw [fderivWithin_eq_fderiv (DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz)
      ((boundaryWitnessNeat.smooth.comp modelMap_smooth).contDiff.differentiable (by simp) z)]
    exact model_regular z he

def cutWitnessResult : DGP.RelativeDiskResult cutWitnessInput where
  read := modelMap
  smooth := modelMap_smooth.contMDiffOn
  injOn := modelMap_injective.injOn
  rank := by
    intro z hz
    rw [mfderivWithin_eq_mfderiv (DGP.disk_uniqueMDiff z hz)
      (modelMap_smooth.mdifferentiableAt (by simp))]
    exact modelMap_rank z
  regular := by
    intro z hz he
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_convex (convex_closedBall (0 : Disk 2) 1)
      ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩ z hz)
      ((boundaryWitnessNeat.smooth.comp modelMap_smooth).contDiff.differentiable (by simp) z)]
    exact model_regular z he
  radius := 3/4
  thin := by change (1:ℝ)/2 < 3/4; norm_num
  radius_lt_one := by norm_num
  exact_shell := fun _ _ => rfl
  phase := ⟨fun z => modelMap z.2.val,modelMap_smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩
  phase_zero := fun _ => rfl
  phase_one := fun _ => rfl
  phase_rel := fun _ _ _ => rfl
  phase_band := fun _ => mem_univ _
  phase_moving := fun _ z _ => modelMap_inside z

private theorem witness_window_level :
    {z | z ∈ ball (0 : Disk 2) (3/4) ∧ boundaryWitnessNeat.ρ (modelMap z) = boundaryWitnessNeat.c} =
      sphere (0 : Disk 2) (1/2) := by
  ext z
  simp only [mem_setOf_eq,mem_ball_zero_iff,mem_sphere_zero_iff_norm,model_zero_iff]
  exact ⟨And.right,fun h => ⟨by rw [h]; norm_num,h⟩⟩

private theorem witness_inside :
    Schoenflies.inside {z | z ∈ ball (0 : Disk 2) (3/4) ∧ boundaryWitnessNeat.ρ (modelMap z) = boundaryWitnessNeat.c} =
      ball (0 : Disk 2) (1/2) := by
  rw [witness_window_level]
  simpa using (image_ball_eq_inside_image_sphere (Homeomorph.refl (Disk 2)) 0 (by norm_num : (0:ℝ) < 1/2)).symm

def cutWitnessCircle : InteriorCutCircle boundaryWitnessNeat cutWitnessResult.read where
  window := ball 0 (3/4)
  open_window := isOpen_ball
  window_in_disk := ball_subset_ball (by norm_num)
  compact_level := by
    change IsCompact {z | z ∈ ball (0 : Disk 2) (3/4) ∧ boundaryWitnessNeat.ρ (modelMap z) = boundaryWitnessNeat.c}
    rw [witness_window_level]
    exact isCompact_sphere _ _
  connected_level := by
    change IsConnected {z | z ∈ ball (0 : Disk 2) (3/4) ∧ boundaryWitnessNeat.ρ (modelMap z) = boundaryWitnessNeat.c}
    rw [witness_window_level]
    have hDim : 1 < Module.rank ℝ (Disk 2) := by
      rw [← Module.finrank_eq_rank]
      norm_num [Disk]
    exact isConnected_sphere hDim 0 (by norm_num)
  inside_in_disk := by
    rw [show cutWitnessResult.read = modelMap from rfl,witness_inside,closure_ball _ (by norm_num)]
    exact closedBall_subset_ball (by norm_num)
  inside_clear := by
    rw [show cutWitnessResult.read = modelMap from rfl,witness_inside]
    intro z hz he
    exact ((mem_ball_zero_iff.mp hz).ne ((model_zero_iff z).mp he))

/-- Positive test of the exact producer, with a selected compact internal contour. -/
theorem cut_witness_produces_interior_request :
    ∃ (mode : Mode) (Q : InteriorDiskRequest univ witnessTail boundaryWitnessNeat mode),
      Q.seed '' cutDisk = cutWitnessResult.read '' cutWitnessCircle.closedCut ∧
      Q.seed '' cutCircle = cutWitnessResult.read '' sphere 0 (1/2) := by
  obtain ⟨mode,Q,hD,hC⟩ := interior_request_of_actual_circle_cut cutWitnessResult
    isOpen_univ Subset.rfl cutWitnessCircle
  have hEq : {z | z ∈ cutWitnessCircle.window ∧ boundaryWitnessNeat.ρ (cutWitnessResult.read z) =
      boundaryWitnessNeat.c} = sphere 0 (1/2) := witness_window_level
  exact ⟨mode,Q,hD,hC.trans (congrArg (fun s => cutWitnessResult.read '' s) hEq)⟩

theorem cut_witness_has_literal_exchange_result :
    ∃ M : InteriorExchange univ boundaryWitnessNeat,
      M.site.disk = cutWitnessResult.read '' cutWitnessCircle.closedCut ∧ Nonempty M.Result := by
  obtain ⟨mode,Q,M,_,_,hS,hQ⟩ := interior_exchange_of_actual_circle_cut cutWitnessResult
    isOpen_univ Subset.rfl cutWitnessCircle isOpen_univ (subset_univ _) Subset.rfl
  exact ⟨M,hS.trans hQ,M.result_nonempty⟩

end Poincare4D.H1.Handle.I3C
