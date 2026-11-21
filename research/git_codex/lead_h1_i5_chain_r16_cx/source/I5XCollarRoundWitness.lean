import I5XCollarSideInputs
import I5XCollarAssembly

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def modelDepth : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
private def axis (i : Fin 4) : Euclidean4 := EuclideanSpace.single i 1

private def modelPoint (z : Disk 2) : Euclidean4 :=
  (‖z‖ ^ 2 - 1) • witnessNormal + z 0 • axis 1 + z 1 • axis 2

private def modelMap (z : Disk 2) : W witnessU := witnessPoint (modelPoint z,modelDepth)

private theorem modelMap_smooth : ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ modelMap := by
  have h₁ : ContDiff ℝ ∞ (fun z : Disk 2 => (‖z‖ ^ 2 - 1) • witnessNormal) :=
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

private theorem model_level : boundaryWitnessNeat.ρ ∘ modelMap = fun z => ‖z‖ ^ 2 - 1 := by
  funext z
  change witnessCoord 0 (modelPoint z) = ‖z‖ ^ 2 - 1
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

private theorem model_planar_radial (z : Disk 2) (hz : ‖z‖ = 1) :
    fderiv ℝ (boundaryWitnessNeat.ρ ∘ modelMap) z z ≠ 0 := by
  have hnorm : ContDiff ℝ ∞ (fun w : Disk 2 => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  have hD := ((hnorm.differentiable (by simp) z).hasFDerivAt.sub_const (1 : ℝ)).fderiv
  rw [model_level,hD,fderiv_norm_sq_apply]
  simp [hz]

private def roundGenerator : I5C.EmbeddedFrontierCircle witnessTail univ where
  map := modelMap
  smooth := modelMap_smooth
  injOn := modelMap_injective.injOn
  in_frontier := by
    rintro _ ⟨z,hz,rfl⟩
    rw [neat_frontier_eq boundaryWitnessNeat]
    change (boundaryWitnessNeat.ρ ∘ modelMap) z = 0
    rw [model_level]
    change ‖z‖ ^ 2 - 1 = 0
    rw [mem_sphere_zero_iff_norm.mp hz]
    norm_num
  in_band := subset_univ _
  in_interior := by rintro _ ⟨z,_,rfl⟩; exact modelMap_inside z

private def roundAdmittedDisk :
    DGP.AdmittedDisk boundaryWitnessNeat univ (univ ∩ interiorStratum witnessU) (Disk 2) where
  seed := modelMap
  continuous := modelMap_smooth.continuous.continuousOn
  band := fun _ _ => mem_univ _
  moving := fun z _ => ⟨mem_univ _,modelMap_inside z⟩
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
    have hd := ((boundaryWitnessNeat.smooth.comp modelMap_smooth).contDiff.differentiable (by simp)) z
    rw [fderivWithin_eq_fderiv (DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz) hd]
    have heq : (boundaryWitnessNeat.ρ ∘ modelMap) z = 0 := he
    rw [model_level] at heq
    have hr : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    exact fun h => model_planar_radial z hr (DFunLike.congr_fun h z)

/-- A genuine one-generator collar in the standard neat cylinder. Its
physical-side constant input in this band is supplied by the side witness. -/
theorem i5CollaredGenerators_round_witness :
    Nonempty (DGP.I5CollaredGenerators boundaryWitnessNeat univ 1) := by
  let := witnessFrontier_simplyConnected
  refine ⟨{
    collar := fun _ => roundAdmittedDisk
    disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
    generator := fun _ => roundGenerator
    generates := normal_generates_of_subsingleton _ _ (fun _ => inferInstance)
    boundary := fun _ _ _ => rfl
    extend_smooth := fun _ => modelMap_smooth.contMDiffOn
    radial := fun _ z hz => model_planar_radial z (mem_sphere_zero_iff_norm.mp hz) }⟩

private def roundMarked : I5MarkedRegularCircle witnessTail univ where
  circle := roundGenerator
  tangent := by
    intro z hz v hv hzero
    exact modelMap_rank z (hzero.trans (map_zero _).symm)

private def roundMarkedContraction :
    (roundGenerator.loop.map continuous_subtype_val).Homotopy
      (Path.refl roundGenerator.base.val) where
  toFun z := modelMap ((1 - z.1.val) • I5C.circlePoint z.2 + z.1.val • I5C.circlePoint 0)
  continuous_toFun := by
    apply modelMap_smooth.continuous.comp
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (I5C.circlePoint_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  map_zero_left := by
    intro t
    change modelMap ((1 - (0 : ℝ)) • I5C.circlePoint t + (0 : ℝ) • I5C.circlePoint 0) =
      modelMap (I5C.circlePoint t)
    simp
  map_one_left := by
    intro t
    change modelMap ((1 - (1 : ℝ)) • I5C.circlePoint t + (1 : ℝ) • I5C.circlePoint 0) =
      modelMap (I5C.circlePoint 0)
    simp
  prop' := by
    intro t u hu
    have hread : I5C.circlePoint u = I5C.circlePoint 0 := by
      rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl
      · rfl
      · exact I5C.circlePoint_one
    change modelMap ((1 - t.val) • I5C.circlePoint u + t.val • I5C.circlePoint 0) =
      modelMap (I5C.circlePoint u)
    rw [hread, ← add_smul, sub_add_cancel, one_smul]

/-- The general assembly theorem produces a one-generator collar in the
standard cylinder from an actual regular trace and its interior contraction. -/
theorem i5CollaredGenerators_round_by_assembly :
    Nonempty (DGP.I5CollaredGenerators boundaryWitnessNeat univ 1) := by
  let := witnessFrontier_simplyConnected
  refine collared_generators_of_marked_frontier_circles boundaryWitnessNeat isOpen_univ
    (fun _ : Fin 1 => roundMarked) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (normal_generates_of_subsingleton _ _ (fun _ => inferInstance)) ?_
  exact fun _ => ⟨roundMarkedContraction, fun _ => ⟨mem_univ _, modelMap_inside _⟩⟩

end Poincare4D.H1.Handle.I5X
