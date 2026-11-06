import OriginalMarkedTorusSmallNormalExclusionTarget
import OrigTorusInc
import CircleBoundaryParameter
import DifferentialGeometry.Analysis.Calculus.Sard

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Metric MeasureTheory
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (arcSplitLinear)
open ActualOriginalTorusCompactIncidence (unitTorus unitTorus_subset_source)
open ActualControlledBoundarySelfCleaning
  (boundaryCircle boundaryCircle_smooth boundaryCircle_mem_sphere boundaryCircle_covers)

/-- Both angle parameters are global. The image of the original chart on the
whole marked torus is exactly the range of this smooth map. -/
private theorem original_marked_torus_angle_map
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) :
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∃ q : ℝ × ℝ → ieSet T v,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) JFour ∞ q ∧
      range q = (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus := by
  let := lChartedSpace (ieFamily T v)
  let := lIsManifold (ieFamily T v)
  let c := ieMarkedChart T v hT j
  let phase : ℝ × ℝ → ℂ × ℂ := fun u => (boundaryCircle u.1,boundaryCircle u.2)
  have hPhase : ContDiff ℝ ∞ phase :=
    (boundaryCircle_smooth.comp contDiff_fst).prodMk (boundaryCircle_smooth.comp contDiff_snd)
  have hMem (u : ℝ × ℝ) : phase u ∈ unitTorus :=
    ⟨mem_sphere_zero_iff_norm.mp (boundaryCircle_mem_sphere _),
      mem_sphere_zero_iff_norm.mp (boundaryCircle_mem_sphere _)⟩
  have hRange : range phase = unitTorus := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      exact hMem u
    · intro z hz
      obtain ⟨a,_,ha⟩ := boundaryCircle_covers z.1 (mem_sphere_zero_iff_norm.mpr hz.1)
      obtain ⟨b,_,hb⟩ := boundaryCircle_covers z.2 (mem_sphere_zero_iff_norm.mpr hz.2)
      exact ⟨(a,b),Prod.ext ha hb⟩
  have hSrc := unitTorus_subset_source T hT v j
  refine ⟨c.toPartialEquiv ∘ phase,?_,?_⟩
  · exact contMDiffOn_univ.mp
      (c.contMDiffOn_toFun.comp hPhase.contMDiff.contMDiffOn (fun u _ => hSrc (hMem u)))
  · rw [range_comp,hRange]

/-- The projected torus has Haar measure zero in the three-dimensional normal
coordinate space, so every neighborhood contains an allowable normal value. -/
theorem originalMarkedTorusSmallNormalExclusionTarget_holds :
    originalMarkedTorusSmallNormalExclusionTarget := by
  intro T hT w v j Qt A ε hε
  let := lChartedSpace (ieFamily T v)
  let := lIsManifold (ieFamily T v)
  obtain ⟨q,hq,hRange⟩ := original_marked_torus_angle_map T hT v j
  let U := q ⁻¹' A.target
  have hU : IsOpen U := A.open_target.preimage hq.continuous
  let N : ℝ × ℝ → (Fin 3 → ℝ) := fun u => (arcSplitLinear (A.symm (q u))).2
  have hCoordinates : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ (A.symm ∘ q) U :=
    A.symm.contMDiffOn.comp hq.contMDiffOn (fun _ hu => hu)
  have hN : ContDiffOn ℝ ∞ N U :=
    (contDiff_snd.comp arcSplitLinear.contDiff).comp_contDiffOn hCoordinates.contDiffOn
  have hDim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (Fin 3 → ℝ) := by
    norm_num [Module.finrank_prod,Module.finrank_fin_fun]
  let μ : Measure (Fin 3 → ℝ) := Measure.addHaar
  have hNull : μ (N '' U) = 0 :=
    ContDiffOn.addHaar_image_eq_zero_of_finrank_lt μ hU (hN.of_le (by simp)) hDim
  let lift : (Fin 3 → ℝ) → ℂ × ℂ := fun n => arcSplitLinear.symm (0,n)
  have hLift : Continuous lift :=
    arcSplitLinear.symm.continuous.comp (continuous_const.prodMk continuous_id)
  let W := lift ⁻¹' ball (0 : ℂ × ℂ) ε
  have hW : IsOpen W := isOpen_ball.preimage hLift
  have hW0 : (0 : Fin 3 → ℝ) ∈ W := by
    change arcSplitLinear.symm (0,0) ∈ ball (0 : ℂ × ℂ) ε
    rw [show (0,0) = (0 : ℝ × (Fin 3 → ℝ)) from rfl, map_zero]
    exact mem_ball_self hε
  have hNot : ¬ W ⊆ N '' U := by
    intro h
    exact (ne_of_gt (hW.measure_pos μ ⟨0,hW0⟩)) (measure_mono_null h hNull)
  obtain ⟨n,hnW,hnOutside⟩ := not_subset.mp hNot
  refine ⟨n,mem_ball_zero_iff.mp hnW,?_⟩
  intro x hx hxQt he
  have hxRange : A x ∈ range q := by
    rw [hRange]
    exact hxQt
  obtain ⟨u,hu⟩ := hxRange
  have huU : u ∈ U := by
    change q u ∈ A.target
    rw [hu]
    exact A.map_source hx
  apply hnOutside
  refine ⟨u,huU,?_⟩
  calc
    N u = (arcSplitLinear (A.symm (A x))).2 :=
      congrArg (fun y : ieSet T v => (arcSplitLinear (A.symm y)).2) hu
    _ = (arcSplitLinear x).2 :=
      congrArg (fun z : ℂ × ℂ => (arcSplitLinear z).2) (A.left_inv hx)
    _ = n := he

end Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion

#print axioms Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion.originalMarkedTorusSmallNormalExclusionTarget_holds
