import AttachingCoreNDRData

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualStageSpineRelativeCollapse
open ActualReembeddingContract RelativeMappingCylinderCollapse

theorem actualAttachingCoreNDRTarget_holds : actualAttachingCoreNDRTarget := by
  intro n sign k
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  have hδ : 0 < δ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  obtain ⟨R,hR,hscope⟩ := exists_original_larger_radius sign k
  have hRp : 0 < R := hδ.trans hR
  let ρ := (δ+R)/2
  have hδρ : δ < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  let e := widePositiveChart sign k R hscope
  have he : IsOpenEmbedding e := isOpenEmbedding_widePositiveChart sign k R hscope
  have heq (z : loopCircle) (w : closedBall (0 : Plane) δ) :
      e (z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hR)⟩) =
        originalPositiveTube sign k (z,w) :=
    Subtype.ext (widePositiveChart_restrict sign k R hscope hR z w)
  have hA : chartCore hRp e = originalCore sign k := by
    apply congrArg Set.range
    funext z
    exact heq z (ExplicitFiniteGeneratorTubes.center sign k)
  let D0 := chartNDR hRp δ ρ hδ hδρ hρR e he
  let D : NDRData (PositiveBoundary sign) (originalCore sign k) :=
    { distance := D0.distance
      motion := D0.motion
      zero_iff := fun b => (D0.zero_iff b).trans (by rw [hA])
      start := D0.start
      fixed := fun t b hb => D0.fixed t b (by rwa [hA])
      finish := fun b hb => by simpa only [hA] using D0.finish b hb }
  refine ⟨D,?_,?_,compactTube ρ hρR e,isCompact_compactTube ρ hρR e,?_,?_⟩
  · intro t z w
    rw [←heq z w]
    change globalMotion hRp δ ρ e he (t,e _) = _
    rw [globalMotion_chart,coordinateMotion_near R δ ρ hδρ _ _ (mem_closedBall_zero_iff.mp w.2)]
    exact heq z (radialClosedDisk δ t w)
  · intro z w
    rw [←heq z w]
    change (globalDistance hRp δ hδ e he (e _) : ℝ) = _
    rw [globalDistance_chart]
    rfl
  · rw [disjoint_left]
    rintro _ ⟨p,rfl⟩ hp
    exact wideBoundaryChart_avoids_collar sign k R hscope (closedCoordinateInclusion ρ hρR p) hp
  · intro t b hb
    exact globalMotion_far hRp δ ρ hδρ hρR e he t b hb

#print axioms actualAttachingCoreNDRTarget_holds
end Poincare4D.ActualAttachingCoreNDR
