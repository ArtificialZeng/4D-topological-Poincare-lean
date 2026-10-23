import MultiportNDRGeometry
import MultiportNDRAssembly

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualStageSpineRelativeCollapse FiniteKinkGeneratorTubes
variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (R : ℝ)
variable (hR : ExplicitFiniteGeneratorTubes.radius sign k < R)
variable (hscope : univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k)

def middleRadius : ℝ := (ExplicitFiniteGeneratorTubes.radius sign k + R)/2

include hR in
theorem radius_lt_middle : ExplicitFiniteGeneratorTubes.radius sign k < middleRadius sign k R := by
  dsimp [middleRadius]; linarith

include hR in
theorem middle_lt_radius : middleRadius sign k R < R := by
  dsimp [middleRadius]; linarith

theorem portChartCore :
    chartCore ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hR)
      (widePositiveChart sign k R hscope) = originalCore sign k := by
  apply congrArg Set.range
  funext z
  exact Subtype.ext (widePositiveChart_restrict sign k R hscope hR z
    (ExplicitFiniteGeneratorTubes.center sign k))

def portData : LocalNDR (PositiveBoundary sign) (originalCore sign k) := by
  let e := widePositiveChart sign k R hscope
  have he := isOpenEmbedding_widePositiveChart sign k R hscope
  have hRp := (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hR
  let D := chartNDR hRp (ExplicitFiniteGeneratorTubes.radius sign k) (middleRadius sign k R)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) (radius_lt_middle sign k R hR)
    (middle_lt_radius sign k R hR) e he
  have hA := portChartCore sign k R hR hscope
  exact
    { data :=
        { distance := D.distance
          motion := D.motion
          zero_iff := fun b => (D.zero_iff b).trans (by rw [hA])
          start := D.start
          fixed := fun t b hb => D.fixed t b (by rwa [hA])
          finish := fun b hb => by
            have hh := D.finish b hb
            change _ ∈ chartCore hRp (widePositiveChart sign k R hscope) at hh
            exact (Set.ext_iff.mp hA (D.motion (1,b))).mp hh }
      region := range e
      core_subset := by
        rw [←hA]
        rintro _ ⟨z,rfl⟩
        exact ⟨_,rfl⟩
      motion_mem := chartMotion_mapsTo hRp _ _ e he
      motion_outside := chartMotion_outside hRp _ _ e he
      distance_outside := chartDistance_outside hRp _ _ e he }

theorem port_motion (t : I) (z : loopCircle)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    (portData sign k R hR hscope).data.motion (t,originalPositiveTube sign k (z,w)) =
      originalPositiveTube sign k
        (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) t w) := by
  have heq (u : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
      widePositiveChart sign k R hscope
        (z,⟨u.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp u.2).trans_lt hR)⟩) =
        originalPositiveTube sign k (z,u) :=
    Subtype.ext (widePositiveChart_restrict sign k R hscope hR z u)
  rw [←heq w]
  change globalMotion _ _ _ _ _ (t,_) = _
  rw [globalMotion_chart,coordinateMotion_near _ _ _ (radius_lt_middle sign k R hR) _ _
    (mem_closedBall_zero_iff.mp w.2)]
  exact heq (radialClosedDisk _ t w)

theorem port_distance (z : loopCircle)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    ((portData sign k R hR hscope).data.distance (originalPositiveTube sign k (z,w)) : ℝ) =
      min (‖(w : Plane)‖ / ExplicitFiniteGeneratorTubes.radius sign k) 1 := by
  have heq : widePositiveChart sign k R hscope
        (z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hR)⟩) =
        originalPositiveTube sign k (z,w) :=
    Subtype.ext (widePositiveChart_restrict sign k R hscope hR z w)
  rw [←heq]
  change (globalDistance _ _ _ (widePositiveChart sign k R hscope) _ (_) : ℝ) = _
  rw [globalDistance_chart]
  rfl

theorem originalTube_mem_region (z : loopCircle)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    originalPositiveTube sign k (z,w) ∈ (portData sign k R hR hscope).region := by
  exact ⟨(z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hR)⟩),
    Subtype.ext (widePositiveChart_restrict sign k R hscope hR z w)⟩

def portSupport : Set (PositiveBoundary sign) :=
  compactTube (middleRadius sign k R) (middle_lt_radius sign k R hR)
    (widePositiveChart sign k R hscope)

theorem compact_portSupport : IsCompact (portSupport sign k R hR hscope) :=
  isCompact_compactTube _ _ _

theorem portSupport_disjoint_collar : Disjoint (portSupport sign k R hR hscope)
    {b | b.val ∈ range (FiniteChildOuterCollar.collar sign)} := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ hp
  exact wideBoundaryChart_avoids_collar sign k R hscope (closedCoordinateInclusion _ _ p) hp

theorem portMotion_support (t : I) (b : PositiveBoundary sign)
    (hb : b ∉ portSupport sign k R hR hscope) :
    (portData sign k R hR hscope).data.motion (t,b) = b :=
  globalMotion_far _ _ _ (radius_lt_middle sign k R hR) _ _ _ t b hb

#print axioms portData
end Poincare4D.ActualMultiportCoreNDR
