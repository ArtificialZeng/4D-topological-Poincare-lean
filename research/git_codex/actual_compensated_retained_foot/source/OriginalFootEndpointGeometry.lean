import ActualHeightCompensatedFoot

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCompensatedRetainedFoot
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents

variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- The original axis and the actual closed foot disk give the endpoint level. -/
theorem original_axis_foot_level
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M}
    (C : CollaredNeatTube T f a S) {c : ℝ} (hc : c=0 ∨ c=1) :
    f (T.center c) = a := by
  let v : Metric.closedBall (0 : Fin 3 → ℝ) C.neat.radius :=
    ⟨0,Metric.mem_closedBall_self C.neat.radius_pos.le⟩
  rcases hc with rfl | rfl
  · have h := (C.neat.feet_level v).1
    change f (C.neat.map (⟨0,by constructor <;> norm_num⟩,v)) = a at h
    simpa only [v,C.neat.map_axis] using h
  · have h := (C.neat.feet_level v).2
    change f (C.neat.map (⟨1,by constructor <;> norm_num⟩,v)) = a at h
    simpa only [v,C.neat.map_axis] using h

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
/-- This is a true retained anchor, obtained from the actual whole-foot chart. -/
theorem original_chart_foot_anchor
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M}
    (C : CollaredNeatTube T f a S) {g : X → ℝ} {ι : M → X}
    (H : RetainedHalfspaceChart C g ι) {c : ℝ} (hc : c=0 ∨ c=1) :
    ι (H.chart (c,0)) ∈ retained {y : X | a ≤ g y} := by
  have hv : ‖(0 : Fin 3 → ℝ)‖ ≤ C.neat.radius := by
    simpa only [norm_zero] using C.neat.radius_pos.le
  rcases hc with rfl | rfl
  · exact ((H.initial 0 0 hv (by simpa using H.width_pos)).2.2).mpr le_rfl
  · exact ((H.terminal 1 0 hv (by simpa using H.width_pos)).2.2).mpr le_rfl

/-- Shrink a produced width to a closed interval on which the original
signed derivative gives the required strict monotonicity. -/
theorem exists_closed_endpoint_monotone_restriction {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hd0 : deriv h 0 < 0) (hd1 : 0 < deriv h 1)
    {c w : ℝ} (hc : c=0 ∨ c=1) (hw : 0 < w) :
    ∃ e : ℝ, 0 < e ∧ e ≤ w ∧
      (if c=0 then StrictAntiOn h (Icc (c-e) (c+e))
       else StrictMonoOn h (Icc (c-e) (c+e))) := by
  obtain ⟨d0,d1,hd0pos,hd1pos,hanti,hmono⟩ :=
    ActualCollaredRetainedHalfspace.exists_endpoint_monotone_widths hh hd0 hd1
  rcases hc with rfl | rfl
  · let e := min w (d0/2)
    have he : 0 < e := lt_min hw (half_pos hd0pos)
    have hed : e < d0 := (min_le_right _ _).trans_lt (half_lt_self hd0pos)
    refine ⟨e,he,min_le_left _ _,?_⟩
    simp only [ite_true]
    apply hanti.mono
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  · let e := min w (d1/2)
    have he : 0 < e := lt_min hw (half_pos hd1pos)
    have hed : e < d1 := (min_le_right _ _).trans_lt (half_lt_self hd1pos)
    refine ⟨e,he,min_le_left _ _,?_⟩
    simp only [one_ne_zero,ite_false]
    apply hmono.mono
    intro t ht
    constructor <;> linarith [ht.1,ht.2]

end Poincare4D.ActualCompensatedRetainedFoot
