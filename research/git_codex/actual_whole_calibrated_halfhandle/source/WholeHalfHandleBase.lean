import ActualCompensatedRetainedFootLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeCalibratedHalfhandle
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer NeatTubeAmbientChart SourceSafeRetainedHalfspaceChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- A smaller radius of the same original whole tube. Its map and correction
are derived from C and are not supplied geometric certificates. -/
structure WholeHalfHandleBase {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ C.neat.radius
  radius_lt_width : radius < C.width

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem exists_whole_halfhandle_base
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S) :
    Nonempty (WholeHalfHandleBase C) := by
  let r := min C.neat.radius (C.width/2)
  exact ⟨⟨r,lt_min C.neat.radius_pos (half_pos C.width_pos),min_le_left _ _,
    (min_le_right _ _).trans_lt (half_lt_self C.width_pos)⟩⟩

namespace WholeHalfHandleBase
variable {D : Set M} {p q : M} {T : RegularArcTube D p q}
  {f : M → ℝ} {a : ℝ} {S : Set M} {C : CollaredNeatTube T f a S}

def tube (B : WholeHalfHandleBase C) : NeatTube T f a S :=
  NeatTubeAmbientChart.restrictRadius C.neat B.radius B.radius_pos B.radius_le

def map (B : WholeHalfHandleBase C) : ClosedArcTubeDomain B.radius → M := B.tube.map

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem closed_embedding (B : WholeHalfHandleBase C) : IsClosedEmbedding B.map :=
  B.tube.embedding

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem formula (B : WholeHalfHandleBase C) (z : ClosedArcTubeDomain B.radius) :
    B.map z = T.chart (C.neat.correction ((z.1:ℝ),(z.2:Fin 3 → ℝ))) := rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem original_formula (B : WholeHalfHandleBase C) (z : ClosedArcTubeDomain B.radius) :
    B.map z = C.neat.map (tubeDomainInclusion B.radius_le z) := rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem original_range (B : WholeHalfHandleBase C) : range B.map ⊆ range C.neat.map :=
  restrictRadius_range_subset C.neat B.radius B.radius_pos B.radius_le

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem endpoint_readout (B : WholeHalfHandleBase C) (z : ClosedArcTubeDomain B.radius)
    {c : ℝ} (hc : c=0 ∨ c=1) (hz : |(z.1:ℝ)-c| < C.width) :
    f (B.map z) = f (T.center (z.1:ℝ)) := by
  have hv : ‖(z.2:Fin 3 → ℝ)‖ ≤ C.width := by
    have hv' : ‖(z.2:Fin 3 → ℝ)‖ ≤ B.radius := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.2.property
    exact hv'.trans B.radius_lt_width.le
  rw [B.formula]
  rcases hc with rfl | rfl
  · exact ((C.readout _ _ hv).1 (by simpa only [sub_zero] using hz)).2
  · exact ((C.readout _ _ hv).2 hz).2

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem chart_formula {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} {ι : M → X} (B : WholeHalfHandleBase C)
    (H : RetainedHalfspaceChart C g ι) (z : ClosedArcTubeDomain B.radius) :
    B.map z = H.chart ((z.1:ℝ),(z.2:Fin 3 → ℝ)) := by
  rw [H.formula,B.formula]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M] in
theorem chart_source {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} {ι : M → X} (B : WholeHalfHandleBase C)
    (H : RetainedHalfspaceChart C g ι) (z : ClosedArcTubeDomain B.radius) :
    ((z.1:ℝ),(z.2:Fin 3 → ℝ)) ∈ H.chart.source :=
  H.whole_source (tubeDomainInclusion B.radius_le z)

end WholeHalfHandleBase
end Poincare4D.ActualWholeCalibratedHalfhandle
