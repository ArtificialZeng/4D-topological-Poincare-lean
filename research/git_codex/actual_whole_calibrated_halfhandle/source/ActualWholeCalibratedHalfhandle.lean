import WholeHalfHandleBase
import WholeHalfHandleParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeCalibratedHalfhandle
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualCompensatedRetainedFoot

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- One whole original bottom tube, one actual compact collar, and one global
scalar retiming. The saved original chart is retained for later smooth consumers. -/
structure BottomWholeCalibratedHalfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (_H : RetainedHalfspaceChart C R.function (bottom (U:Set P))) where
  base : WholeHalfHandleBase C
  collar : BottomCompactCollar R base.map
  parameters : WholeHalfHandleParameters (fun t => R.bottom_function (T.center t))
    collar.width C.width base.radius

structure TopWholeCalibratedHalfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (_H : RetainedHalfspaceChart C R.function (top (U:Set P))) where
  base : WholeHalfHandleBase C
  collar : TopCompactCollar R base.map
  parameters : WholeHalfHandleParameters (fun t => R.top_function (T.center t))
    collar.width C.width base.radius

/-- Construct the whole bottom half-handle from original data and the signed
original derivatives; no desired map, retiming, collar or range proof is input. -/
theorem exists_original_bottom_whole_calibrated_halfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    Nonempty (BottomWholeCalibratedHalfhandle R C H) := by
  obtain ⟨B⟩ := exists_whole_halfhandle_base C
  obtain ⟨L⟩ := exists_original_bottom_compact_collar R B.map B.closed_embedding.continuous
  have hh : ContDiff ℝ ∞ (fun t => R.bottom_function (T.center t)) :=
    (R.data.bottom_smooth.comp T.smooth).contDiff
  obtain ⟨Q⟩ := exists_whole_halfhandle_parameters hh hd0 hd1
    L.width L.width_pos C.width C.width_pos B.radius
  exact ⟨⟨B,L,Q⟩⟩

theorem exists_original_top_whole_calibrated_halfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    Nonempty (TopWholeCalibratedHalfhandle R C H) := by
  obtain ⟨B⟩ := exists_whole_halfhandle_base C
  obtain ⟨L⟩ := exists_original_top_compact_collar R B.map B.closed_embedding.continuous
  have hh : ContDiff ℝ ∞ (fun t => R.top_function (T.center t)) :=
    (R.data.top_smooth.comp T.smooth).contDiff
  obtain ⟨Q⟩ := exists_whole_halfhandle_parameters hh hd0 hd1
    L.width L.width_pos C.width C.width_pos B.radius
  exact ⟨⟨B,L,Q⟩⟩

variable {R}
namespace BottomWholeCalibratedHalfhandle
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

def map (F : BottomWholeCalibratedHalfhandle R C H) :
    WholeHalfHandleDomain F.base.radius → CappedCylinder (U:Set P) :=
  F.collar.map ∘ F.parameters.map

def base_point (F : BottomWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) : P := F.base.map (F.parameters.map q).1

theorem closed_embedding (F : BottomWholeCalibratedHalfhandle R C H) :
    IsClosedEmbedding F.map :=
  (F.collar.closed_embedding F.base.closed_embedding).comp F.parameters.closed_embedding

theorem native_base (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 = F.base_point q := F.collar.native_base _

theorem base_original_range (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    F.base_point q ∈ range C.neat.map := F.base.original_range ⟨_,rfl⟩

theorem native_base_range (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 ∈ range C.neat.map := by
  rw [F.native_base]
  exact F.base_original_range q

theorem native_time (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    ((F.map q).val.2:ℝ) = F.parameters.width*(q.2:ℝ) := by
  rw [map,Function.comp_apply,F.collar.native_time,F.parameters.native_normal]
  field_simp [F.collar.width_pos.ne']

theorem zero (F : BottomWholeCalibratedHalfhandle R C H) (z) :
    F.map (z,0) = bottom (U:Set P) (F.base.map z) := by
  rw [map,Function.comp_apply,F.parameters.axis,F.collar.zero]

theorem zero_original (F : BottomWholeCalibratedHalfhandle R C H) (z) :
    F.map (z,0) = bottom (U:Set P)
      (C.neat.map (NeatTubeAmbientChart.tubeDomainInclusion F.base.radius_le z)) := by
  rw [F.zero,F.base.original_formula]

theorem in_neighborhood (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    F.map q ∈ R.data.bottom_neighborhood := F.collar.in_neighborhood _

theorem height (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    R.function (F.map q) = R.bottom_function (F.base_point q) +
      F.parameters.width*(q.2:ℝ) := by
  rw [map,Function.comp_apply,F.collar.height,F.parameters.native_normal]
  unfold base_point
  field_simp [F.collar.width_pos.ne']

theorem mem_bottom_iff (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    F.map q ∈ range (bottom (U:Set P)) ↔ (q.2:ℝ)=0 := by
  rw [map,Function.comp_apply,F.collar.mem_bottom]
  rw [Subtype.ext_iff,F.parameters.native_normal]
  change (F.parameters.width/F.collar.width)*(q.2:ℝ)=0 ↔ (q.2:ℝ)=0
  exact mul_eq_zero.trans (or_iff_right (div_ne_zero F.parameters.width_pos.ne'
    F.collar.width_pos.ne'))

theorem not_top (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    F.map q ∉ range (top (U:Set P)) := F.collar.not_top _

/-- Both entire attached five-dimensional feet have the original height a. -/
theorem attached_foot_height (F : BottomWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) {c : ℝ} (hc : c=0 ∨ c=1)
    (hqt : (q.1.1:ℝ)=c) : R.function (F.map q) = a := by
  have hwindow : |((F.parameters.map q).1.1:ℝ)-c| < C.width := by
    rw [F.parameters.scalar_formula,hqt]
    exact F.parameters.endpoint_window c hc q.2
  calc
    R.function (F.map q) = R.bottom_function (F.base_point q) +
      F.parameters.width*(q.2:ℝ) := F.height q
    _ = R.bottom_function (T.center ((F.parameters.map q).1.1:ℝ)) +
      F.parameters.width*(q.2:ℝ) := by
      rw [base_point,F.base.endpoint_readout _ hc hwindow]
    _ = R.bottom_function (T.center c) := by
      rw [F.parameters.scalar_formula,hqt]
      exact F.parameters.endpoint_height c hc q.2
    _ = a := original_axis_foot_level C hc

theorem feet_height (F : BottomWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius)
    (hq : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1) : R.function (F.map q) = a := by
  rcases hq with hq | hq
  · exact F.attached_foot_height q (Or.inl rfl) hq
  · exact F.attached_foot_height q (Or.inr rfl) hq
end BottomWholeCalibratedHalfhandle

namespace TopWholeCalibratedHalfhandle
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

def map (F : TopWholeCalibratedHalfhandle R C H) :
    WholeHalfHandleDomain F.base.radius → CappedCylinder (U:Set P) :=
  F.collar.map ∘ F.parameters.map

def base_point (F : TopWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) : U := F.base.map (F.parameters.map q).1

theorem closed_embedding (F : TopWholeCalibratedHalfhandle R C H) :
    IsClosedEmbedding F.map :=
  (F.collar.closed_embedding F.base.closed_embedding).comp F.parameters.closed_embedding

theorem native_base (F : TopWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 = (F.base_point q).val := F.collar.native_base _

theorem base_original_range (F : TopWholeCalibratedHalfhandle R C H) (q) :
    F.base_point q ∈ range C.neat.map := F.base.original_range ⟨_,rfl⟩

theorem native_base_range (F : TopWholeCalibratedHalfhandle R C H) (q) :
    ∃ x ∈ range C.neat.map, (F.map q).val.1 = x.val :=
  ⟨F.base_point q,F.base_original_range q,F.native_base q⟩

theorem native_time (F : TopWholeCalibratedHalfhandle R C H) (q) :
    ((F.map q).val.2:ℝ) = 1-F.parameters.width*(q.2:ℝ) := by
  rw [map,Function.comp_apply,F.collar.native_time,F.parameters.native_normal]
  field_simp [F.collar.width_pos.ne']

theorem zero (F : TopWholeCalibratedHalfhandle R C H) (z) :
    F.map (z,0) = top (U:Set P) (F.base.map z) := by
  rw [map,Function.comp_apply,F.parameters.axis,F.collar.zero]

theorem zero_original (F : TopWholeCalibratedHalfhandle R C H) (z) :
    F.map (z,0) = top (U:Set P)
      (C.neat.map (NeatTubeAmbientChart.tubeDomainInclusion F.base.radius_le z)) := by
  rw [F.zero,F.base.original_formula]

theorem in_neighborhood (F : TopWholeCalibratedHalfhandle R C H) (q) :
    F.map q ∈ R.data.top_neighborhood := F.collar.in_neighborhood _

theorem height (F : TopWholeCalibratedHalfhandle R C H) (q) :
    R.function (F.map q) = R.top_function (F.base_point q) +
      F.parameters.width*(q.2:ℝ) := by
  rw [map,Function.comp_apply,F.collar.height,F.parameters.native_normal]
  unfold base_point
  field_simp [F.collar.width_pos.ne']

theorem mem_top_iff (F : TopWholeCalibratedHalfhandle R C H) (q) :
    F.map q ∈ range (top (U:Set P)) ↔ (q.2:ℝ)=0 := by
  rw [map,Function.comp_apply,F.collar.mem_top]
  rw [Subtype.ext_iff,F.parameters.native_normal]
  change (F.parameters.width/F.collar.width)*(q.2:ℝ)=0 ↔ (q.2:ℝ)=0
  exact mul_eq_zero.trans (or_iff_right (div_ne_zero F.parameters.width_pos.ne'
    F.collar.width_pos.ne'))

theorem not_bottom (F : TopWholeCalibratedHalfhandle R C H) (q) :
    F.map q ∉ range (bottom (U:Set P)) := F.collar.not_bottom _

theorem attached_foot_height (F : TopWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) {c : ℝ} (hc : c=0 ∨ c=1)
    (hqt : (q.1.1:ℝ)=c) : R.function (F.map q) = a := by
  have hwindow : |((F.parameters.map q).1.1:ℝ)-c| < C.width := by
    rw [F.parameters.scalar_formula,hqt]
    exact F.parameters.endpoint_window c hc q.2
  calc
    R.function (F.map q) = R.top_function (F.base_point q) +
      F.parameters.width*(q.2:ℝ) := F.height q
    _ = R.top_function (T.center ((F.parameters.map q).1.1:ℝ)) +
      F.parameters.width*(q.2:ℝ) := by
      rw [base_point,F.base.endpoint_readout _ hc hwindow]
    _ = R.top_function (T.center c) := by
      rw [F.parameters.scalar_formula,hqt]
      exact F.parameters.endpoint_height c hc q.2
    _ = a := original_axis_foot_level C hc

theorem feet_height (F : TopWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius)
    (hq : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1) : R.function (F.map q) = a := by
  rcases hq with hq | hq
  · exact F.attached_foot_height q (Or.inl rfl) hq
  · exact F.attached_foot_height q (Or.inr rfl) hq
end TopWholeCalibratedHalfhandle
end Poincare4D.ActualWholeCalibratedHalfhandle
