import ActualCompensatedRetainedFoot

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCompensatedRetainedFoot
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualHeightCompensatedFoot

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

namespace BottomRetainedCompensatedFoot
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U:Set P) x ∈ RetainedClosedComponents.retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))} {c : ℝ}

def map (F : BottomRetainedCompensatedFoot R C H c) :
    InwardFootBox c F.width F.original.base.radius → CappedCylinder (U:Set P) :=
  F.original.map ∘ inwardFootBoxInclusion F.width_le

theorem closed_embedding (F : BottomRetainedCompensatedFoot R C H c) :
    IsClosedEmbedding F.map :=
  F.original.closed_embedding.comp (isClosedEmbedding_inwardFootBoxInclusion F.width_le)

theorem retained_iff (F : BottomRetainedCompensatedFoot R C H c) (q) :
    F.map q ∈ RetainedClosedComponents.retained {y | a ≤ R.function y} ↔
      (if c=0 then (q.1.1 : ℝ) ≤ 0 else 1 ≤ (q.1.1 : ℝ)) := F.retained q

theorem native_base (F : BottomRetainedCompensatedFoot R C H c) (q) :
    (F.map q).val.1 = H.chart
      ((F.original.parameters.scalar ((q.1.1:ℝ),(q.2:ℝ))).1,(q.1.2:FootNormal)) :=
  F.original.native_base _

theorem native_time (F : BottomRetainedCompensatedFoot R C H c) (q) :
    ((F.map q).val.2:ℝ) = (q.2:ℝ) := F.original.native_time _

theorem in_neighborhood (F : BottomRetainedCompensatedFoot R C H c) (q) :
    F.map q ∈ R.data.bottom_neighborhood := F.original.in_neighborhood _

theorem height (F : BottomRetainedCompensatedFoot R C H c) (q) :
    R.function (F.map q) = R.bottom_function (T.center (q.1.1:ℝ)) :=
  F.original.height _

theorem axis (F : BottomRetainedCompensatedFoot R C H c) (q) (hz : (q.2:ℝ)=0) :
    F.map q = bottom (U:Set P) (H.chart ((q.1.1:ℝ),(q.1.2:FootNormal))) :=
  F.original.axis _ hz

theorem scalar_source (F : BottomRetainedCompensatedFoot R C H c) (q : InwardFootBox c F.width F.original.base.radius) :
    ((q.1.1:ℝ),(q.2:ℝ)) ∈ F.original.parameters.scalar.source :=
  F.original.parameters.source (inwardFootBoxInclusion F.width_le q)

theorem chart_source (F : BottomRetainedCompensatedFoot R C H c) (q : InwardFootBox c F.width F.original.base.radius) :
    ((F.original.parameters.scalar ((q.1.1:ℝ),(q.2:ℝ))).1,(q.1.2:FootNormal)) ∈
      H.chart.source := by
  have hs := F.original.base.source
    ((F.original.parameters.map (inwardFootBoxInclusion F.width_le q)).1)
  rw [F.original.parameters.scalar_formula,F.original.parameters.normal] at hs
  exact hs

theorem not_top (F : BottomRetainedCompensatedFoot R C H c) (q) :
    F.map q ∉ range (top (U:Set P)) := F.original.not_top _
end BottomRetainedCompensatedFoot

namespace TopRetainedCompensatedFoot
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x ∈ RetainedClosedComponents.retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))} {c : ℝ}

def map (F : TopRetainedCompensatedFoot R C H c) :
    InwardFootBox c F.width F.original.base.radius → CappedCylinder (U:Set P) :=
  F.original.map ∘ inwardFootBoxInclusion F.width_le

theorem closed_embedding (F : TopRetainedCompensatedFoot R C H c) :
    IsClosedEmbedding F.map :=
  F.original.closed_embedding.comp (isClosedEmbedding_inwardFootBoxInclusion F.width_le)

theorem retained_iff (F : TopRetainedCompensatedFoot R C H c) (q) :
    F.map q ∈ RetainedClosedComponents.retained {y | a ≤ R.function y} ↔
      (if c=0 then (q.1.1 : ℝ) ≤ 0 else 1 ≤ (q.1.1 : ℝ)) := F.retained q

theorem native_base (F : TopRetainedCompensatedFoot R C H c) (q) :
    (F.map q).val.1 = (H.chart
      ((F.original.parameters.scalar ((q.1.1:ℝ),(q.2:ℝ))).1,(q.1.2:FootNormal))).val :=
  F.original.native_base _

theorem native_time (F : TopRetainedCompensatedFoot R C H c) (q) :
    ((F.map q).val.2:ℝ) = 1-(q.2:ℝ) := F.original.native_time _

theorem in_neighborhood (F : TopRetainedCompensatedFoot R C H c) (q) :
    F.map q ∈ R.data.top_neighborhood := F.original.in_neighborhood _

theorem height (F : TopRetainedCompensatedFoot R C H c) (q) :
    R.function (F.map q) = R.top_function (T.center (q.1.1:ℝ)) :=
  F.original.height _

theorem axis (F : TopRetainedCompensatedFoot R C H c) (q) (hz : (q.2:ℝ)=0) :
    F.map q = top (U:Set P) (H.chart ((q.1.1:ℝ),(q.1.2:FootNormal))) :=
  F.original.axis _ hz

theorem scalar_source (F : TopRetainedCompensatedFoot R C H c) (q : InwardFootBox c F.width F.original.base.radius) :
    ((q.1.1:ℝ),(q.2:ℝ)) ∈ F.original.parameters.scalar.source :=
  F.original.parameters.source (inwardFootBoxInclusion F.width_le q)

theorem chart_source (F : TopRetainedCompensatedFoot R C H c) (q : InwardFootBox c F.width F.original.base.radius) :
    ((F.original.parameters.scalar ((q.1.1:ℝ),(q.2:ℝ))).1,(q.1.2:FootNormal)) ∈
      H.chart.source := by
  have hs := F.original.base.source
    ((F.original.parameters.map (inwardFootBoxInclusion F.width_le q)).1)
  rw [F.original.parameters.scalar_formula,F.original.parameters.normal] at hs
  exact hs

theorem not_bottom (F : TopRetainedCompensatedFoot R C H c) (q) :
    F.map q ∉ range (bottom (U:Set P)) := F.original.not_bottom _
end TopRetainedCompensatedFoot
end Poincare4D.ActualCompensatedRetainedFoot
