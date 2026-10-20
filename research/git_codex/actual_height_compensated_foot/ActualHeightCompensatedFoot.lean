import WholeFootBaseBox

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualHeightCompensatedFoot
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {U : Opens P} (R : OriginalRealization U)

/-- A produced corrected foot on the original bottom. The actual fixed
compact base, native collar and parameter change are constructed in order,
not supplied as hypotheses to the existence theorem. -/
structure BottomCompensatedFoot {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {a : ℝ} (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x∈retained {y | a≤R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P))) (c : ℝ) where
  base : WholeFootBase C H c
  collar : BottomCompactCollar R base.base
  parameters : CompensatedParameters (fun t => R.bottom_function (T.center t))
    c base.width collar.width base.radius

structure TopCompensatedFoot {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {a : ℝ} (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x∈retained {y | a≤R.function y}})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P))) (c : ℝ) where
  base : WholeFootBase C H c
  collar : TopCompactCollar R base.base
  parameters : CompensatedParameters (fun t => R.top_function (T.center t))
    c base.width collar.width base.radius

theorem exists_original_bottom_compensated_foot
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x∈retained {y | a≤R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (c : ℝ) (hc : c=0 ∨ c=1)
    (hd : deriv (fun t => R.bottom_function (T.center t)) c ≠ 0) :
    Nonempty (BottomCompensatedFoot R C H c) := by
  obtain ⟨B⟩ := exists_whole_foot_base C H c hc
  obtain ⟨L⟩ := exists_original_bottom_compact_collar R B.base B.closed_embedding.continuous
  have hh : ContDiff ℝ ∞ (fun t => R.bottom_function (T.center t)) :=
    (R.data.bottom_smooth.comp T.smooth).contDiff
  obtain ⟨Q⟩ := exists_compensated_parameters hh c hd B.width B.width_pos
    L.width L.width_pos B.radius
  exact ⟨⟨B,L,Q⟩⟩

theorem exists_original_top_compensated_foot
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x∈retained {y | a≤R.function y}})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (c : ℝ) (hc : c=0 ∨ c=1)
    (hd : deriv (fun t => R.top_function (T.center t)) c ≠ 0) :
    Nonempty (TopCompensatedFoot R C H c) := by
  obtain ⟨B⟩ := exists_whole_foot_base C H c hc
  obtain ⟨L⟩ := exists_original_top_compact_collar R B.base B.closed_embedding.continuous
  have hh : ContDiff ℝ ∞ (fun t => R.top_function (T.center t)) :=
    (R.data.top_smooth.comp T.smooth).contDiff
  obtain ⟨Q⟩ := exists_compensated_parameters hh c hd B.width B.width_pos
    L.width L.width_pos B.radius
  exact ⟨⟨B,L,Q⟩⟩

variable {R}

namespace BottomCompensatedFoot
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U:Set P) x∈retained {y | a≤R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))} {c : ℝ}

def map (F : BottomCompensatedFoot R C H c) :
    InwardFootBox c F.parameters.width F.base.radius→CappedCylinder (U:Set P) :=
  F.collar.map ∘ F.parameters.map

theorem closed_embedding (F : BottomCompensatedFoot R C H c) :
    IsClosedEmbedding F.map :=
  (F.collar.closed_embedding F.base.closed_embedding).comp F.parameters.closed_embedding

theorem native_base (F : BottomCompensatedFoot R C H c) (q) :
    (F.map q).val.1=H.chart
      ((F.parameters.scalar ((q.1.1:ℝ),(q.2:ℝ))).1,(q.1.2:FootNormal)) := by
  rw [map,Function.comp_apply,F.collar.native_base,F.base.formula,
    F.parameters.scalar_formula,F.parameters.normal]

theorem native_time (F : BottomCompensatedFoot R C H c) (q) :
    ((F.map q).val.2:ℝ)=(q.2:ℝ) := by
  rw [map,Function.comp_apply,F.collar.native_time,F.parameters.native_normal]
  field_simp [F.collar.width_pos.ne']

theorem in_neighborhood (F : BottomCompensatedFoot R C H c) (q) :
    F.map q∈R.data.bottom_neighborhood := F.collar.in_neighborhood _

theorem height (F : BottomCompensatedFoot R C H c) (q) :
    R.function (F.map q)=R.bottom_function (T.center (q.1.1:ℝ)) := by
  rw [map,Function.comp_apply,F.collar.height,F.base.readout]
  exact F.parameters.height q

theorem axis (F : BottomCompensatedFoot R C H c) (q) (hz : (q.2:ℝ)=0) :
    F.map q=bottom (U:Set P) (H.chart ((q.1.1:ℝ),(q.1.2:FootNormal))) := by
  have hb := (F.parameters.axis q hz).1
  apply Subtype.ext
  apply Prod.ext
  · change (F.map q).val.1=H.chart ((q.1.1:ℝ),(q.1.2:FootNormal))
    rw [map,Function.comp_apply,F.collar.native_base,F.base.formula,hb,
      F.parameters.normal]
  · apply Subtype.ext
    change ((F.map q).val.2:ℝ)=0
    rw [F.native_time,hz]

theorem not_top (F : BottomCompensatedFoot R C H c) (q) :
    F.map q∉range (top (U:Set P)) := F.collar.not_top _

end BottomCompensatedFoot

namespace TopCompensatedFoot
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x∈retained {y | a≤R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))} {c : ℝ}

def map (F : TopCompensatedFoot R C H c) :
    InwardFootBox c F.parameters.width F.base.radius→CappedCylinder (U:Set P) :=
  F.collar.map ∘ F.parameters.map

theorem closed_embedding (F : TopCompensatedFoot R C H c) :
    IsClosedEmbedding F.map :=
  (F.collar.closed_embedding F.base.closed_embedding).comp F.parameters.closed_embedding

theorem native_base (F : TopCompensatedFoot R C H c) (q) :
    (F.map q).val.1=(H.chart
      ((F.parameters.scalar ((q.1.1:ℝ),(q.2:ℝ))).1,(q.1.2:FootNormal))).val := by
  rw [map,Function.comp_apply,F.collar.native_base,F.base.formula,
    F.parameters.scalar_formula,F.parameters.normal]

theorem native_time (F : TopCompensatedFoot R C H c) (q) :
    ((F.map q).val.2:ℝ)=1-(q.2:ℝ) := by
  rw [map,Function.comp_apply,F.collar.native_time,F.parameters.native_normal]
  field_simp [F.collar.width_pos.ne']

theorem in_neighborhood (F : TopCompensatedFoot R C H c) (q) :
    F.map q∈R.data.top_neighborhood := F.collar.in_neighborhood _

theorem height (F : TopCompensatedFoot R C H c) (q) :
    R.function (F.map q)=R.top_function (T.center (q.1.1:ℝ)) := by
  rw [map,Function.comp_apply,F.collar.height,F.base.readout]
  exact F.parameters.height q

theorem axis (F : TopCompensatedFoot R C H c) (q) (hz : (q.2:ℝ)=0) :
    F.map q=top (U:Set P) (H.chart ((q.1.1:ℝ),(q.1.2:FootNormal))) := by
  have hb := (F.parameters.axis q hz).1
  apply Subtype.ext
  apply Prod.ext
  · change (F.map q).val.1=(H.chart ((q.1.1:ℝ),(q.1.2:FootNormal))).val
    rw [map,Function.comp_apply,F.collar.native_base,F.base.formula,hb,
      F.parameters.normal]
  · apply Subtype.ext
    change ((F.map q).val.2:ℝ)=1
    rw [F.native_time,hz,sub_zero]

theorem not_bottom (F : TopCompensatedFoot R C H c) (q) :
    F.map q∉range (bottom (U:Set P)) := F.collar.not_bottom _

end TopCompensatedFoot
end Poincare4D.ActualHeightCompensatedFoot
