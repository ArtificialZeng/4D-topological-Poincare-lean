import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2EmbeddedJoiningArcs5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Embedded controlled extremal joining arcs avoiding countable smooth traces. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

section TraceEndpoint

variable {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- A point in an open set can be joined within that open set to a point
outside a countable smooth two-dimensional trace. This uses the Sard
dimension inequality in one actual manifold chart. -/
theorem w2_exists_nearby_endpoint_avoiding_trace
    {V Z : Set M} (hV : IsOpen V) (hZ : IsSmooth2DTrace5D Z)
    (p : M) (hp : p ∈ V) :
    ∃ (q : M) (γ : Path p q), q ∉ Z ∧ ∀ t, γ t ∈ V := by
  let e := chartAt Euc5 p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc5)) (n := ∞) p
  have hsrc : p ∈ e.source := mem_chart_source Euc5 p
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have heV : e p ∈ e.target ∩ e.symm ⁻¹' V := ⟨e.map_source hsrc,by
    change e.symm (e p) ∈ V
    rw [e.left_inv hsrc]
    exact hp⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO _ heV
  obtain ⟨ι,hcnt,s,φ,hφ,hcov⟩ := hZ
  letI : Countable ι := hcnt
  let A : ι → Set Euc5 := fun i => (e ∘ φ i) '' (s i ∩ (φ i) ⁻¹' e.source)
  have hnull : ∀ i, volume (A i) = 0 := fun i =>
    volume_image_eq_zero_of_lt (by norm_num : 2 < 5)
      (differentiableOn_chart_comp_of_mdifferentiableOn he (hφ i))
  have hnullU : volume (⋃ i, A i) = 0 := measure_iUnion_null hnull
  have hballne : volume (Metric.ball (e p) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  obtain ⟨y,hy,hyn⟩ := Set.not_subset.mp (fun h : Metric.ball (e p) ε ⊆ ⋃ i, A i =>
    hballne (measure_mono_null h hnullU))
  let q := e.symm y
  have hqs : q ∈ e.source := e.map_target ((hball hy).1)
  have hqZ : q ∉ Z := by
    intro h
    obtain ⟨i,z,hz,heq⟩ := Set.mem_iUnion.mp (hcov h)
    have hy_eq : e (φ i z) = y := by rw [heq]; exact e.right_inv ((hball hy).1)
    exact hyn (Set.mem_iUnion.mpr ⟨i,z,⟨hz,by change φ i z ∈ e.source; rw [heq]; exact hqs⟩,hy_eq⟩)
  have hpath : IsPathConnected (e.symm '' Metric.ball (e p) ε) :=
    ((convex_ball (e p) ε).isPathConnected (Metric.nonempty_ball.2 hε)).image' (e.continuousOn_symm.mono fun _ hz => (hball hz).1)
  have hp_mem : p ∈ e.symm '' Metric.ball (e p) ε :=
    ⟨e p,Metric.mem_ball_self hε,e.left_inv hsrc⟩
  have hq_mem : q ∈ e.symm '' Metric.ball (e p) ε := ⟨y,hy,rfl⟩
  obtain ⟨γ,hγ⟩ := hpath.joinedIn p hp_mem q hq_mem
  refine ⟨q,γ,hqZ,fun t => ?_⟩
  obtain ⟨z,hz,heq⟩ := hγ t
  rw [←heq]
  exact (hball hz).2

end TraceEndpoint

section Extremal

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- All critical points except one form a closed countable smooth trace.
This follows from radial finiteness, not a transversality assumption. -/
theorem w2_other_critical_points_closed_trace
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (p : CappedInterior U) :
    let Z := {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w ≠ p}
    IsClosed Z ∧ IsSmooth2DTrace5D Z := by
  intro Z
  let I := Z
  have hlf : LocallyFinite (fun i : I => ({i.1} : Set (CappedInterior U))) := by
    intro w
    let V : Set (CappedInterior U) := {z | S.r_sm z.1 < S.r_sm w.1 + 1}
    have hV : IsOpen V := isOpen_lt (S.r_sm_continuous.comp continuous_subtype_val) continuous_const
    refine ⟨V,hV.mem_nhds (by change S.r_sm w.1 < S.r_sm w.1 + 1; linarith),?_⟩
    refine ((S.crit_in_sublevel_finite (S.r_sm w.1 + 1)).preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    obtain ⟨z,hz,hzV⟩ := hi
    have he : z = i.1 := hz
    change IsCriticalPt 5 (S.F_self ∘ Subtype.val) i.1 ∧ S.r_sm i.1.1 ≤ S.r_sm w.1 + 1
    rw [he] at hzV
    exact ⟨i.2.1,hzV.le⟩
  have heq : Z = ⋃ i : I, ({i.1} : Set (CappedInterior U)) := by
    ext x;constructor
    · intro hx; exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      have he : x = i.1 := hi
      exact he.symm ▸ i.2
  refine ⟨heq ▸ hlf.isClosed_iUnion (fun _ => isClosed_singleton), ?_⟩
  exact isSmooth2DTrace5D_of_countable (S.crit_countable.mono fun _ h => h.1)

/-- A controlled embedded arc from any given critical point into the lower
regular band, avoiding any prescribed closed countable smooth trace which
does not contain its initial point. All other critical points are also
avoided. -/
theorem w2_exists_embedded_bottom_join_avoiding
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    {Z : Set (CappedInterior U)} (hZ : IsClosed Z) (hTrace : IsSmooth2DTrace5D Z)
    (hpZ : p ∉ Z) :
    ∃ γ : ℝ → CappedInterior U,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1/4 : ℝ)) (5/4 : ℝ)) ∧
      γ 0 = p ∧ S.F_self (γ 1).1 < -(1/4 : ℝ) ∧
      Set.InjOn γ (Set.Icc (-(1/32 : ℝ)) (33/32 : ℝ)) ∧
      (∀ t ∈ Set.Icc (-(1/32 : ℝ)) (33/32 : ℝ),
        |S.r_sm (γ t).1 - S.r_sm p.1| < 1/2 ∧ γ t ∉ Z ∧
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) (γ t) → t = 0)) ∧
      (∀ t ∈ Set.Icc (-(1/32 : ℝ)) (33/32 : ℝ),
        ∀ (ch : OpenPartialHomeomorph (CappedInterior U) Euc5),
          ch ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) →
          γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
  let Zc : Set (CappedInterior U) := {w | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w ≠ p}
  obtain ⟨hZc,hZctrace⟩ := w2_other_critical_points_closed_trace S p
  let Bad := Z ∪ Zc
  have hBad : IsClosed Bad := hZ.union hZc
  have hBadtrace : IsSmooth2DTrace5D Bad := isSmooth2DTrace5D_union hTrace hZctrace
  have hpBad : p ∉ Bad := by
    intro h
    rcases h with h | h
    · exact hpZ h
    · exact h.2 rfl
  obtain ⟨q₀,α,hq₀,hα⟩ := w2_exists_controlled_join_below_zero S hδ p
  let V : Set (CappedInterior U) := {w | |S.r_sm w.1 - S.r_sm p.1| < 1 / 2}
  have hV : IsOpen V := isOpen_lt ((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs continuous_const
  let L : Set (CappedInterior U) := {w | S.F_self w.1 < -(1/4 : ℝ)}
  have hL : IsOpen L := isOpen_lt (S.F_self_continuous.comp continuous_subtype_val) continuous_const
  have hq₀V : q₀ ∈ V := by have ht := hα 1; rw [α.target] at ht; exact ht
  obtain ⟨q,β,hqBad,hβ⟩ := w2_exists_nearby_endpoint_avoiding_trace
    (hV.inter hL) hBadtrace q₀ ⟨hq₀V,hq₀⟩
  have hqL : q ∈ L := by
    have h := hβ 1
    rw [β.target] at h
    exact h.2
  have hpq : p ≠ q := fun he => (w2_not_critical_below_zero S q hqL) (he ▸ hp)
  let α' := α.trans β
  have hα' : ∀ t, α' t ∈ V := fun t => by
    change (α.trans β) t ∈ V
    rw [Path.trans_apply]
    split_ifs
    · exact hα _
    · exact (hβ _).1
  obtain ⟨γ,hsm,h0,h1,hVBad,hinj,himm⟩ :=
    w2_exists_smooth_embedded_arc_avoiding_2d_trace_5d hV hBad hBadtrace hpq hpBad hqBad α' hα'
  refine ⟨γ,hsm,h0,by rw [h1]; exact hqL,hinj,?_,himm⟩
  intro t ht
  have htV := hVBad t ht
  refine ⟨htV.1,fun h => htV.2 (Or.inl h),?_⟩
  intro hc
  have he : γ t = p := by
    by_contra hn
    exact htV.2 (Or.inr ⟨hc,hn⟩)
  exact hinj ht (by norm_num) (he.trans h0.symm)

#print axioms w2_exists_nearby_endpoint_avoiding_trace
#print axioms w2_other_critical_points_closed_trace
#print axioms w2_exists_embedded_bottom_join_avoiding

end Extremal
end Poincare4DModern.Outer
