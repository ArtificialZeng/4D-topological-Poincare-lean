import StageBoundaryLayersTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBoundaryLayers
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays

variable (T : LevelTree) (N : ℕ)

theorem positive_injective : InjOn (actualRay T N) {p | p.2 ≠ 0} :=
  ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds T N

theorem layer_closedEmbedding (t : I) (ht : t ≠ 0) :
    IsClosedEmbedding (layer T N t) := by
  apply (layer T N t).continuous.isClosedEmbedding
  intro a b h
  exact congrArg Prod.fst (positive_injective T N ht ht h)

theorem layers_disjoint (s t : I) (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t) :
    Disjoint (range (layer T N s)) (range (layer T N t)) := by
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  exact hst (congrArg Prod.snd (positive_injective T N hs ht hb.symm))

/-- On every actual nonzero ray, the whole root negative face is detected
by its ORIGINAL positive-boundary edge, not an assumed avoidance certificate. -/
theorem ray_negative_iff (a : PositiveBoundary T N) (t : I) (ht : t ≠ 0) :
    actualRay T N (a,t) ∈ negativeFace T N ↔ a ∈ edge T N := by
  constructor
  · intro hx
    rw [← actualRay_negative_range T N] at hx
    rcases hx with ⟨⟨b,s⟩,hb,h⟩ | hx
    · have hs : s ≠ 0 := by
        intro hs
        subst s
        rw [actualRay_zero] at h
        exact actualRay_away T N a t ht (h ▸ (actualProjection T N b).property)
      have he := positive_injective T N ht hs h.symm
      have hab : a = b := congrArg Prod.fst he
      rw [hab]
      exact hb.1
    · exact False.elim (actualRay_away T N a t ht (coreBoundary_subset_spine T N hx))
  · intro ha
    rw [← actualRay_negative_range T N]
    exact Or.inl ⟨(a,t),⟨ha,mem_univ _⟩,rfl⟩

theorem clock_pos {r s : I} (hr : 0 < r) (hrs : r ≤ s) (u : I) :
    0 < Icc.convexComb r s u := lt_of_lt_of_le hr (Icc.le_convexComb hrs u)

theorem clock_ne_zero {r s : I} (hr : 0 < r) (hrs : r ≤ s) (u : I) :
    Icc.convexComb r s u ≠ 0 := ne_of_gt (clock_pos hr hrs u)

theorem clock_injective {r s : I} (hrs : r < s) : Injective (Icc.convexComb r s) := by
  intro u v h
  apply Subtype.ext
  have he := congrArg (fun t : I => (t : ℝ)) h
  change (1-(u:ℝ))*(r:ℝ)+(u:ℝ)*(s:ℝ) = (1-(v:ℝ))*(r:ℝ)+(v:ℝ)*(s:ℝ) at he
  have hp : 0 < (s:ℝ)-(r:ℝ) := sub_pos.mpr hrs
  nlinarith

theorem clock_range {r s : I} (hrs : r < s) : range (Icc.convexComb r s) = Icc r s := by
  ext t
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨Icc.le_convexComb hrs.le u,Icc.convexComb_le hrs.le u⟩
  · intro ht
    have hden : 0 < (s:ℝ)-(r:ℝ) := sub_pos.mpr hrs
    let u : I := ⟨((t:ℝ)-(r:ℝ))/((s:ℝ)-(r:ℝ)),by
      constructor
      · exact div_nonneg (sub_nonneg.mpr ht.1) hden.le
      · exact (div_le_one hden).mpr (sub_le_sub_right (show (t:ℝ) ≤ (s:ℝ) from ht.2) (r:ℝ))⟩
    refine ⟨u,Subtype.ext ?_⟩
    change (1-(((t:ℝ)-(r:ℝ))/((s:ℝ)-(r:ℝ))))*(r:ℝ) +
      (((t:ℝ)-(r:ℝ))/((s:ℝ)-(r:ℝ)))*(s:ℝ) = (t:ℝ)
    field_simp
    ring

end Poincare4D.ActualStageBoundaryLayers
