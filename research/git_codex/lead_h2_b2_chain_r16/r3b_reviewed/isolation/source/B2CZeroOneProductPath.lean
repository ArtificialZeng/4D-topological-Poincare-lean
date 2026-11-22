import B2CZeroOneProductState

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace ProductBorn
variable (B : ProductBorn)

theorem p_in_window : B.T.val.f B.p ∈ Ioo productBirthOuterA productBirthOuterB := by
  rw [B.height]
  have hp := B.birth.low_in_support
  obtain ⟨y,hy,hyEq⟩ := hp
  change B.birth.f (B.e (axis B.birth.localBirth.r)) ∈ Ioo _ _
  rw [← hyEq]
  exact B.birth.new_band y (B.birth.localBirth.inside hy)

theorem q_in_window : B.T.val.f B.q ∈ Ioo productBirthOuterA productBirthOuterB := by
  rw [B.height]
  have hq := B.birth.high_in_support
  obtain ⟨y,hy,hyEq⟩ := hq
  change B.birth.f (B.e (axis (-B.birth.localBirth.r))) ∈ Ioo _ _
  rw [← hyEq]
  exact B.birth.new_band y (B.birth.localBirth.inside hy)

theorem pq_order : B.T.val.f B.p < B.T.val.f B.q := by
  rw [B.p_height,B.q_height]
  linarith [pow_pos B.birth.localBirth.positive 3]

theorem p_distinct_q : B.p ≠ B.q := B.birth.distinct

theorem p_reference_below_top : productHeightR2 B.p ≤ productBirthOuterB := by
  obtain ⟨y,hy,hyEq⟩ := B.birth.low_in_support
  change productSeedR2.f (B.e (axis B.birth.localBirth.r)) ≤ productBirthOuterB
  rw [← hyEq]
  exact (B.birth.old_band y (B.birth.localBirth.inside hy)).2.le

theorem sublevel_above_patch {x : ProductNativeR3b} (hx : productHeightR2 x ≤ productBirthOuterB) :
    B.T.val.f x ≤ productBirthOuterB := by
  rw [B.height]
  by_cases h : x ∈ B.e '' B.birth.localBirth.K
  · obtain ⟨y,hy,rfl⟩ := h
    exact (B.birth.new_band y (B.birth.localBirth.inside hy)).2.le
  · exact (B.birth.germ_off x h).eq_of_nhds.trans_le hx

/-- The actual minimum has a bounded path to the lower end. The
reference vertical path stays below the top of the supported birth band. -/
theorem bounded_lower_path :
    ∃ y : ProductNativeR3b, ∃ γ : Path B.p y, B.T.val.f y = 0 ∧
      ∀ t, B.T.val.f (γ t) ≤ productBirthOuterB := by
  let c := B.p.val.1
  let k (t : unitInterval) : unitInterval :=
    ⟨(1-(t:ℝ))*((B.p.val.2:unitInterval):ℝ),
      mul_nonneg (sub_nonneg.mpr t.property.2) B.p.val.2.property.1,
      (mul_le_of_le_one_left B.p.val.2.property.1 (sub_le_self _ t.property.1)).trans
        B.p.val.2.property.2⟩
  let h (t : unitInterval) := productLiftR2 (c,k t)
  have hk : Continuous k :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).subtype_mk _
  have hLift : Continuous productLiftR2 := by
    change Continuous (fun x : Sphere4 × unitInterval => (⟨x,_⟩ : ProductNativeR3b))
    exact continuous_id.subtype_mk _
  have hH : Continuous h := hLift.comp (continuous_const.prodMk hk)
  let y := bottom (productCapR2 : Set Sphere4) c
  have h0 : h 0 = B.p := by
    apply Subtype.ext
    change (c,k 0) = B.p.val
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change (1-(0:ℝ))*((B.p.val.2:unitInterval):ℝ) = _
    ring
  have h1 : h 1 = y := by
    apply Subtype.ext
    change (c,k 1) = (c,(0:unitInterval))
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change (1-(1:ℝ))*((B.p.val.2:unitInterval):ℝ) = 0
    ring
  let γ : Path B.p y := { toFun := h, continuous_toFun := hH, source' := h0, target' := h1 }
  have hy : y ∈ productTriadR2.lower := mem_range_self c
  have hyN : y ∈ productBoundaryR2.N := productBoundaryR2.faces_in (Or.inl hy)
  refine ⟨y,γ,(B.T.val.fixed hyN).trans (productBoundaryR2.lower y hy),?_⟩
  intro t
  apply B.sublevel_above_patch
  change (1-(t:ℝ))*productHeightR2 B.p ≤ productBirthOuterB
  exact (mul_le_of_le_one_left B.p.val.2.property.1 (sub_le_self _ t.property.1)).trans
    B.p_reference_below_top

end ProductBorn
end Poincare4D.B2S.ZeroOne
