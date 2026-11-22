import H2NWallReadR2

/-! T4(a), first piece: native smooth charts at the interior points of the
short-slab walls over the bottom end (wall heights strictly between the
physical face and the inward cap).  The chart is the scalar chart of the
base-ball depth pulled back along the smooth base projection of the capped
cylinder; its differential is nonzero because the bottom strip at a fixed
height is a smooth section of that projection. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance widthTwo_lt' : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

variable (U) in
/-- The horizontal coordinate of the capped cylinder. -/
def basePt (y : W U) : P := y.val.1

theorem basePt_smooth : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ (basePt U) :=
  contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))

theorem basePt_bottomStrip (q : P) (a : WidthTwo) : basePt U (bottomStrip U (q,a)) = q := rfl

theorem surj_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] ℝ}
    (h : L ≠ 0) :
    Surjective L := by
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (ContinuousLinearMap.ext hc)
  intro r
  refine ⟨(r / L v) • v,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ r hv]

/-- Scalar wall chart over the bottom end, from a regular smooth base
equation at the base point and an exact germ read of the set. -/
theorem bottom_wall_scalar_chart {T : Set (W U)} (x : T) (p : P) (a : WidthTwo)
    (ha0 : 0 < (a:ℝ)) (ha2 : (a:ℝ) < 2) (hx : x.val = bottomStrip U (p,a))
    (f : P ⊕ U → ℝ) (hdf : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ) f (Sum.inl p) ≠ 0)
    (hsm : ∀ᶠ q in 𝓝 (Sum.inl p), ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f q)
    (hread : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ 0 ≤ f (Sum.inl (basePt U y))) :
    HasMarkChart x := by
  let g : W U → ℝ := fun y => f (Sum.inl (basePt U y))
  have hb : x.val ∉ cylinderBoundary U := by
    intro h
    have hz := (physicalDepth_zero_iff x.val).2 h
    rw [hx] at hz
    change ((a:ℝ)/8) * (1-(a:ℝ)/8) = 0 at hz
    exact (mul_pos (by linarith : 0 < (a:ℝ)/8) (by linarith : 0 < 1-(a:ℝ)/8)).ne' hz
  have hπ : Continuous (fun y : W U => (Sum.inl (basePt U y) : P ⊕ U)) :=
    continuous_inl.comp (basePt_smooth (U := U)).continuous
  have hpx : (Sum.inl (basePt U x.val) : P ⊕ U) = Sum.inl p := by rw [hx]; rfl
  have hsm' : ∀ᶠ y in 𝓝 x.val, ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f (Sum.inl (basePt U y)) := by
    have ht : Tendsto (fun y : W U => (Sum.inl (basePt U y) : P ⊕ U)) (𝓝 x.val) (𝓝 (Sum.inl p)) := by
      rw [← hpx]; exact hπ.continuousAt
    exact ht.eventually hsm
  have hg : ∀ᶠ y in 𝓝 x.val, ContMDiffAt nativeModel 𝓘(ℝ) ∞ g y := by
    filter_upwards [hsm'] with y hy
    exact hy.comp y ((ContMDiff.inl.comp (basePt_smooth (U := U))).contMDiffAt)
  let s : P → W U := fun q => bottomStrip U (q,a)
  have hs : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ s :=
    (bottomStrip_smooth U).comp (contMDiff_id.prodMk contMDiff_const)
  have hsp : s p = x.val := hx.symm
  have hgs : g ∘ s = f ∘ Sum.inl := rfl
  have hr : mfderiv nativeModel 𝓘(ℝ) g x.val ≠ 0 := by
    intro h0
    have hgx : MDifferentiableAt nativeModel 𝓘(ℝ) g (s p) := by
      rw [hsp]; exact hg.self_of_nhds.mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) f (Sum.inl p) :=
      hsm.self_of_nhds.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp p hgx ((hs p).mdifferentiableAt (by simp))
    have h2 := (hfd.hasMFDerivAt.comp p (hasMFDerivAt_inl (M' := U))).mfderiv
    rw [hgs,h2,hsp,h0,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_id] at h1
    exact hdf h1
  refine ⟨∅,mark_indoor_scalar_chart x hb g hg ?_ hread⟩
  exact surj_of_ne hr

end Poincare4D.H2N
