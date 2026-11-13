import HMNeatR21Transition

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

/-- Normalize the old defining function to zero level. -/
def normalizedNeat (N : NeatFrontier U X) : NeatFrontier U X where
  ρ := oldDefining N
  c := 0
  smooth := oldDefining_smooth N
  eq := by ext y; exact (oldDefining_nonneg_iff N y).symm
  regular y hy := by
    intro h
    have he : N.ρ y = N.c := sub_eq_zero.mp hy
    exact N.regular y he ((critical_sub_const_iff nativeModel N.ρ N.c y
      (N.smooth.contMDiffAt.mdifferentiableAt (by norm_num))).mp h)
  bottom_regular p hp := by
    intro h
    have he : N.ρ (bottom (U : Set P) p) = N.c := sub_eq_zero.mp hp
    have hf := N.smooth.contMDiffAt.comp p (bottom_contMDiffAt (U := U) p)
    exact N.bottom_regular p he ((critical_sub_const_iff 𝓘(ℝ,Euclidean4)
      (fun p => N.ρ (bottom (U : Set P) p)) N.c p
      (hf.mdifferentiableAt (by norm_num))).mp h)
  top_regular u hu := by
    intro h
    have he : N.ρ (top (U : Set P) u) = N.c := sub_eq_zero.mp hu
    have hf := N.smooth.contMDiffAt.comp u (top_contMDiffAt (U := U) u)
    exact N.top_regular u he ((critical_sub_const_iff 𝓘(ℝ,Euclidean4)
      (fun q : U => N.ρ (top (U : Set P) q)) N.c u
      (hf.mdifferentiableAt (by norm_num))).mp h)

/-- Package a charted model curve and its preservation of all actual end strata. -/
theorem package_chart_curve (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (c : ℝ → MS (S i).k) (hc : ContDiff ℝ ∞ c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion (S i).placement (S i).k)
    (hface : ∀ p : Placement, w ∈ modelFace p (S i).k → ∀ t, c t ∈ modelFace p (S i).k)
    (d : ℝ) (hd : HasDerivAt (patchedDefining M ∘ M.chart i ∘ c) d 1) (hne : d ≠ 0) :
    ∃ (γ : ℝ → W U) (d : ℝ), ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1 ∧ γ 1 = M.chart i w ∧
      (∀ s : Side, M.chart i w ∈ sideSet U s → ∀ᶠ t in 𝓝 (1:ℝ), γ t ∈ sideSet U s) ∧
      HasDerivAt (patchedDefining M ∘ γ) d 1 ∧ d ≠ 0 := by
  refine ⟨M.chart i ∘ c,d,r21_chart_curve_smooth M i w hw c hc hc1 hr,?_,?_,hd,hne⟩
  · simp [Function.comp_apply,hc1]
  · intro s hs
    have hm := model_face_of_side M i w (modelOpen_subset_region _ _ hw) s hs
    filter_upwards [hr] with t ht
    exact M.face i s hm.2 ⟨c t,⟨ht,hface _ hm.1 t⟩,rfl⟩

theorem patchedDefining_positive_weight_curve (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hz : patchedDefining M (M.chart i w) = 0) (hq : 0 < patchCutoff (patchRadius w)) :
    ∃ (γ : ℝ → W U) (d : ℝ), ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1 ∧ γ 1 = M.chart i w ∧
      (∀ s : Side, M.chart i w ∈ sideSet U s → ∀ᶠ t in 𝓝 (1:ℝ), γ t ∈ sideSet U s) ∧
      HasDerivAt (patchedDefining M ∘ γ) d 1 ∧ d ≠ 0 := by
  by_cases hq1 : patchCutoff (patchRadius w) = 1
  · have hm : mu1 w = 0 := by simpa [patchedDefining_chart M i w hw,hq1] using hz
    rcases mu1_zero_radial_regular w hm with hx | hz'
    · have hr := curve_eventually_region _ w hw (radialCurveX w) (radialCurveX_contDiff w).continuous
        (by simp [radialCurveX]) (radialCurveX_domain _ w hw.1)
      apply package_chart_curve M i w hw (radialCurveX w) (radialCurveX_contDiff w)
        (by simp [radialCurveX]) hr (fun p hp => (radialCurves_preserve_face p w hp).1) _
        (patchedDefining_curve_at_one M i w hw _ (radialCurveX_contDiff w)
          (by simp [radialCurveX]) hr _ (mu1_curveX_hasDeriv w) hq1)
      rwa [mu1_fderiv_x] at hx
    · have hr := curve_eventually_region _ w hw (radialCurveZ w) (radialCurveZ_contDiff w).continuous
        (by simp [radialCurveZ]) (radialCurveZ_domain _ w hw.1)
      apply package_chart_curve M i w hw (radialCurveZ w) (radialCurveZ_contDiff w)
        (by simp [radialCurveZ]) hr (fun p hp => (radialCurves_preserve_face p w hp).2) _
        (patchedDefining_curve_at_one M i w hw _ (radialCurveZ_contDiff w)
          (by simp [radialCurveZ]) hr _ (mu1_curveZ_hasDeriv w) hq1)
      rwa [mu1_fderiv_z] at hz'
  · have hlt : patchCutoff (patchRadius w) < 1 :=
      lt_of_le_of_ne (patchCutoff_bounds _).2 hq1
    obtain ⟨d,hd,hpos⟩ := patchedDefining_transition_curve M i w hw hz ⟨hq,hlt⟩
    have hr := curve_eventually_region _ w hw (radialCurveX w) (radialCurveX_contDiff w).continuous
      (by simp [radialCurveX]) (radialCurveX_domain _ w hw.1)
    exact package_chart_curve M i w hw (radialCurveX w) (radialCurveX_contDiff w)
      (by simp [radialCurveX]) hr (fun p hp => (radialCurves_preserve_face p w hp).1) d hd hpos.ne'

/-- Every zero either retains the old derivative or has a stratum-preserving regular curve. -/
theorem patchedDefining_zero_alternative (M : HandleModelR21 X N S O) (y : W U)
    (hz : patchedDefining M y = 0) :
    (oldDefining N y = 0 ∧ mvfderiv nativeModel (patchedDefining M) y = mvfderiv nativeModel (oldDefining N) y) ∨
    ∃ (γ : ℝ → W U) (d : ℝ), ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1 ∧ γ 1 = y ∧
      (∀ s : Side, y ∈ sideSet U s → ∀ᶠ t in 𝓝 (1:ℝ), γ t ∈ sideSet U s) ∧
      HasDerivAt (patchedDefining M ∘ γ) d 1 ∧ d ≠ 0 := by
  classical
  by_cases hy : y ∈ ⋃ i, chartPatchOpen M i
  · obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hy
    by_cases hq0 : patchCutoff (patchRadius w) = 0
    · apply Or.inl
      refine ⟨?_,patchedDefining_deriv_at_zero_weight M i w hw hq0⟩
      simpa [patchedDefining_chart M i w hw,hq0] using hz
    · apply Or.inr
      exact patchedDefining_positive_weight_curve M i w hw hz
        (lt_of_le_of_ne (patchCutoff_bounds _).1 (Ne.symm hq0))
  · apply Or.inl
    have he := patchedDefining_eq_old_near M y hy
    exact ⟨he.eq_of_nhds.symm.trans hz,mvfderiv_eq_of_eventuallyEq nativeModel he⟩

end Poincare4D.H1.Handle.HM
