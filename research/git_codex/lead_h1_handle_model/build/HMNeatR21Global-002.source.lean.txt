import HMNeatR21Blend

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section General
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Q] [ChartedSpace H Q]

theorem mvfderiv_eq_of_eventuallyEq {f g : Q → ℝ} {x : Q} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

theorem critical_sub_const_iff (f : Q → ℝ) (a : ℝ) (x : Q)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    Morse.IsCriticalPointAt I (fun y => f y-a) x ↔ Morse.IsCriticalPointAt I f x := by
  rw [critical_iff_mvfderiv_zero,critical_iff_mvfderiv_zero]
  change mvfderiv I (f-fun _ => a) x = 0 ↔ _
  rw [mvfderiv_sub hf mdifferentiableAt_const,mvfderiv_const]
  simp

end General

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

theorem patchedDefining_eq_old_near (M : HandleModelR21 X N S O) (y : W U)
    (hy : y ∉ ⋃ i, chartPatchOpen M i) :
    patchedDefining M =ᶠ[𝓝 y] oldDefining N := by
  classical
  have hz : ∀ i, ∀ᶠ z in 𝓝 y, chartPatch M i z = 0 := by
    intro i
    have hk : y ∉ chartPatchSupport M i := fun hk =>
      hy (mem_iUnion.mpr ⟨i,chartPatchSupport_subset M i hk⟩)
    filter_upwards [(chartPatchSupport_compact M i).isClosed.isOpen_compl.mem_nhds hk] with z hz
    exact chartPatch_zero_outside M i z hz
  have ha : ∀ᶠ z in 𝓝 y, ∀ i, chartPatch M i z = 0 := (Filter.eventually_all).mpr hz
  filter_upwards [ha] with z hz
  simp [patchedDefining,hz]

theorem patchedDefining_eq_blend_near (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) :
    patchedDefining M =ᶠ[𝓝 (M.chart i w)]
      (fun y => oldDefining N y+patchCutoff (patchRadius (M.inv i y))*
        (mu1 (M.inv i y)-oldDefining N y)) := by
  filter_upwards [(M.isOpen_image i).mem_nhds (show M.chart i w ∈ chartPatchOpen M i from ⟨w,hw,rfl⟩)] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  rw [patchedDefining_chart M i v hv,M.left_inv i v (modelOpen_subset_region _ _ hv)]
  ring

theorem r21_radius_smoothAt (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) :
    ContMDiffAt nativeModel 𝓘(ℝ) ∞ (patchRadius ∘ M.inv i) (M.chart i w) :=
  (patchRadius_smooth.contMDiff.comp_contMDiffOn (M.inv_smooth i)).contMDiffAt
    ((M.isOpen_image i).mem_nhds ⟨w,hw,rfl⟩)

theorem r21_weight_smoothAt (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) :
    ContMDiffAt nativeModel 𝓘(ℝ) ∞ (patchCutoff ∘ patchRadius ∘ M.inv i) (M.chart i w) :=
  patchCutoff_smooth.contMDiff.contMDiffAt.comp _ (r21_radius_smoothAt M i w hw)

theorem patchedDefining_deriv_at_zero_weight (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hq : patchCutoff (patchRadius w) = 0) :
    mvfderiv nativeModel (patchedDefining M) (M.chart i w) =
      mvfderiv nativeModel (oldDefining N) (M.chart i w) := by
  have hs := (r21_radius_smoothAt M i w hw).mdifferentiableAt (by norm_num)
  have hqv : (patchCutoff ∘ patchRadius ∘ M.inv i) (M.chart i w) = 0 := by
    simpa [Function.comp_apply,M.left_inv i w (modelOpen_subset_region _ _ hw)] using hq
  have hd := mvfderiv_cutoff_zero nativeModel (patchRadius ∘ M.inv i) (M.chart i w) hs (Or.inl hqv)
  have hg := (oldDefining_smooth N).contMDiffAt.mdifferentiableAt (x := M.chart i w) (by norm_num)
  have hm := ((r21_local_defining M i).1.contMDiffAt ((M.isOpen_image i).mem_nhds ⟨w,hw,rfl⟩)).mdifferentiableAt (by norm_num)
  rw [mvfderiv_eq_of_eventuallyEq nativeModel (patchedDefining_eq_blend_near M i w hw)]
  exact mvfderiv_blend_zero nativeModel hg hm
    ((r21_weight_smoothAt M i w hw).mdifferentiableAt (by norm_num)) hqv hd

theorem patchedDefining_deriv_at_one_weight (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hq : patchCutoff (patchRadius w) = 1) :
    mvfderiv nativeModel (patchedDefining M) (M.chart i w) =
      mvfderiv nativeModel (mu1 ∘ M.inv i) (M.chart i w) := by
  have hs := (r21_radius_smoothAt M i w hw).mdifferentiableAt (by norm_num)
  have hqv : (patchCutoff ∘ patchRadius ∘ M.inv i) (M.chart i w) = 1 := by
    simpa [Function.comp_apply,M.left_inv i w (modelOpen_subset_region _ _ hw)] using hq
  have hd := mvfderiv_cutoff_zero nativeModel (patchRadius ∘ M.inv i) (M.chart i w) hs (Or.inr hqv)
  have hg := (oldDefining_smooth N).contMDiffAt.mdifferentiableAt (x := M.chart i w) (by norm_num)
  have hm := ((r21_local_defining M i).1.contMDiffAt ((M.isOpen_image i).mem_nhds ⟨w,hw,rfl⟩)).mdifferentiableAt (by norm_num)
  rw [mvfderiv_eq_of_eventuallyEq nativeModel (patchedDefining_eq_blend_near M i w hw)]
  exact mvfderiv_blend_one nativeModel hg hm
    ((r21_weight_smoothAt M i w hw).mdifferentiableAt (by norm_num)) hqv hd

end Poincare4D.H1.Handle.HM
