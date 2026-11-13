import HMNeatR21Ends

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

def patchCutoff (s : ℝ) : ℝ := Real.smoothTransition ((1500-s)/500)
def patchRadius {k : ℕ} (w : MS k) : ℝ := ‖w.1‖^2+2*‖w.2‖^2

theorem patchCutoff_smooth : ContDiff ℝ ∞ patchCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 500)

theorem patchRadius_smooth {k : ℕ} : ContDiff ℝ ∞ (patchRadius (k := k)) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))

theorem patchCutoff_bounds (s : ℝ) : 0 ≤ patchCutoff s ∧ patchCutoff s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem patchCutoff_one {s : ℝ} (hs : s ≤ 1000) : patchCutoff s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem patchCutoff_zero {s : ℝ} (hs : 1500 ≤ s) : patchCutoff s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem patch_inner_open {k : ℕ} (p : Placement) (w : MS k)
    (hw : w ∈ modelRegion p k) (hs : patchRadius w ≤ 1500) : w ∈ modelOpen p k := by
  refine ⟨hw.1,?_,?_⟩
  · dsimp [patchRadius] at hs
    nlinarith [sq_nonneg ‖w.2‖,norm_nonneg w.1]
  · dsimp [patchRadius] at hs
    nlinarith [sq_nonneg ‖w.1‖,norm_nonneg w.2]

theorem patch_inner_compact (p : Placement) (k : ℕ) :
    IsCompact (modelRegion p k ∩ {w | patchRadius w ≤ 1500}) :=
  (modelRegion_isCompact p k).inter_right (isClosed_le patchRadius_smooth.continuous continuous_const)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

def chartPatchOpen (M : HandleModelR21 X N S O) (i : Fin j) : Set (W U) :=
  M.chart i '' modelOpen (S i).placement (S i).k

def chartPatchSupport (M : HandleModelR21 X N S O) (i : Fin j) : Set (W U) :=
  M.chart i '' (modelRegion (S i).placement (S i).k ∩ {w | patchRadius w ≤ 1500})

def oldDefining (N : NeatFrontier U X) (y : W U) : ℝ := N.ρ y-N.c

def chartPatch (M : HandleModelR21 X N S O) (i : Fin j) (y : W U) : ℝ := by
  classical
  exact if y ∈ chartPatchOpen M i then
    patchCutoff (patchRadius (M.inv i y)) * (mu1 (M.inv i y)-oldDefining N y)
  else 0

theorem chartPatchSupport_compact (M : HandleModelR21 X N S O) (i : Fin j) :
    IsCompact (chartPatchSupport M i) :=
  (patch_inner_compact (S i).placement (S i).k).image_of_continuousOn
    ((M.smooth i).continuousOn.mono inter_subset_left)

theorem chartPatchSupport_subset (M : HandleModelR21 X N S O) (i : Fin j) :
    chartPatchSupport M i ⊆ chartPatchOpen M i := by
  rintro y ⟨w,hw,rfl⟩
  exact ⟨w,patch_inner_open _ w hw.1 hw.2,rfl⟩

theorem chartPatch_zero_outside (M : HandleModelR21 X N S O) (i : Fin j)
    (y : W U) (hy : y ∉ chartPatchSupport M i) : chartPatch M i y = 0 := by
  classical
  by_cases ho : y ∈ chartPatchOpen M i
  · obtain ⟨w,hw,rfl⟩ := ho
    have hr := modelOpen_subset_region _ _ hw
    have hs : 1500 ≤ patchRadius w := by
      by_contra hn
      exact hy ⟨w,⟨hr,(le_of_lt (lt_of_not_ge hn))⟩,rfl⟩
    simp only [chartPatch,ite_eq_left (show M.chart i w ∈ chartPatchOpen M i from ⟨w,hw,rfl⟩),M.left_inv i w hr]
    rw [patchCutoff_zero hs,zero_mul]
  · simp [chartPatch,ho]

theorem oldDefining_smooth (N : NeatFrontier U X) :
    ContMDiff nativeModel 𝓘(ℝ) ∞ (oldDefining N) := N.smooth.sub contMDiff_const

theorem chartPatch_smooth (M : HandleModelR21 X N S O) (i : Fin j) :
    ContMDiff nativeModel 𝓘(ℝ) ∞ (chartPatch M i) := by
  classical
  intro y
  by_cases hy : y ∈ chartPatchOpen M i
  · have hf : ContMDiffOn nativeModel 𝓘(ℝ) ∞
        (fun y => patchCutoff (patchRadius (M.inv i y))*(mu1 (M.inv i y)-oldDefining N y))
        (chartPatchOpen M i) := by
      exact ((patchCutoff_smooth.comp patchRadius_smooth).contMDiff.comp_contMDiffOn (M.inv_smooth i)).mul
        ((r21_local_defining M i).1.sub (oldDefining_smooth N).contMDiffOn)
    apply (hf.contMDiffAt ((M.isOpen_image i).mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [(M.isOpen_image i).mem_nhds hy] with z hz
    change z ∈ chartPatchOpen M i at hz
    simp [chartPatch,hz]
  · have hk : y ∉ chartPatchSupport M i := fun h => hy (chartPatchSupport_subset M i h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(chartPatchSupport_compact M i).isClosed.isOpen_compl.mem_nhds hk] with z hz
    exact chartPatch_zero_outside M i z hz

def patchedDefining (M : HandleModelR21 X N S O) (y : W U) : ℝ :=
  oldDefining N y + ∑ i : Fin j, chartPatch M i y

theorem patchedDefining_smooth (M : HandleModelR21 X N S O) :
    ContMDiff nativeModel 𝓘(ℝ) ∞ (patchedDefining M) := by
  classical
  apply (oldDefining_smooth N).add
  have hsum : ∀ s : Finset (Fin j), ContMDiff nativeModel 𝓘(ℝ) ∞
      (fun y => ∑ i ∈ s, chartPatch M i y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contMDiff_const : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun _ : W U => (0:ℝ)))
    | @insert i s hi ih =>
      convert (chartPatch_smooth M i).add ih using 1
      funext y
      simp only [Finset.sum_insert hi,Pi.add_apply]
  exact hsum Finset.univ

theorem chartPatchOpen_disjoint (M : HandleModelR21 X N S O) {i l : Fin j} (hil : i ≠ l) :
    Disjoint (chartPatchOpen M i) (chartPatchOpen M l) := by
  apply (M.disjoint hil).mono
  · exact image_mono (modelOpen_subset_region _ _)
  · exact image_mono (modelOpen_subset_region _ _)

theorem patchedDefining_chart (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) :
    patchedDefining M (M.chart i w) =
      (1-patchCutoff (patchRadius w))*oldDefining N (M.chart i w)+patchCutoff (patchRadius w)*mu1 w := by
  classical
  have hy : M.chart i w ∈ chartPatchOpen M i := ⟨w,hw,rfl⟩
  have hsum : (∑ l : Fin j, chartPatch M l (M.chart i w)) = chartPatch M i (M.chart i w) := by
    apply Finset.sum_eq_single i
    · intro l hl hli
      have hn : M.chart i w ∉ chartPatchOpen M l :=
        Set.disjoint_left.mp (chartPatchOpen_disjoint M hli.symm) hy
      simp [chartPatch,hn]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  rw [patchedDefining,hsum]
  simp only [chartPatch,ite_eq_left hy,M.left_inv i w (modelOpen_subset_region _ _ hw)]
  ring

end Poincare4D.H1.Handle.HM
