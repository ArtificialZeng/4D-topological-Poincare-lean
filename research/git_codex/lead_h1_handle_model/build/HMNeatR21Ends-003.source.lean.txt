import HMNeatR21Local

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

theorem sideSet_unique (s t : Side) (y : W U) (hs : y ∈ sideSet U s)
    (ht : y ∈ sideSet U t) : s = t := by
  have hd := CappedBoundary.disjoint_ends U
  cases s <;> cases t
  · rfl
  · exact (Set.disjoint_left.mp hd hs ht).elim
  · exact (Set.disjoint_left.mp hd ht hs).elim
  · rfl

theorem model_face_of_side (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelRegion (S i).placement (S i).k)
    (s : Side) (hs : M.chart i w ∈ sideSet U s) :
    w ∈ modelFace (S i).placement (S i).k ∧
      ((S i).placement = .half s ∨ (S i).placement = .mixed s) := by
  have hf : w ∈ modelFace (S i).placement (S i).k := by
    by_contra hn
    have hi := M.off_face i ⟨w,⟨hw,hn⟩,rfl⟩
    change M.chart i w ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P)) at hi
    cases s
    · exact hi (Or.inl hs)
    · exact hi (Or.inr hs)
  refine ⟨hf,?_⟩
  have hf0 := hf
  generalize hp : (S i).placement = p at hf ⊢
  cases p with
  | interior => exact hf.elim
  | half t =>
    have ht := M.face i t (Or.inl hp) ⟨w,⟨hw,hf0⟩,rfl⟩
    have he := sideSet_unique t s (M.chart i w) ht hs
    exact Or.inl (congrArg Placement.half he)
  | mixed t =>
    have ht := M.face i t (Or.inr hp) ⟨w,⟨hw,hf0⟩,rfl⟩
    have he := sideSet_unique t s (M.chart i w) ht hs
    exact Or.inr (congrArg Placement.mixed he)

theorem bottom_contMDiffAt (p : P) :
    ContMDiffAt 𝓘(ℝ,Euclidean4) nativeModel ∞ (bottom (U : Set P)) p := by
  apply (ContMDiffAt.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _ p).mp
  exact contMDiffAt_id.prodMk contMDiffAt_const

theorem top_contMDiffAt (u : U) :
    ContMDiffAt 𝓘(ℝ,Euclidean4) nativeModel ∞ (fun q : U => top (U : Set P) q) u := by
  apply (ContMDiffAt.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _ u).mp
  exact contMDiff_subtype_val.contMDiffAt.prodMk contMDiffAt_const

theorem curve_first_smooth (γ : ℝ → W U)
    (hγ : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ (fun t => (γ t).val.1) 1 := by
  have hv : ContMDiffAt nativeModel nativeModel ∞
      (fun y : W U => y.val) (γ 1) :=
    (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)).contMDiffAt
  exact (hv.comp 1 hγ).fst

theorem bottom_not_critical_of_curve (f : W U → ℝ) (p : P) (γ : ℝ → W U) (d : ℝ)
    (hf : ContMDiffAt nativeModel 𝓘(ℝ) ∞ f (bottom (U : Set P) p))
    (hγ : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1)
    (hγ1 : γ 1 = bottom (U : Set P) p)
    (he : ∀ᶠ t in 𝓝 (1:ℝ), γ t ∈ sideSet U .bottom)
    (hd : HasDerivAt (f ∘ γ) d 1) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ bottom (U : Set P)) p := by
  let q : ℝ → P := fun t => (γ t).val.1
  have hq : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ q 1 := curve_first_smooth γ hγ
  have hq1 : q 1 = p := by dsimp [q]; rw [hγ1]; rfl
  have heq : (f ∘ bottom (U : Set P)) ∘ q =ᶠ[𝓝 (1:ℝ)] f ∘ γ := by
    filter_upwards [he] with t ht
    rcases ht with ⟨a,ha⟩
    have hqb : bottom (U : Set P) (q t) = γ t := by
      dsimp [q]
      rw [← ha]
      rfl
    simp [Function.comp_apply, hqb]
  have hF := hf.comp p (bottom_contMDiffAt (U := U) p)
  have hFq : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (f ∘ bottom (U : Set P)) (q 1) := by
    rw [hq1]
    exact hF.mdifferentiableAt (by norm_num)
  have h := not_critical_of_curve 𝓘(ℝ,Euclidean4)
    hFq
    (hq.mdifferentiableAt (by norm_num)) (hd.congr_of_eventuallyEq heq) hne
  simpa only [hq1] using h

theorem top_not_critical_of_curve (f : W U → ℝ) (u : U) (γ : ℝ → W U) (d : ℝ)
    (hf : ContMDiffAt nativeModel 𝓘(ℝ) ∞ f (top (U : Set P) u))
    (hγ : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1)
    (hγ1 : γ 1 = top (U : Set P) u)
    (he : ∀ᶠ t in 𝓝 (1:ℝ), γ t ∈ sideSet U .top)
    (hd : HasDerivAt (f ∘ γ) d 1) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ (fun q : U => top (U : Set P) q)) u := by
  classical
  let q : ℝ → U := fun t => if h : (γ t).val.1 ∈ U then ⟨(γ t).val.1,h⟩ else u
  have hq1 : q 1 = u := by
    have hm : (γ 1).val.1 ∈ U := by rw [hγ1]; exact u.property
    apply Subtype.ext
    change (q 1).val = u.val
    dsimp only [q]
    rw [dite_eq_left hm]
    change (γ 1).val.1 = u.val
    rw [hγ1]
    rfl
  have hval : (Subtype.val ∘ q) =ᶠ[𝓝 (1:ℝ)] (fun t => (γ t).val.1) := by
    filter_upwards [he] with t ht
    rcases ht with ⟨a,ha⟩
    have hm : (γ t).val.1 ∈ U := by rw [← ha]; exact a.property
    simp [q,hm]
  have hq : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ q 1 :=
    (ContMDiffAt.subtypeVal_comp_iff U q 1).mp
      ((curve_first_smooth γ hγ).congr_of_eventuallyEq hval)
  have heq : (f ∘ (fun q : U => top (U : Set P) q)) ∘ q =ᶠ[𝓝 (1:ℝ)] f ∘ γ := by
    filter_upwards [he] with t ht
    rcases ht with ⟨a,ha⟩
    have hm : (γ t).val.1 ∈ U := by rw [← ha]; exact a.property
    have hqt : q t = a := by
      apply Subtype.ext
      change (q t).val = a.val
      dsimp only [q]
      rw [dite_eq_left hm]
      change (γ t).val.1 = a.val
      rw [← ha]
      rfl
    simp [Function.comp_apply, hqt,ha]
  have hF := hf.comp u (top_contMDiffAt (U := U) u)
  have hFq : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (f ∘ (fun q : U => top (U : Set P) q)) (q 1) := by
    rw [hq1]
    exact hF.mdifferentiableAt (by norm_num)
  have h := not_critical_of_curve 𝓘(ℝ,Euclidean4)
    hFq
    (hq.mdifferentiableAt (by norm_num)) (hd.congr_of_eventuallyEq heq) hne
  simpa only [hq1] using h

/-- A smooth face curve with nonzero model derivative, including the region constraint locally. -/
theorem model_face_regular_curve (p : Placement) {k : ℕ} (w : MS k)
    (hw : w ∈ modelOpen p k) (hf : w ∈ modelFace p k) (hz : mu1 w = 0) :
    ∃ (c : ℝ → MS k) (d : ℝ), ContDiff ℝ ∞ c ∧ c 1 = w ∧
      (∀ t, c t ∈ modelFace p k) ∧ (∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion p k) ∧
      HasDerivAt (mu1 ∘ c) d 1 ∧ d ≠ 0 := by
  have hface := radialCurves_preserve_face p w hf
  rcases mu1_zero_radial_regular w hz with hx | hz'
  · refine ⟨radialCurveX w,_,radialCurveX_contDiff w,by simp [radialCurveX],hface.1,?_,mu1_curveX_hasDeriv w,?_⟩
    · exact curve_eventually_region p w hw _ (radialCurveX_contDiff w).continuous
        (by simp [radialCurveX]) (radialCurveX_domain p w hw.1)
    · rwa [mu1_fderiv_x] at hx
  · refine ⟨radialCurveZ w,_,radialCurveZ_contDiff w,by simp [radialCurveZ],hface.2,?_,mu1_curveZ_hasDeriv w,?_⟩
    · exact curve_eventually_region p w hw _ (radialCurveZ_contDiff w).continuous
        (by simp [radialCurveZ]) (radialCurveZ_domain p w hw.1)
    · rwa [mu1_fderiv_z] at hz'

theorem r21_side_regular_curve (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) (hz : mu1 w = 0)
    (s : Side) (hs : M.chart i w ∈ sideSet U s) :
    ∃ (γ : ℝ → W U) (d : ℝ), ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 1 ∧ γ 1 = M.chart i w ∧
      (∀ᶠ t in 𝓝 (1:ℝ), γ t ∈ sideSet U s) ∧
      HasDerivAt ((mu1 ∘ M.inv i) ∘ γ) d 1 ∧ d ≠ 0 := by
  have hm := model_face_of_side M i w (modelOpen_subset_region _ _ hw) s hs
  obtain ⟨c,d,hc,hc1,hcf,hcr,hcd,hd⟩ := model_face_regular_curve _ w hw hm.1 hz
  refine ⟨M.chart i ∘ c,d,r21_chart_curve_smooth M i w hw c hc hc1 hcr,?_,?_,?_,hd⟩
  · simp [Function.comp_apply,hc1]
  · filter_upwards [hcr] with t ht
    exact M.face i s hm.2 ⟨c t,⟨ht,hcf t⟩,rfl⟩
  · apply hcd.congr_of_eventuallyEq
    filter_upwards [hcr] with t ht
    simp [Function.comp_apply,M.left_inv i (c t) ht]

end Poincare4D.H1.Handle.HM
