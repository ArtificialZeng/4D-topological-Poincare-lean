import H2KMarkIndoorChart

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F NativeComparisonTransport
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem mark_chart_neighborhood {x : W U} (hb : x ∉ cylinderBoundary U)
    {D : Set (W U)} (hD : D ∈ 𝓝 x) :
    ∃ V : Opens ShellE, extChartAt nativeModel x x ∈ V ∧
      ∀ z ∈ V, z ∈ (extChartAt nativeModel x).target ∧
        (extChartAt nativeModel x).symm z ∈ D := by
  obtain ⟨V,hV,hread⟩ := e1a_open_before_extChart hD
  let e := extChartAt nativeModel x
  have hr := (mem_native_range _).1
    (extChartAt_target_subset_range x (e.map_source (mem_extChartAt_source x)))
  have hp : 0 < (e x).2 0 := lt_of_le_of_ne hr
    (Ne.symm fun h => hb ((e1a_mem_boundary_iff_normal_zero x).2 h))
  refine ⟨⟨(V : Set ShellE) ∩ {z | 0 < shellNormal z},
    V.isOpen.inter (isOpen_lt continuous_const shellNormal.continuous)⟩,⟨hV,hp⟩,?_⟩
  exact fun z hz => hread z ⟨hz.1,(mem_native_range z).2 hz.2.le⟩

theorem mark_chart_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : W U) {f : W U → E}
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt nativeModel x).symm) (extChartAt nativeModel x x)) :
    fderiv ℝ (f ∘ (extChartAt nativeModel x).symm) (extChartAt nativeModel x x) =
      mfderiv nativeModel 𝓘(ℝ,E) f x := by
  let e := extChartAt nativeModel x
  let F := f ∘ e.symm
  have hF : MDifferentiableAt shellEuclidean 𝓘(ℝ,E) F (e x) := hf.mdifferentiableAt
  have he := (contMDiffAt_extChartAt (I := nativeModel) (n := ∞) (x := x)).mdifferentiableAt (by simp)
  have ha : F ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_extChartAt_source (I := nativeModel) x).mem_nhds
      (mem_extChartAt_source x)] with y hy
    exact congrArg f (e.left_inv hy)
  have hh : mvfderiv nativeModel (F ∘ e) x = mvfderiv nativeModel f x := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : TangentSpace nativeModel x →L[ℝ] E => L v)
      (ha.mfderiv_eq (I := nativeModel) (I' := 𝓘(ℝ,E)))
  change _ = mvfderiv nativeModel f x
  rw [← hh,mvfderiv_comp x hF he,mvfderiv_eq_fderiv,mfderiv_extChartAt_self]
  rfl

theorem mark_indoor_pair_chart {S C : Set (W U)} (x : S)
    (hb : x.val ∉ cylinderBoundary U) (f : W U → ℝ × ℝ)
    (hf : ∀ᶠ y in 𝓝 x.val, ContMDiffAt nativeModel 𝓘(ℝ,ℝ × ℝ) ∞ f y)
    (hr : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) f x.val))
    (hs : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ 0 ≤ (f y).1 ∧ 0 ≤ (f y).2)
    (hc : ((f x.val).1 = 0 ∧ (f x.val).2 = 0) ↔ x.val ∈ C) :
    Nonempty (ShellLocalChart C x) := by
  let e := extChartAt nativeModel x.val
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb (inter_mem hf hs)
  have hF : ContDiffOn ℝ ∞ (f ∘ e.symm) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (show ContMDiffOn nativeModel _ ∞ f {y | ContMDiffAt nativeModel _ ∞ f y}
      from fun _ hy => ContMDiffAt.contMDiffWithinAt hy).comp
      (contMDiffOn_extChartAt_symm _ |>.mono (fun z hz => (hread z hz).1))
      (fun z hz => (hread z hz).2.1)
  have hrf : Surjective (fderiv ℝ (f ∘ e.symm) (e x.val)) := by
    rw [mark_chart_derivative x.val ((hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp))]
    exact hr
  obtain ⟨Φ,hz,hsub,hΦ⟩ := mark_pair_coordinates V.isOpen hV hF hrf
  refine ⟨markIndoorChartOfNative x Φ hz (fun z h => (hread z (hsub h)).1) ?_ ?_⟩
  · intro z h
    rw [(hΦ z h).1,(hΦ z h).2]
    exact (hread z (hsub h)).2.2
  · rw [(hΦ _ hz).1,(hΦ _ hz).2]
    change ((f (e.symm (e x.val))).1 = 0 ∧ (f (e.symm (e x.val))).2 = 0) ↔ _
    rw [e.left_inv (mem_extChartAt_source x.val)]
    exact hc

theorem mark_indoor_scalar_chart {S : Set (W U)} (x : S)
    (hb : x.val ∉ cylinderBoundary U) (f : W U → ℝ)
    (hf : ∀ᶠ y in 𝓝 x.val, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y)
    (hr : Surjective (mfderiv nativeModel 𝓘(ℝ) f x.val))
    (hs : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ 0 ≤ f y) :
    Nonempty (ShellLocalChart (∅ : Set (W U)) x) := by
  let e := extChartAt nativeModel x.val
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb (inter_mem hf hs)
  have hF : ContDiffOn ℝ ∞ (f ∘ e.symm) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (show ContMDiffOn nativeModel _ ∞ f {y | ContMDiffAt nativeModel _ ∞ f y}
      from fun _ hy => ContMDiffAt.contMDiffWithinAt hy).comp
      (contMDiffOn_extChartAt_symm _ |>.mono (fun z hz => (hread z hz).1))
      (fun z hz => (hread z hz).2.1)
  have hrf : Surjective (fderiv ℝ (f ∘ e.symm) (e x.val)) := by
    rw [mark_chart_derivative x.val ((hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp))]
    exact hr
  obtain ⟨Φ,hz,hsub,hΦ⟩ := e1a_scalar_coordinates V.isOpen hV hF hrf
    (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨markIndoorChartOfNative x Φ hz (fun z h => (hread z (hsub h)).1) ?_ ?_⟩
  · intro z h
    rw [(hΦ z h).1,and_iff_left (hΦ z h).2.le]
    exact (hread z (hsub h)).2.2
  · exact iff_of_false (fun h => (hΦ _ hz).2.ne' h.2) (notMem_empty _)

end Poincare4D.H2K
