import H2LSharpGap
import H2LTrackRead

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X A2XFit NativeComparisonTransport DifferentialGeometry.Manifold DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A common chart at a real shared-cut ridge of the sharpened fit.
One signed cut coordinate reads both carriers, and the same support
neighbourhood misses all four slabs. -/
theorem sharp_shared_chart (O : AnchoredOutput seed) :
    let w := canonicalWindows O
    ∃ (D : SharpFittedPatches w 0) (x : W U)
        (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞),
      x ∈ E.source ∧ (E x).1 0 = 0 ∧ (E x).2 0 = 0 ∧
      E.source ⊆ range (boundaryCollar U).map ∧
      Disjoint E.source (D.toFittedPatches.Yslabs.carrier ∪ D.toFittedPatches.Qslabs.carrier) ∧
      (∀ y ∈ E.source, y ∈ (D.toFittedPatches.Yplus
          ((canonical_selection O).1.2.2.1 0).2.1.le).carrier ↔
        0 ≤ (E y).2 0 ∧ (E y).1 0 ≤ 0) ∧
      (∀ y ∈ E.source, y ∈ (D.toFittedPatches.Qplus
          ((canonical_selection O).1.2.2.1 0).1.le).carrier ↔
        0 ≤ (E y).2 0 ∧ 0 ≤ (E y).1 0) := by
  let w := canonicalWindows O
  let n := w.middle 0
  let m := w.finish 0
  let k := w.first 0
  let f := a3TailDepth O n
  have hkn : k < n := ((canonical_selection O).1.2.2.1 0).1
  have hnm : n < m := ((canonical_selection O).1.2.2.1 0).2.1
  obtain ⟨D,p,hp,G,hG,hxG,hGc,hGs⟩ := sharp_bottom_gap_at O
  let D₀ := D.toFittedPatches
  let x₀ := bottom (U : Set P) p
  let x₁ := (boundaryCollar U).map (Sum.inl p,D₀.depth)
  let e₀ := extChartAt nativeModel x₀
  let z := e₀ x₀
  have hpt : x₀ ∈ tail w n := (O.ends.raw.closed _).frontier_subset hp
  have hfx₀ : f.value x₀ = 0 := le_antisymm
    (le_of_not_gt (fun h => hp.2 ((f.interior_iff x₀).2 h))) ((f.tail_iff x₀).1 hpt)
  let R := interior (tail w k) \ tail w m
  have hRo : IsOpen R := isOpen_interior.sdiff (O.ends.raw.closed _)
  have hzR : x₀ ∈ R := ⟨e1a_nested_interior O hkn hpt,
    fun h => hp.2 (e1a_nested_interior O hnm h)⟩
  obtain ⟨V,hzV,hV⟩ := e1a_open_before_extChart (hRo.mem_nhds hzR)
  obtain ⟨A,hA,hzA,hAt,F,hF,hread⟩ := exists_trim_ambient_function x₀ f.smooth
  have hW : IsOpen (A ∩ (V : Set ShellE)) := hA.inter V.isOpen
  have hzW : z ∈ A ∩ (V : Set ShellE) := ⟨hzA,hzV⟩
  have hr : Surjective (fderiv ℝ (fun u => (F u,shellNormal u)) z) := by
    apply e1a_boundary_derivative (fun q : P => bottom (U : Set P) q) e1a_bottom_smooth
      (fun q => Or.inl (mem_range_self q)) p (ρ := f.value) (c := 0)
      (f.bottom_regular p hfx₀) hA hzA hF
    intro u hu
    simpa only [sub_zero] using hread u hu
  let I := ContinuousLinearEquiv.refl ℝ ℝ
  obtain ⟨Φ,hzΦ,hΦW,hΦ⟩ := e1a_pair_coordinates hW hzW (hF.mono inter_subset_left) hr I
  have hx₀lt : level U x₀ < 1 := by change (0 : ℝ) < 1; norm_num
  have hx₁lev : level U x₁ = D₀.b/2 := by change 4*D₀.b/8 = D₀.b/2; ring
  have hx₁lt : level U x₁ < 1 := by rw [hx₁lev]; linarith [D₀.b_le]
  have hx₁b : level U x₁ < D₀.b := by rw [hx₁lev]; linarith [D₀.b_pos]
  have hx₁P : x₁.val.1 = p := rfl
  have hix : nativeModel.IsInteriorPoint x₁ :=
    nativeInterior_of_strict_level x₁ ⟨by rw [hx₁lev]; linarith [D₀.b_pos],hx₁lt⟩
  let e₁ := interiorChart nativeModel ∞ x₁
  have hx₁s : x₁ ∈ e₁.source := (mem_interiorChart_source_iff nativeModel ∞ x₁).2 hix
  let T := (bottomAffine D₀.b).symm.toPartialDiffeomorph
  have hshift : T (e₁ x₁) = z := by
    apply ext_depth_pair_eq
    · change (extChartAt nativeModel x₁ x₁).1 = (extChartAt nativeModel x₀ x₀).1
      rw [extChart_first,extChart_first,hx₁P]
      rfl
    · change shellNormal ((bottomAffine D₀.b).symm (extChartAt nativeModel x₁ x₁)) = _
      rw [bottomAffine_symm_normal,extChart_left_depth x₁ x₁ hx₁lt,hx₁lev,
        extChart_left_depth x₀ x₀ hx₀lt]
      change 2*(D₀.b/2)-D₀.b = 0
      ring
  let A₁ : Set (W U) := G ∩ (level U) ⁻¹' Iio D₀.b
  let E := PartialDiffeomorph.restrict ((e₁.trans T).trans Φ) A₁
    (hG.inter (isOpen_Iio.preimage (continuous_level U)))
  have hxΦ : T (e₁ x₁) ∈ Φ.source := by rw [hshift]; exact hzΦ
  have hxEs : x₁ ∈ E.source := ⟨⟨⟨hx₁s,mem_univ _⟩,hxΦ⟩,⟨hxG,hx₁b⟩⟩
  have hzN : z ∈ range nativeModel :=
    extChartAt_target_subset_range x₀ (e₀.map_source (mem_extChartAt_source x₀))
  have hFz : F z = 0 := (hread z ⟨hzA,hzN⟩).trans
    ((congrArg f.value (e₀.left_inv (mem_extChartAt_source x₀))).trans hfx₀)
  have hz₀ : shellNormal z = 0 := extChart_left_depth x₀ x₀ hx₀lt
  refine ⟨D,x₁,E,hxEs,?_,?_,fun _ hy => hGc hy.2.1,
    hGs.mono_left (fun _ hy => hy.2.1),?_,?_⟩
  · change (Φ (T (e₁ x₁))).1 0 = 0
    rw [hshift,(hΦ z hzΦ).1,hFz,map_zero]
  · change (Φ (T (e₁ x₁))).2 0 = 0
    rw [hshift,(hΦ z hzΦ).2]
    exact hz₀
  all_goals
    intro y hy
    let q := T (e₁ y)
    have hy₁ : y ∈ (extChartAt nativeModel x₁).source := by
      have h : y ∈ (interiorChart nativeModel ∞ x₁).source := hy.1.1.1
      rw [interiorChart_source] at h
      rw [extChartAt_source]
      exact h.1
    have hqΦ : q ∈ Φ.source := hy.1.2
    have hqW := hΦW hqΦ
    have hqT : q ∈ range nativeModel → q ∈ e₀.target := fun h => hAt ⟨hqW.1,h⟩
    have hslabs := disjoint_left.1 hGs hy.2.1
    have hn : q ∈ range nativeModel ↔ 0 ≤ (E y).2 0 := by
      change q ∈ range nativeModel ↔ 0 ≤ (Φ q).2 0
      rw [mem_native_range,(hΦ q hqΦ).2]
    have hf : (E y).1 0 = F q := by
      change (Φ q).1 0 = F q
      rw [(hΦ q hqΦ).1]
      rfl
  · rw [D₀.Yplus_carrier hnm.le,mem_union,or_iff_left (fun h => hslabs (Or.inl h))]
    have he := bottom_track_range_iff D₀ (forward_Y_in_whole 0 hnm.le) p x₁ hx₁P hx₁lt
      y hy₁ hy.2.2 q rfl hqT
    change y ∈ range (fun x : w.Y 0 => D₀.track (1,⟨x.val,forward_Y_in_whole 0 hnm.le x.property⟩)) ↔ _
    rw [he]
    by_cases hqn : q ∈ range nativeModel
    · have hR := (hV q ⟨hqW.2,hqn⟩).2
      rw [← hn,hf,hread q ⟨hqW.1,hqn⟩]
      simp only [hqn,true_and]
      change (e₀.symm q ∈ tail w k ∧ e₀.symm q ∉ interior (tail w n)) ↔ f.value (e₀.symm q) ≤ 0
      rw [f.interior_iff,not_lt]
      exact and_iff_right (interior_subset hR.1)
    · rw [← hn]
      exact ⟨fun h => (hqn h.1).elim,fun h => (hqn h.1).elim⟩
  · rw [D₀.Qplus_carrier hkn.le,mem_union,or_iff_left (fun h => hslabs (Or.inr h))]
    have he := bottom_track_range_iff D₀ (forward_Q_in_whole 0 hkn.le) p x₁ hx₁P hx₁lt
      y hy₁ hy.2.2 q rfl hqT
    change y ∈ range (fun x : w.Q 0 => D₀.track (1,⟨x.val,forward_Q_in_whole 0 hkn.le x.property⟩)) ↔ _
    rw [he]
    by_cases hqn : q ∈ range nativeModel
    · have hR := (hV q ⟨hqW.2,hqn⟩).2
      rw [← hn,hf,hread q ⟨hqW.1,hqn⟩]
      simp only [hqn,true_and]
      change (e₀.symm q ∈ tail w n ∧ e₀.symm q ∉ interior (tail w m)) ↔ 0 ≤ f.value (e₀.symm q)
      rw [f.tail_iff]
      exact and_iff_left (fun hm => hR.2 (interior_subset hm))
    · rw [← hn]
      exact ⟨fun h => (hqn h.1).elim,fun h => (hqn h.1).elim⟩

end Poincare4D.H2L
