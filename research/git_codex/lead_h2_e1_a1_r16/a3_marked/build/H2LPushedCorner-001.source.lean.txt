import H2LBottomRelation
import H2LCornerHeight

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport DifferentialGeometry.Manifold DifferentialGeometry.Topology
open CompactTriadInterface (triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The unchanged time-one squeeze retains a full raw Q quadrant at
the actual pushed bottom. Both adjacent facets lie below the chosen
exposed top-side band and hence in the same intrinsic lower mark. -/
theorem canonicalQ_marked_quadrant (O : AnchoredOutput seed) :
    ∃ (x : W U) (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞),
      x ∈ E.source ∧ (E x).1 0 = 0 ∧ (E x).2 0 = 0 ∧
      (∀ y ∈ E.source, y ∈ (canonicalQ O 0).carrier ↔ E y ∈ range triadModel) ∧
      (∀ y ∈ E.source, y ∈ frontier (canonicalQ O 0).carrier → y ∈ (canonicalQ O 0).lower) := by
  let w := canonicalWindows O
  let n := w.middle 0
  let m := w.finish 0
  let D := canonicalFit O 0
  let f := a3ShellDepth O n m
  have hn : 0 < n := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 0).1
  have hnm : n < m := ((canonical_selection O).1.2.2.1 0).2.1
  have hfm := ((canonical_selection O).1.2.2.1 0).1.le
  have htop : upperSide w 0 = .top := by rw [upperSide,first_zero_of_e1R2 (canonical_selection O)]; decide
  obtain ⟨x₀,hx₀,hb₀⟩ := positive_frontier_meets_side O .bottom hn
  obtain ⟨p,rfl⟩ := (show x₀ ∈ range (bottom (U : Set P)) from hb₀)
  let x₀ := bottom (U : Set P) p
  let x₁ := (boundaryCollar U).map (Sum.inl p,D.depth)
  let e₀ := extChartAt nativeModel x₀
  let z := e₀ x₀
  have hfx₀ : f x₀ = 0 := (a3ShellDepth_zero_iff O n m _).2 (Or.inl hx₀)
  have hf := a3ShellDepth_smooth O n m
  obtain ⟨A,hA,hzA,hAt,F,hF,hread⟩ := exists_trim_ambient_function x₀ hf
  have hr : Surjective (fderiv ℝ (fun u => (F u,shellNormal u)) z) := by
    apply e1a_boundary_derivative (fun q : P => bottom (U : Set P) q) e1a_bottom_smooth
      (fun q => Or.inl (mem_range_self q)) p (ρ := f) (c := 0)
      (a3ShellDepth_bottom_regular O hnm p hfx₀) hA hzA hF
    intro u hu
    simpa only [sub_zero] using hread u hu
  let I := ContinuousLinearEquiv.refl ℝ ℝ
  obtain ⟨Φ,hzΦ,hΦA,hΦ⟩ := e1a_pair_coordinates hA hzA hF hr I
  have hx₀lt : level U x₀ < 1 := by change (0 : ℝ) < 1; norm_num
  have hx₁lev : level U x₁ = D.b/2 := by change 4*D.b/8 = D.b/2; ring
  have hx₁lt : level U x₁ < 1 := by rw [hx₁lev]; linarith [D.b_le]
  have hx₁b : level U x₁ < D.b := by rw [hx₁lev]; linarith [D.b_pos]
  have hx₁P : x₁.val.1 = p := rfl
  have hix : nativeModel.IsInteriorPoint x₁ :=
    nativeInterior_of_strict_level x₁ ⟨by rw [hx₁lev]; linarith [D.b_pos],hx₁lt⟩
  let e₁ := interiorChart nativeModel ∞ x₁
  have hx₁s : x₁ ∈ e₁.source := (mem_interiorChart_source_iff nativeModel ∞ x₁).2 hix
  let T := (bottomAffine D.b).symm.toPartialDiffeomorph
  have hshift : T (e₁ x₁) = z := by
    apply ext_depth_pair_eq
    · change (extChartAt nativeModel x₁ x₁).1 = (extChartAt nativeModel x₀ x₀).1
      rw [extChart_first,extChart_first,hx₁P]
      rfl
    · change shellNormal ((bottomAffine D.b).symm (extChartAt nativeModel x₁ x₁)) =
        shellNormal (extChartAt nativeModel x₀ x₀)
      rw [bottomAffine_symm_normal,extChart_left_depth x₁ x₁ hx₁lt,hx₁lev,
        extChart_left_depth x₀ x₀ hx₀lt]
      change 2*(D.b/2)-D.b = 0
      ring
  let e := (e₁.trans T).trans Φ
  let V : Set (W U) := (level U) ⁻¹' Iio D.b
  let E := DifferentialGeometry.Topology.PartialDiffeomorph.restrict e V
    (isOpen_Iio.preimage (continuous_level U))
  have hxΦ : T (e₁ x₁) ∈ Φ.source := by rw [hshift]; exact hzΦ
  have hxEs : x₁ ∈ E.source := ⟨⟨⟨hx₁s,mem_univ _⟩,hxΦ⟩,hx₁b⟩
  have hzN : z ∈ range nativeModel :=
    extChartAt_target_subset_range x₀ (e₀.map_source (mem_extChartAt_source x₀))
  have hFz : F z = 0 := (hread z ⟨hzA,hzN⟩).trans
    ((congrArg f (e₀.left_inv (mem_extChartAt_source x₀))).trans hfx₀)
  have hz₀ : shellNormal z = 0 := extChart_left_depth x₀ x₀ hx₀lt
  refine ⟨x₁,E,hxEs,?_,?_,?_,?_⟩
  · change (Φ (T (e₁ x₁))).1 0 = 0
    rw [hshift,(hΦ z hzΦ).1,hFz,map_zero]
  · change (Φ (T (e₁ x₁))).2 0 = 0
    rw [hshift,(hΦ z hzΦ).2]
    exact hz₀
  · intro y hy
    let q := T (e₁ y)
    have hy₁ : y ∈ (extChartAt nativeModel x₁).source := by
      have h : y ∈ (interiorChart nativeModel ∞ x₁).source := hy.1.1.1
      rw [interiorChart_source] at h
      rw [extChartAt_source]
      exact h.1
    have hyb : level U y < D.b := hy.2
    have hqΦ : q ∈ Φ.source := hy.1.2
    have hqA := hΦA hqΦ
    have he := qPlus_bottom_affine_iff D hfm htop p x₁ hx₁P hx₁lt y hy₁ hyb q rfl
      (fun h => hAt ⟨hqA,h⟩)
    change y ∈ (D.Qplus hfm).carrier ↔ Φ q ∈ range triadModel
    rw [he,mem_triad_range,(hΦ q hqΦ).1,(hΦ q hqΦ).2]
    change (q ∈ range nativeModel ∧ e₀.symm q ∈ w.Q 0) ↔ (0 ≤ F q ∧ 0 ≤ q.2 0)
    constructor
    · rintro ⟨hq,hraw⟩
      refine ⟨?_,(mem_native_range q).1 hq⟩
      rw [hread q ⟨hqA,hq⟩]
      exact (a3ShellDepth_mem O hnm _).1 hraw
    · rintro ⟨hf₀,hq⟩
      have hq' := (mem_native_range q).2 hq
      refine ⟨hq', (a3ShellDepth_mem O hnm _).2 ?_⟩
      rwa [hread q ⟨hqA,hq'⟩] at hf₀
  · intro y hy hf
    have hyb : level U y < D.b := hy.2
    have hh : (2*(D.depth : ℝ)/3) ≤ stripDepth (upperSide w 0) y := by
      rw [htop]
      change 2*(4*D.b)/3 ≤ 8 * (1-level U y)
      linarith [D.b_le]
    exact ⟨Or.inl hf,hh⟩

theorem canonicalQ_no_boundaryData (O : AnchoredOutput seed) :
    IsEmpty (B2S.BoundaryData (canonicalQ O 0)) := by
  obtain ⟨x,E,hx,h₁,h₂,hC,hL⟩ := canonicalQ_marked_quadrant O
  exact no_boundaryData_of_one_mark_quadrant E hx h₁ h₂ hC hL

theorem canonicalQ_no_roundedInput (O : AnchoredOutput seed) :
    IsEmpty (RoundedInput (canonicalQ O 0)) :=
  ⟨fun A => (canonicalQ_no_boundaryData O).false A.boundaryData⟩

end Poincare4D.H2L
