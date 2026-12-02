import H3LowerCornerColumn

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime)
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)

namespace Poincare4D.H3.OriginalNativeLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
    {C : BPairCertificate B first second χd χa ud vd ua va}

/-- The actual original constructor already chooses common radii containing
both complete original arc traces. Keep these two witnesses. -/
theorem original_corner_pair_with_both_literal_disks
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁) :
    ∃ Q : CornerPair N₀ N₁, descCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.rd ∧
      ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra := by
  obtain ⟨rd, hrd, hRd⟩ := disk_radius (curve_smooth C.descending).continuous 0
  obtain ⟨ra, hra, hRa⟩ := disk_radius (ascCurve_smooth C).continuous 0
  obtain ⟨Q, hd, ha⟩ := original_native_corner_pair N₀ N₁ hrd hra hRd hRa
  exact ⟨Q, hd.symm ▸ hRd, ha.symm ▸ hRa⟩

/-- On the whole admitted connected axis segment of this actual corner, the
nonlinear original coordinate transition preserves orientation. -/
theorem original_lower_axis_sign
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {r b : ℝ} (hb₀ : b ≤ 1) (hbN : letI := (T.Nsmooth i 7).charts; b < N.model.radius)
    (hRd : descCurve C '' trim 0 ⊆ ball (0 : ℂ) r)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) r) :
    letI := (T.Nsmooth i 7).charts
    ∀ s ∈ Icc (0 : ℝ) b,
      let v := fderiv ℝ (descCurve C) (outward rev s) 1
      let D := fderiv ℝ (sourceMap (descCurve C) rev) (s : ℂ)
      Injective D ∧ 0 < realDet (fderiv ℝ (χd.e ∘ N.descSource.chart) (s : ℂ)) ∧
      D 1 = outwardTimeSign rev • v ∧ D Complex.I = Complex.I * velocity (descCurve C) rev ∧
      0 < outwardTimeSign rev * (D Complex.I / v).im ∧
      ∀ w : ℂ, mfderiv IFour JFour N.model.chart ((s : ℂ),0) (w,0) =
        mfderiv IPlane JFour (sheetRead (B.d k) χd) (descCurve C (outward rev s)) (D w) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨O, hO, hDisk, hSmooth⟩ := Ad.smooth_near
  have hγ := curve_smooth C.descending
  have hL (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      Injective (fderiv ℝ (sourceMap (descCurve C) rev) (s : ℂ)) ∧
      ∀ w : ℂ, mfderiv IFour JFour N.model.chart ((s : ℂ),0) (w,0) =
        mfderiv IPlane JFour (sheetRead (B.d k) χd) (descCurve C (outward rev s))
          (fderiv ℝ (sourceMap (descCurve C) rev) (s : ℂ) w) := by
    have hSeg : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1,hs.2.trans hb₀⟩
    have hT : outward rev s ∈ trim 0 := by
      cases rev
      · simpa [outward,trim] using hSeg
      · simpa [outward,trim] using reverse_mem s hSeg
    have hS : (s : ℂ) ∈ ball (0 : ℂ) N.model.radius := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt hbN
    have hP := hRd ⟨outward rev s, hT, rfl⟩
    have hP' : descCurve C (outward rev s) ∈ O := hDisk (ball_subset_closedBall hP)
    have hEq : sourceMap (descCurve C) rev (s : ℂ) = descCurve C (outward rev s) := by
      simp [sourceMap]
    have hf : MDifferentiableAt IPlane JFour (sheetRead (B.d k) χd)
        (sourceMap (descCurve C) rev (s : ℂ)) := by
      rw [hEq]
      exact (hSmooth.contMDiffAt (hO.mem_nhds hP')).mdifferentiableAt (by simp)
    have h := sourceMap_derivative_from_corner_axis N.model (sheetRead (B.d k) χd)
      (descCurve C) rev hγ rfl hS hf
    refine ⟨h.1,fun w => (h.2 w).trans ?_⟩
    exact congrArg (fun z : ℂ => (mfderiv IPlane JFour (sheetRead (B.d k) χd) z
      (fderiv ℝ (sourceMap (descCurve C) rev) (s : ℂ) w) : VFour)) hEq
  intro s hs
  obtain ⟨hInj,hAxis⟩ := hL s hs
  have hPos := lower_source_transition_positive N.descSource (fun s hs => (hL s hs).1) s hs
  have hPos' := hPos
  rw [lower_corner_source_chart_exact N.descSource] at hPos'
  obtain ⟨hOne,hImag⟩ := sourceMap_at_real_derivative (descCurve C) hγ rev s
  exact ⟨hInj,hPos,hOne,hImag,sourceMap_lower_scalar_sign (descCurve C) hγ rev s hInj hPos',hAxis⟩

end Poincare4D.H3.OriginalNativeLens
