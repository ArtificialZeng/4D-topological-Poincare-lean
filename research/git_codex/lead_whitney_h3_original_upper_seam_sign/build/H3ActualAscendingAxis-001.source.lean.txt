import H3ActualLowerAxis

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

/-- Axis nondegeneracy comes from the actual ambient corner charts. No
linearization of the original curved source is used. -/
theorem sourceMap_derivative_from_ascending_axis
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] {e : LevelChart (S := X)} {d a : ℂ → X} {q : X}
    (M : CornerChart e d a q) (f : ℂ → X) (γ : ℝ → ℂ) (rev : Bool)
    (hγ : ContDiff ℝ ∞ γ) (hRead : a = f ∘ sourceMap γ rev)
    {s : ℝ} (hs : (s : ℂ) ∈ ball (0 : ℂ) M.radius)
    (hf : MDifferentiableAt IPlane JFour f (sourceMap γ rev (s : ℂ))) :
    Injective (fderiv ℝ (sourceMap γ rev) (s : ℂ)) ∧
    ∀ w : ℂ, mfderiv IFour JFour M.chart (0,(s : ℂ)) (0,w) =
      mfderiv IPlane JFour f (sourceMap γ rev (s : ℂ)) (fderiv ℝ (sourceMap γ rev) (s : ℂ) w) := by
  let x : ℂ := s
  let hor : ℂ →L[ℝ] Four := (0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)
  have hC : hor x ∈ M.chart.source := M.square_mem 0 (mem_ball_self M.radius_pos) x hs
  have hChart := M.chart.mdifferentiableAt (by simp) hC
  have hHor : HasMFDerivAt IPlane IFour hor x hor := hor.hasFDerivAt.hasMFDerivAt
  have hT : HasMFDerivAt IPlane IPlane (sourceMap γ rev) x
      (fderiv ℝ (sourceMap γ rev) x) :=
    ((sourceMap_smooth γ hγ rev).differentiable (by simp) x).hasFDerivAt.hasMFDerivAt
  have hEq : (M.chart ∘ hor) =ᶠ[𝓝 x] f ∘ sourceMap γ rev := by
    filter_upwards [isOpen_ball.mem_nhds hs] with z hz
    change M.chart (0,z) = (f ∘ sourceMap γ rev) z
    rw [M.asc_axis z hz, hRead]
  have hDer : mfderiv IPlane JFour (M.chart ∘ hor) x =
      mfderiv IPlane JFour (f ∘ sourceMap γ rev) x := hEq.mfderiv_eq
  rw [mfderiv_comp x hChart hHor.mdifferentiableAt, hHor.mfderiv,
    mfderiv_comp x hf hT.mdifferentiableAt, hT.mfderiv] at hDer
  have hInj : Injective (mfderiv IFour JFour M.chart (hor x)) :=
    ((M.chart.isLocalDiffeomorphAt IFour JFour ∞ hC).isInvertible_mfderiv (by simp)).injective
  have hApply (w : ℂ) : mfderiv IFour JFour M.chart (hor x) (0,w) =
      mfderiv IPlane JFour f (sourceMap γ rev x) (fderiv ℝ (sourceMap γ rev) x w) :=
    DFunLike.congr_fun hDer w
  refine ⟨?_,hApply⟩
  intro u v hv
  exact congrArg Prod.snd (hInj ((hApply u).trans
    ((congrArg (mfderiv IPlane JFour f (sourceMap γ rev x)) hv).trans (hApply v).symm)))



variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
    {C : BPairCertificate B first second χd χa ud vd ua va}

/-- On the whole admitted connected axis segment of this actual corner, the
nonlinear original coordinate transition preserves orientation. -/
theorem original_ascending_axis_sign
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {r b : ℝ} (hb₀ : b ≤ 1) (hbN : letI := (T.Nsmooth i 7).charts; b < N.model.radius)
    (hRa : C.ascending.curve '' trim 0 ⊆ ball (0 : ℂ) r)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) r) :
    letI := (T.Nsmooth i 7).charts
    ∀ s ∈ Icc (0 : ℝ) b,
      let v := fderiv ℝ (C.ascending.curve) (outward (!rev) s) 1
      let D := fderiv ℝ (sourceMap (C.ascending.curve) (!rev)) (s : ℂ)
      Injective D ∧ 0 < realDet (fderiv ℝ (χa.e ∘ N.ascSource.chart) (s : ℂ)) ∧
      D 1 = outwardTimeSign (!rev) • v ∧ D Complex.I = Complex.I * velocity (C.ascending.curve) (!rev) ∧
      0 < outwardTimeSign (!rev) * (D Complex.I / v).im ∧
      ∀ w : ℂ, mfderiv IFour JFour N.model.chart (0,(s : ℂ)) (0,w) =
        mfderiv IPlane JFour (sheetRead (B.a j) χa) (C.ascending.curve (outward (!rev) s)) (D w) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨O, hO, hDisk, hSmooth⟩ := Aa.smooth_near
  have hγ := curve_smooth C.ascending
  have hL (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      Injective (fderiv ℝ (sourceMap (C.ascending.curve) (!rev)) (s : ℂ)) ∧
      ∀ w : ℂ, mfderiv IFour JFour N.model.chart (0,(s : ℂ)) (0,w) =
        mfderiv IPlane JFour (sheetRead (B.a j) χa) (C.ascending.curve (outward (!rev) s))
          (fderiv ℝ (sourceMap (C.ascending.curve) (!rev)) (s : ℂ) w) := by
    have hSeg : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1,hs.2.trans hb₀⟩
    have hT : outward (!rev) s ∈ trim 0 := by
      cases rev
      · simpa [outward,trim] using reverse_mem s hSeg
      · simpa [outward,trim] using hSeg
    have hS : (s : ℂ) ∈ ball (0 : ℂ) N.model.radius := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt hbN
    have hP := hRa ⟨outward (!rev) s, hT, rfl⟩
    have hP' : C.ascending.curve (outward (!rev) s) ∈ O := hDisk (ball_subset_closedBall hP)
    have hEq : sourceMap (C.ascending.curve) (!rev) (s : ℂ) = C.ascending.curve (outward (!rev) s) := by
      simp [sourceMap]
    have hf : MDifferentiableAt IPlane JFour (sheetRead (B.a j) χa)
        (sourceMap (C.ascending.curve) (!rev) (s : ℂ)) := by
      rw [hEq]
      exact (hSmooth.contMDiffAt (hO.mem_nhds hP')).mdifferentiableAt (by simp)
    have h := sourceMap_derivative_from_ascending_axis N.model (sheetRead (B.a j) χa)
      (C.ascending.curve) (!rev) hγ rfl hS hf
    refine ⟨h.1,fun w => (h.2 w).trans ?_⟩
    exact congrArg (fun z : ℂ => (mfderiv IPlane JFour (sheetRead (B.a j) χa) z
      (fderiv ℝ (sourceMap (C.ascending.curve) (!rev)) (s : ℂ) w) : VFour)) hEq
  intro s hs
  obtain ⟨hInj,hAxis⟩ := hL s hs
  have hPos := lower_source_transition_positive N.ascSource (fun s hs => (hL s hs).1) s hs
  have hPos' := hPos
  rw [lower_corner_source_chart_exact N.ascSource] at hPos'
  obtain ⟨hOne,hImag⟩ := sourceMap_at_real_derivative (C.ascending.curve) hγ (!rev) s
  exact ⟨hInj,hPos,hOne,hImag,sourceMap_lower_scalar_sign (C.ascending.curve) hγ (!rev) s hInj hPos',hAxis⟩

end Poincare4D.H3.OriginalNativeLens
