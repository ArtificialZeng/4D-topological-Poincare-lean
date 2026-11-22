import B2SOriginalMixedTarget

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

omit [T2Space P] in
/-- Differentiating the native projection in a tangent vector of constant
old height differentiates only the space argument of the joint flow. -/
theorem originalProjection_deriv_on_heightKernel (C : NativePair S)
    (c : ℝ) (x : W U) (v : TangentSpace fiveModel x) (hv : v ∈ oldHeightKernel S x) :
    mfderiv fiveModel fiveModel (C.flow.π c) x v =
      mfderiv fiveModel fiveModel (C.flow.flow (S.f x - c)) x v := by
  let F := fun z : ℝ × W U => C.flow.flow z.1 z.2
  let J := fun y : W U => (S.f y - c, y)
  let K := fun y : W U => (S.f x - c, y)
  have hf : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) S.f x :=
    (original_height_smooth_five S).contMDiffAt.mdifferentiableAt (by simp)
  have hc : HasMFDerivAt fiveModel 𝓘(ℝ,ℝ) (fun _ : W U => c) x 0 := hasMFDerivAt_const _ _
  let df : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x
  let dz : TangentSpace fiveModel x →L[ℝ] ℝ := df - 0
  have htime := hf.hasMFDerivAt.sub hc
  change HasMFDerivAt fiveModel 𝓘(ℝ,ℝ) (fun y => S.f y - c) x
    dz at htime
  have heq : dz = df := sub_zero _
  rw [heq] at htime
  have hJ := htime.prodMk (hasMFDerivAt_id (I := fiveModel) (x := x))
  have hK := (hasMFDerivAt_const (I := fiveModel) (I' := 𝓘(ℝ,ℝ)) (S.f x - c) x).prodMk
    (hasMFDerivAt_id (I := fiveModel) (x := x))
  have hF : MDifferentiableAt (𝓘(ℝ,ℝ).prod fiveModel) fiveModel F (J x) :=
    C.flow.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun (hF.hasMFDerivAt.comp x hJ).mfderiv v
  have hF' : MDifferentiableAt (𝓘(ℝ,ℝ).prod fiveModel) fiveModel F (K x) := hF
  have h2 := DFunLike.congr_fun (hF'.hasMFDerivAt.comp x hK).mfderiv v
  have hv' : df v = 0 := hv
  let A := mfderiv (𝓘(ℝ,ℝ).prod fiveModel) fiveModel F (J x)
  change _ = A (df v,v) at h1
  change _ = A (0,v) at h2
  rw [hv'] at h1
  exact h1.trans h2.symm

theorem originalProjection_crossing (C : NativePair S) (X : OneCrossing C)
    {c : ℝ} (hc : c ∈ Icc C.a C.b) {s t : ℝ}
    (hs : X.gamma s ∈ C.flow.regularFlowDomain c) (ht : S.f (X.gamma t) = c) :
    C.flow.π c (X.gamma s) = X.gamma t := by
  have hπ : C.flow.π c (X.gamma s) = X.gamma ((S.f (X.gamma s) - c) + s) :=
    (X.orbit _ _).symm
  have h := C.flow.f_π (original_height_smooth_five S) hc hs
  rw [hπ] at h
  have htime : (S.f (X.gamma s) - c) + s = t :=
    (crossing_height_strictAnti X).injective (h.trans ht.symm)
  rw [hπ, htime]

end Poincare4D.B2S
