import B2SOriginalRecenterMixedDifferentials
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {X : OneCrossing C}

omit [T2Space P] in
private def plaqueModelDeriv (y : W U) :
    TangentSpace nativeModel y ≃L[ℝ] TangentSpace fiveModel y :=
  (modelChange U).mfderivToContinuousLinearEquiv (by simp) y

omit [T2Space P] in
private theorem height_mfderiv_plaqueModelDeriv (y : W U) (w : TangentSpace nativeModel y) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) S.f y (plaqueModelDeriv y w) =
      mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w := by
  have hc := mfderiv_comp y
    ((original_height_smooth_five S).mdifferentiableAt (by simp) (x := y))
    (((modelChange U).contMDiff y).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun hc w).symm

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
private theorem plaqueModelDeriv_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → W U} (hg : ContMDiff 𝓘(ℝ,E) nativeModel ∞ g)
    {y : W U} (hy : g 0 = y) (w : E) :
    plaqueModelDeriv y (mfderiv 𝓘(ℝ,E) nativeModel g 0 w) =
      mfderiv 𝓘(ℝ,E) fiveModel g 0 w := by
  have hc := mfderiv_comp 0 (((modelChange U).contMDiff (g 0)).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp) (x := (0 : E)))
  have hev := DFunLike.congr_fun hc w
  let a : W U → TangentSpace nativeModel y →L[ℝ] TangentSpace fiveModel y :=
    fun z => mfderiv nativeModel fiveModel (modelChange U) z
  change mfderiv 𝓘(ℝ,E) fiveModel g 0 w = a (g 0) (mfderiv 𝓘(ℝ,E) nativeModel g 0 w) at hev
  rw [hy] at hev
  exact hev.symm

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- The two actual recentered original plaques give the complementary
mixed-kernel span at the prescribed common level, with the literal
derivative of the original native model change. -/
theorem actual_mixed_kernel_span_at_height {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    ∀ z ∈ oldHeightKernel S (X.gamma (B.plaqueTime s)),
      ∃ l ∈ oldHeightKernel S (X.gamma (B.plaqueTime s)),
      ∃ r ∈ oldHeightKernel S (X.gamma (B.plaqueTime s)),
        (mixedDifferential B (X.gamma (B.plaqueTime s)) l).1 = 0 ∧
        (mixedDifferential B (X.gamma (B.plaqueTime s)) r).2 = 0 ∧ l + r = z := by
  let y := X.gamma (B.plaqueTime s)
  let K := (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y).toLinearMap.ker
  let e := plaqueModelDeriv y
  let u : (Fin (Index S C.q - 1) → ℝ) →ₗ[ℝ] TangentSpace nativeModel y :=
    (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel (B.recenterPlaque s ∘ X.u) 0).toLinearMap
  let v : (Fin (5 - Index S C.p - 1) → ℝ) →ₗ[ℝ] TangentSpace nativeModel y :=
    (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel (B.recenterPlaque s ∘ X.v) 0).toLinearMap
  have ht : u.range ⊔ v.range = K := B.recenter_transverse hs
  have hh (a : TangentSpace nativeModel y) : e a ∈ oldHeightKernel S y ↔ a ∈ K := by
    change mfderiv fiveModel 𝓘(ℝ,ℝ) S.f y (e a) = 0 ↔
      mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y a = 0
    exact (congrArg (· = 0) (height_mfderiv_plaqueModelDeriv (S := S) y a)).to_iff
  have hu : (B.recenterPlaque s ∘ X.u) 0 = y := by
    rw [Function.comp_apply, X.u_zero, B.recenterPlaque_zero hs]
  have hv : (B.recenterPlaque s ∘ X.v) 0 = y := by
    rw [Function.comp_apply, X.v_zero, B.recenterPlaque_zero hs]
  intro z hz
  have hz' : e.symm z ∈ K := (hh _).mp (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz)
  rw [← ht] at hz'
  obtain ⟨_, ⟨u₀, rfl⟩, _, ⟨v₀, rfl⟩, huv⟩ := Submodule.mem_sup.mp hz'
  have huK : u.range ≤ K := ht ▸ le_sup_left
  have hvK : v.range ≤ K := ht ▸ le_sup_right
  refine ⟨e (v v₀), (hh _).mpr (hvK ⟨v₀, rfl⟩),
    e (u u₀), (hh _).mpr (huK ⟨u₀, rfl⟩), ?_, ?_, ?_⟩
  · change (mixedDifferential B y (plaqueModelDeriv y
        (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel (B.recenterPlaque s ∘ X.v) 0 v₀))).1 = 0
    rw [plaqueModelDeriv_mfderiv ((B.recenterPlaque_smooth s).comp X.v_smooth) hv]
    exact B.recenter_lower_mixed_derivative_zero hs v₀
  · change (mixedDifferential B y (plaqueModelDeriv y
        (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel (B.recenterPlaque s ∘ X.u) 0 u₀))).2 = 0
    rw [plaqueModelDeriv_mfderiv ((B.recenterPlaque_smooth s).comp X.u_smooth) hu]
    exact B.recenter_upper_mixed_derivative_zero hs u₀
  · rw [add_comm, ← map_add, huv, e.apply_symm_apply]

/-- Every admitted original orbit point is one of the recentered levels. -/
theorem actual_orbit_point_eq_plaque_center {x : W U}
    (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma) :
    x = X.gamma (B.plaqueTime (S.f x)) := by
  obtain ⟨t, rfl⟩ := hγ
  exact congrArg X.gamma ((crossing_height_strictAnti X).injective
    (B.plaque_center_height (B.height_mem hx)).symm)

/-- The original two mixed reads are jointly injective to first order along
the original height kernel at every admitted point on the same crossing. -/
theorem actual_mixed_injective_on_heightKernel {x : W U}
    (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma) :
    InjOn (mixedDifferential B x) (oldHeightKernel S x) := by
  apply B.mixed_injective_of_kernel_span hx hγ
  have h := B.actual_mixed_kernel_span_at_height (B.height_mem hx)
  rwa [← B.actual_orbit_point_eq_plaque_center hx hγ] at h

end OriginalCommonRegularTube
end Poincare4D.B2S
