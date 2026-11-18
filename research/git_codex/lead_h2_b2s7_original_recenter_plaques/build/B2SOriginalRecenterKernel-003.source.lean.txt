import B2SOriginalRecenterDerivative

noncomputable section

namespace Poincare4D.B2S

open Function

section KernelTransport

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

/-- Restrict the differential of flow followed by projection to its exact
height kernels. No normalization is needed at the source. -/
def recenterKernelEquiv
    (dx : E →ₗ[ℝ] ℝ) (dy : F →ₗ[ℝ] ℝ) (L A : E →ₗ[ℝ] F)
    (vx : E) (vy : F) (hL : Bijective L) (hLV : L vx = vy)
    (hx : dx vx ≠ 0) (hy : dy vy = -1)
    (hA : ∀ w, A w = L w + dy (L w) • vy) :
    dx.ker ≃ₗ[ℝ] dy.ker := by
  have himage (w : E) : A w ∈ dy.ker := by
    rw [LinearMap.mem_ker, hA, map_add, map_smul, smul_eq_mul, hy]
    ring
  let R : dx.ker →ₗ[ℝ] dy.ker := (A.comp dx.ker.subtype).codRestrict dy.ker fun w => himage w
  refine LinearEquiv.ofBijective R ⟨?_, ?_⟩
  · apply R.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hzero : A (w : E) = 0 := congrArg Subtype.val ((LinearMap.mem_ker.mp hw))
    have hW : L (w : E) = -(dy (L (w : E))) • vy := by
      have hz := hA (w : E)
      rw [hzero] at hz
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz.symm
    have heq : (w : E) = -(dy (L (w : E))) • vx := by
      apply hL.1
      rw [map_smul, hLV]
      exact hW
    have hwzero : dx (w : E) = 0 := w.2
    have hc := congrArg dx heq
    rw [hwzero, map_smul, smul_eq_mul] at hc
    have hcoeff : -(dy (L (w : E))) = 0 :=
      (mul_eq_zero.mp hc.symm).resolve_right hx
    apply Subtype.ext
    change (w : E) = 0
    rw [heq, hcoeff, zero_smul]
  · intro z
    obtain ⟨w, hw⟩ := hL.2 (z : F)
    let c : ℝ := dx w / dx vx
    have hmem : w - c • vx ∈ dx.ker := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
      have hc : c * dx vx = dx w := div_mul_cancel₀ _ hx
      rw [hc, sub_self]
    refine ⟨⟨w - c • vx, hmem⟩, Subtype.ext ?_⟩
    change A (w - c • vx) = (z : F)
    have hz : dy (z : F) = 0 := z.2
    have hav : A vx = 0 := by
      rw [hA, hLV, hy, neg_smul, one_smul, add_neg_cancel]
    rw [map_sub, map_smul, hav, smul_zero, sub_zero, hA, hw, hz, zero_smul, add_zero]

end KernelTransport

end Poincare4D.B2S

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

theorem original_height_native_orbit_rate (X : OneCrossing C) (t : ℝ) :
    (show ℝ from (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (X.gamma t))
      (toNativeField C.strip.V (X.gamma t))) < 0 := by
  rw [original_height_native_field C]
  have hr := originalOrbit_strict_heights X t
  have hne := crossing_gamma_ne_endpoints X t
  exact C.strip.neg _
    ⟨C.window.2.1.le.trans hr.1.le, hr.2.le.trans C.window.2.2.2.1.le⟩
    (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hne)

namespace OriginalCommonRegularTube

variable {X : OneCrossing C} (B : OriginalCommonRegularTube X)

omit [T2Space P] in
theorem recenter_native_mfderiv (s : ℝ) :
    mfderiv nativeModel nativeModel (B.recenterPlaque s) (X.gamma 0) =
      (mfderiv nativeModel nativeModel (C.flow.π s) (X.gamma (B.plaqueTime s))).comp
      (mfderiv nativeModel nativeModel (C.flow.flow (B.plaqueTime s)) (X.gamma 0)) := by
  have he := X.orbit (B.plaqueTime s) 0
  rw [add_zero] at he
  let x := X.gamma 0
  let y := X.gamma (B.plaqueTime s)
  let t := B.plaqueTime s
  have hc := mfderiv_comp x
    ((original_projection_native_smooth C s).mdifferentiableAt (by simp) (x := C.flow.flow t x))
    ((original_native_fixed_flow_smooth C t).mdifferentiableAt (by simp) (x := x))
  let d : W U → TangentSpace nativeModel y →L[ℝ] TangentSpace nativeModel y :=
    fun z => mfderiv nativeModel nativeModel (C.flow.π s) z
  change mfderiv nativeModel nativeModel (B.recenterPlaque s) x =
    (d (C.flow.flow t x)).comp (mfderiv nativeModel nativeModel (C.flow.flow t) x) at hc
  have he' : C.flow.flow t x = y := he.symm
  rw [he'] at hc
  exact hc

theorem recenter_kernel_iso_exists {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    ∃ e : (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (X.gamma 0)).toLinearMap.ker ≃ₗ[ℝ]
        (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (X.gamma (B.plaqueTime s))).toLinearMap.ker,
      ∀ w, (e w : TangentSpace nativeModel (X.gamma (B.plaqueTime s))) =
        mfderiv nativeModel nativeModel (B.recenterPlaque s) (X.gamma 0) w := by
  let x := X.gamma 0
  let y := X.gamma (B.plaqueTime s)
  let t := B.plaqueTime s
  let dx : TangentSpace nativeModel x →ₗ[ℝ] ℝ := (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x).toLinearMap
  let dy : TangentSpace nativeModel y →ₗ[ℝ] ℝ := (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y).toLinearMap
  let L : TangentSpace nativeModel x →ₗ[ℝ] TangentSpace nativeModel y :=
    (mfderiv nativeModel nativeModel (C.flow.flow t) x).toLinearMap
  let A : TangentSpace nativeModel x →ₗ[ℝ] TangentSpace nativeModel y :=
    (mfderiv nativeModel nativeModel (B.recenterPlaque s) x).toLinearMap
  let vx := toNativeField C.strip.V x
  let vy := toNativeField C.strip.V y
  have hf : C.flow.flow t x = y := by
    dsimp [t, x, y]
    simpa only [add_zero] using (X.orbit (B.plaqueTime s) 0).symm
  have hL : Bijective L :=
    ⟨original_native_fixed_flow_derivative_injective C t x,
      original_native_fixed_flow_derivative_surjective C t x⟩
  have hLV : L vx = vy := by
    change (mfderiv nativeModel nativeModel (C.flow.flow t) x) (toNativeField C.strip.V x)
      = toNativeField C.strip.V y
    rw [original_native_fixed_flow_derivative_field C t x, hf]
  have hx : dx vx ≠ 0 := ne_of_lt (original_height_native_orbit_rate X 0)
  have hy : dy vy = -1 := by
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y) (toNativeField C.strip.V y) = -1
    rw [original_height_native_field C]
    exact B.unit_rate (B.plaque_center_mem hs)
  have hA (w : TangentSpace nativeModel x) : A w = L w + dy (L w) • vy := by
    change (mfderiv nativeModel nativeModel (B.recenterPlaque s) (X.gamma 0)) w = _
    rw [B.recenter_native_mfderiv s]
    change mfderiv nativeModel nativeModel (C.flow.π s) y (L w) = _
    exact original_projection_native_derivative C (B.plaque_center_height hs) (L w)
  exact ⟨recenterKernelEquiv dx dy L A vx vy hL hLV hx hy hA, fun _ => rfl⟩

end OriginalCommonRegularTube
end Poincare4D.B2S
