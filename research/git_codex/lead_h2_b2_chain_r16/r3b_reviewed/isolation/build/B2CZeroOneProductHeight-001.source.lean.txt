import B2CZeroOneNativeBirthHeight
import B2CProductBornStateR3b
import B2CStandaloneTransferR3b

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem product_window_room (S : MorseState productBoundaryR2) {x : ProductNativeR3b}
    (hx : S.f x ∈ Icc productBirthOuterA productBirthOuterB) :
    x ∈ originalCancellationRoom productBoundaryR2 := by
  refine ⟨by change x ∈ interior (univ : Set ProductNativeR3b); simp,?_⟩
  intro h
  exact b2c_active_fixed_point_side (S := S) compactProductA3b ⟨h,mem_univ _⟩
    (by change (1/8 : ℝ) < 1/4; norm_num)
    (by change (3/4 : ℝ) < 1-1/8; norm_num) hx

theorem product_window_nativeInterior (S : MorseState productBoundaryR2) {x : ProductNativeR3b}
    (hx : S.f x ∈ Icc productBirthOuterA productBirthOuterB) : nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ nativeModel.boundary ProductNativeR3b
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
  intro hb
  exact (product_window_room S hx).2 (subset_closure (productBoundaryR2.faces_in hb))

theorem exists_product_zero_one_height :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 ProductNativeR3b ∞,
      Nonempty (NativeBirthHeight productSeedR2 e productBirthOuterA (1/2) productBirthOuterB) := by
  let x := productLiftR2 (Classical.choice (inferInstance : Nonempty Sphere4),
    ⟨1/2, by constructor <;> norm_num⟩)
  have hx : productSeedR2.f x = 1/2 := rfl
  have hreg : ¬ IsCriticalPointAt nativeModel productSeedR2.f x := by
    intro h
    have h' : x ∈ Crit productSeedR2 := ⟨mem_univ _,h⟩
    rw [productCrit_emptyR2] at h'
    exact h'
  have hwin : productSeedR2.f x ∈ Icc productBirthOuterA productBirthOuterB := by
    rw [hx]
    constructor <;> norm_num
  have hroom := product_window_room productSeedR2 hwin
  have hint := product_window_nativeInterior productSeedR2 hwin
  obtain ⟨e,he,he0,hlevel⟩ := exists_native_regular_height_chart productSeedR2 x hint hreg
  have hlevel' : ∀ y ∈ e.source, productSeedR2.f (e y) = 1/2 + y 0 := by
    simpa only [hx] using hlevel
  obtain ⟨B⟩ :=
    ZeroOne.exists_native_birth_height productSeedR2 e he (he0.symm ▸ hroom)
      (he0.symm ▸ hreg) (a := productBirthOuterA) (b := productBirthOuterB)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlevel'
  exact ⟨e,⟨B⟩⟩

end Poincare4D.B2S.ZeroOne
