import B2CZeroOneProductHeight
import B2CZeroOneNativeBirthState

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

/-- One actual birth in the compact product. Its two native centers have indices zero and one. -/
structure ProductBorn where
  e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 ProductNativeR3b ∞
  birth : NativeBirthHeight productSeedR2 e productBirthOuterA (1/2) productBirthOuterB
  T : AdmissibleState compactProductA3b
  height : T.val.f = birth.f

namespace ProductBorn

def p (B : ProductBorn) := B.e (axis B.birth.localBirth.r)

def q (B : ProductBorn) := B.e (axis (-B.birth.localBirth.r))

theorem critical (B : ProductBorn) : Crit B.T.val = {B.p,B.q} := by
  change {x | x ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel B.T.val.f x} = _
  rw [B.height,B.birth.critical_exact,productCrit_emptyR2,empty_union]
  rfl

theorem p_height (B : ProductBorn) :
    B.T.val.f B.p = 1/2 - 2 * B.birth.localBirth.r^3 := by
  rw [B.height]
  exact B.birth.low_value

theorem q_height (B : ProductBorn) :
    B.T.val.f B.q = 1/2 + 2 * B.birth.localBirth.r^3 := by
  rw [B.height]
  exact B.birth.high_value

theorem p_index (B : ProductBorn) : Index B.T.val B.p = 0 := by
  change morseIndex nativeModel B.T.val.f B.p = 0
  rw [B.height]
  exact B.birth.low_index

theorem q_index (B : ProductBorn) : Index B.T.val B.q = 1 := by
  change morseIndex nativeModel B.T.val.f B.q = 1
  rw [B.height]
  exact B.birth.high_index

theorem band_room (B : ProductBorn) {x : ProductNativeR3b}
    (hx : B.T.val.f x ∈ Icc productBirthOuterA productBirthOuterB) :
    x ∈ originalCancellationRoom productBoundaryR2 := product_window_room B.T.val hx

theorem band_nativeInterior (B : ProductBorn) {x : ProductNativeR3b}
    (hx : B.T.val.f x ∈ Icc productBirthOuterA productBirthOuterB) :
    nativeModel.IsInteriorPoint x := product_window_nativeInterior B.T.val hx

end ProductBorn

theorem exists_product_zero_one_born_state : Nonempty ProductBorn := by
  obtain ⟨e,⟨B⟩⟩ := exists_product_zero_one_height
  have hempty : oldMorseChartRegions productSeedR2 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨z,_⟩ := mem_iUnion.mp hy
    have hz := z.property
    exact Set.notMem_empty (z.val) (productCrit_emptyR2 ▸ hz)
  obtain ⟨F,T,hT,_,_⟩ := ZeroOne.exists_native_birth_state B (by rw [hempty]; exact disjoint_empty _)
  have hc : Crit T = {e (axis B.localBirth.r),e (axis (-B.localBirth.r))} := by
    change {x | x ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel T.f x} = _
    rw [hT,B.critical_exact,productCrit_emptyR2,empty_union]
  have hTB : ∀ z ∈ Crit T, T.f z ∈ Ioo compactProductA3b.δ (1-compactProductA3b.δ) := by
    intro z hz
    rw [hc] at hz
    have hWin : T.f z ∈ Ioo productBirthOuterA productBirthOuterB := by
      rw [hT]
      have hExt (x : ProductNativeR3b) (h : x ∈ e '' B.localBirth.K) :
          B.f x ∈ Ioo productBirthOuterA productBirthOuterB := by
        obtain ⟨y,hy,rfl⟩ := h
        exact B.new_band y (B.localBirth.inside hy)
      rcases hz with (rfl | rfl)
      · exact hExt _ B.low_in_support
      · exact hExt _ B.high_in_support
    have ha : (1/4 : ℝ) < T.f z := hWin.1
    have hb : T.f z < (3/4 : ℝ) := hWin.2
    change T.f z ∈ Ioo (1/8 : ℝ) (1-1/8)
    exact ⟨by linarith,by linarith⟩
  exact ⟨⟨e,B,⟨T,hTB⟩,hT⟩⟩

end Poincare4D.B2S.ZeroOne
