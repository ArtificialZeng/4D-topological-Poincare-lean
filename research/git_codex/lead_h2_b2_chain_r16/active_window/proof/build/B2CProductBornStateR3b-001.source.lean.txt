import B2CStatementsR3b
import B2CNativeWideBirthR3b
import B2SNativeBirthState
import B2CProductBandGeometry
import B2CProductAmbientPairR3

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev ProductNativeR3b := W productCapR2

def compactProductA3b : AdmissibleInputR3 productBoundaryR2 :=
  productCollarBandR3 (1/8) le_rfl (by norm_num)

abbrev productBirthOuterA : ℝ := 1/4
abbrev productBirthOuterB : ℝ := 3/4

/-- One actual birth in the compact H2 product. The room with the exact
cubic normal form is retained for the orbit construction. -/
structure B2CProductBornStateR3b where
  e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 ProductNativeR3b ∞
  birth : NativeBirthHeight productSeedR2 e productBirthOuterA (1/2) productBirthOuterB
  l : ℝ
  R : ℝ
  positive_R : 0 < R
  axial_margin : 3*birth.localBirth.r < l
  transverse_margin : 256*birth.localBirth.r^3 < R^2
  core_in : literalCoordinates ⁻¹' (Ioo (-l) l ×ˢ ball (0 : BirthTrans) R) ⊆ ball 0 birth.δ
  core_bump : EqOn birth.localBirth.bump 1
    (literalCoordinates ⁻¹' (Ioo (-l) l ×ˢ ball (0 : BirthTrans) R))
  T : AdmissibleState compactProductA3b
  height : T.val.f = birth.f

namespace B2CProductBornStateR3b

def p (B : B2CProductBornStateR3b) := B.e (axis B.birth.localBirth.r)

def q (B : B2CProductBornStateR3b) := B.e (axis (-B.birth.localBirth.r))

theorem critical (B : B2CProductBornStateR3b) : Crit B.T.val = {B.p,B.q} := by
  change {x | x ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel B.T.val.f x} = _
  rw [B.height,B.birth.critical_exact,productCrit_emptyR2,empty_union]
  rfl

theorem p_height (B : B2CProductBornStateR3b) :
    B.T.val.f B.p = 1/2 - 2 * B.birth.localBirth.r^3 := by
  rw [B.height]
  exact B.birth.low_value

theorem q_height (B : B2CProductBornStateR3b) :
    B.T.val.f B.q = 1/2 + 2 * B.birth.localBirth.r^3 := by
  rw [B.height]
  exact B.birth.high_value

theorem p_index (B : B2CProductBornStateR3b) : Index B.T.val B.p = 2 := by
  change morseIndex nativeModel B.T.val.f B.p = 2
  rw [B.height]
  exact B.birth.low_index

theorem q_index (B : B2CProductBornStateR3b) : Index B.T.val B.q = 3 := by
  change morseIndex nativeModel B.T.val.f B.q = 3
  rw [B.height]
  exact B.birth.high_index

theorem born_core_height (B : B2CProductBornStateR3b) {y : E5}
    (hy : y ∈ literalCoordinates ⁻¹' (Ioo (-B.l) B.l ×ˢ ball (0 : BirthTrans) B.R)) :
    B.T.val.f (B.e y) = 1/2 + Poincare4D.B2S.birth (3*B.birth.localBirth.r^2) y := by
  have hone : B.birth.localBirth.bump y = (1:ℝ) := B.core_bump hy
  rw [B.height,B.birth.on_chart y (B.core_in hy),B.birth.localBirth.formula,hone,one_mul]
  ring

theorem band_room (B : B2CProductBornStateR3b) {x : ProductNativeR3b}
    (hx : B.T.val.f x ∈ Icc productBirthOuterA productBirthOuterB) :
    x ∈ originalCancellationRoom productBoundaryR2 := by
  refine ⟨by change x ∈ interior (univ : Set ProductNativeR3b); simp,?_⟩
  intro h
  exact b2c_active_fixed_point_side (S := B.T.val) compactProductA3b ⟨h,mem_univ _⟩
    (by norm_num [compactProductA3b,productCollarBandR3]) (by norm_num [compactProductA3b,productCollarBandR3]) hx

theorem band_nativeInterior (B : B2CProductBornStateR3b) {x : ProductNativeR3b}
    (hx : B.T.val.f x ∈ Icc productBirthOuterA productBirthOuterB) : nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ nativeModel.boundary ProductNativeR3b
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
  intro hb
  exact (B.band_room hx).2 (subset_closure (productBoundaryR2.faces_in hb))

end B2CProductBornStateR3b

theorem exists_product_born_stateR3b : Nonempty B2CProductBornStateR3b := by
  let x := productLiftR2 (Classical.choice (inferInstance : Nonempty Sphere4),
    ⟨1/2, by constructor <;> norm_num⟩)
  have hx : productSeedR2.f x = 1/2 := rfl
  have hreg : ¬ IsCriticalPointAt nativeModel productSeedR2.f x := by
    intro h
    have h' : x ∈ Crit productSeedR2 := ⟨mem_univ _,h⟩
    rw [productCrit_emptyR2] at h'
    exact h'
  have hroom : x ∈ originalCancellationRoom productBoundaryR2 := by
    refine ⟨by change x ∈ interior (univ : Set ProductNativeR3b); simp,?_⟩
    intro hn
    exact b2c_active_fixed_point_side (S := productSeedR2) compactProductA3b
      ⟨hn,mem_univ _⟩
      (by norm_num [compactProductA3b,productCollarBandR3] : compactProductA3b.δ < (1/4 : ℝ))
      (by norm_num [compactProductA3b,productCollarBandR3] : (3/4 : ℝ) < 1 - compactProductA3b.δ)
      (by simp [hx]; norm_num)
  have hint : nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ nativeModel.boundary ProductNativeR3b
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
    intro h
    exact hroom.2 (subset_closure (productBoundaryR2.faces_in h))
  obtain ⟨e,he,he0,hlevel⟩ := exists_native_regular_height_chart productSeedR2 x hint hreg
  have hlevel' : ∀ y ∈ e.source, productSeedR2.f (e y) = 1/2 + y 0 := by
    simpa only [hx] using hlevel
  obtain ⟨B,l,R,hR,hl,htr,hcore,hbump⟩ :=
    exists_native_wide_birth_heightR3b productSeedR2 e he (he0.symm ▸ hroom)
      (he0.symm ▸ hreg) (a := productBirthOuterA) (b := productBirthOuterB)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlevel'
  have hempty : oldMorseChartRegions productSeedR2 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨z,_⟩ := mem_iUnion.mp hy
    have hz := z.property
    exact Set.notMem_empty (z.val) (productCrit_emptyR2 ▸ hz)
  obtain ⟨F,T,hT,_,_⟩ := exists_native_birth_state B (by rw [hempty]; exact disjoint_empty _)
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
  exact ⟨⟨e,B,l,R,hR,hl,htr,hcore,hbump,⟨T,hTB⟩,hT⟩⟩

end Poincare4D.B2S
