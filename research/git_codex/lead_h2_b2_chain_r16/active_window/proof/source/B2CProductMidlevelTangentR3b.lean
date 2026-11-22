import B2CProductAxisLimitsR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical

namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def birthExpandingAxesR3b : (Fin 2 → ℝ) →L[ℝ] E5 :=
  ContinuousLinearMap.pi fun i =>
    if i = 1 then ContinuousLinearMap.proj 0 else
    if i = 2 then ContinuousLinearMap.proj 1 else 0

def birthContractingAxesR3b : (Fin 2 → ℝ) →L[ℝ] E5 :=
  ContinuousLinearMap.pi fun i =>
    if i = 3 then ContinuousLinearMap.proj 0 else
    if i = 4 then ContinuousLinearMap.proj 1 else 0

theorem birthExpandingAxes_injectiveR3b : Injective birthExpandingAxesR3b := by
  intro x y h
  ext i
  fin_cases i
  · exact congrFun h (1 : Fin 5)
  · exact congrFun h (2 : Fin 5)

theorem birthContractingAxes_injectiveR3b : Injective birthContractingAxesR3b := by
  intro x y h
  ext i
  fin_cases i
  · exact congrFun h (3 : Fin 5)
  · exact congrFun h (4 : Fin 5)

/-- The two literal birth planes give the exact kernel of the actual
native middle level after transport through the height chart. -/
theorem product_midlevel_tangent_splitR3b (B : B2CProductBornStateR3b) :
    let J : E5 →L[ℝ] TangentSpace nativeModel (B.e 0) := mfderiv 𝓘(ℝ,E5) nativeModel B.e 0
    Injective (J ∘L birthExpandingAxesR3b) ∧ Injective (J ∘L birthContractingAxesR3b) ∧
    LinearMap.range (J ∘L birthExpandingAxesR3b).toLinearMap ⊔
      LinearMap.range (J ∘L birthContractingAxesR3b).toLinearMap =
      LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) B.T.val.f (B.e 0)).toLinearMap := by
  let J := mfderiv 𝓘(ℝ,E5) nativeModel B.e (0 : E5)
  let L := mfderiv nativeModel 𝓘(ℝ,ℝ) B.T.val.f (B.e 0)
  have ha : axis 0 = (0 : E5) := by
    ext i
    by_cases hi : i = 0 <;> simp [axis,hi]
  have ho : (0 : E5) ∈ B.openBox := ha ▸ B.center_in
    ⟨by linarith [B.r_pos],B.r_pos.le⟩
  have hz := B.box_source (B.openBox_sub ho)
  let hdiffeo := B.e.isLocalDiffeomorphAt _ _ _ hz
  let hJ := hdiffeo.mfderivToContinuousLinearEquiv (by simp)
  have hJe : hJ.toContinuousLinearMap = J :=
    hdiffeo.mfderivToContinuousLinearEquiv_coe (by simp)
  have hJi : Injective J := by rw [← hJe]; exact hJ.injective
  have hJs : Surjective J := by rw [← hJe]; exact hJ.surjective
  have hg : B.T.val.f ∘ B.e =ᶠ[𝓝 (0 : E5)]
      (fun z => (1/2 : ℝ) + birth (3*B.r^2) z) :=
    eventuallyEq_of_mem (B.openBox_open.mem_nhds ho) (fun _ hz => B.box_height (B.openBox_sub hz))
  have hcomp := mfderiv_comp (0 : E5)
    ((B.T.val.smooth (B.e 0)).mdifferentiableAt (by simp))
    (B.e.mdifferentiableAt (by simp) hz)
  have hd (v : E5) : L (J v) = -(3*B.r^2)*v 0 := by
    have hD := DFunLike.congr_fun hcomp v
    rw [mfderiv_eq_fderiv,hg.fderiv_eq,fderiv_const_add,fderiv_birth] at hD
    change birthD (3*B.r^2) 0 v = L (J v) at hD
    rw [← hD]
    simp [birthD]
  refine ⟨hJi.comp birthExpandingAxes_injectiveR3b,hJi.comp birthContractingAxes_injectiveR3b,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    apply LinearMap.mem_ker.mpr
    change L (J (birthExpandingAxesR3b x) + J (birthContractingAxesR3b y)) = 0
    rw [← map_add,hd]
    change -(3*B.r^2) * (birthExpandingAxesR3b x 0 + birthContractingAxesR3b y 0) = 0
    simp [birthExpandingAxesR3b,birthContractingAxesR3b]
  · intro hv
    obtain ⟨z,rfl⟩ := hJs v
    have h0 : L (J z) = 0 := LinearMap.mem_ker.mp hv
    rw [hd] at h0
    have hfac : -(3*B.r^2) ≠ 0 := neg_ne_zero.mpr (by positivity [B.r_pos])
    have hz0 := (mul_eq_zero.mp h0).resolve_left hfac
    obtain ⟨a,b,hab⟩ := literal_transverse_split z hz0
    have he : z = birthExpandingAxesR3b a + birthContractingAxesR3b b := by
      rw [hab]
      apply funext
      intro i
      fin_cases i <;> simp [birthExpandingAxesR3b,birthContractingAxesR3b]
    exact Submodule.mem_sup.mpr ⟨J (birthExpandingAxesR3b a),⟨a,rfl⟩,
      J (birthContractingAxesR3b b),⟨b,rfl⟩,by rw [← map_add,← he]⟩

end Poincare4D.B2S
