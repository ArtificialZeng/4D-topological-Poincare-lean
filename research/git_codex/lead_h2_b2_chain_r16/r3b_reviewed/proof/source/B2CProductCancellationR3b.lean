import B2CProductSectionParamR3b
import B2CProductCrossingSectionsR3b
import B2CStandaloneTransferR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology Metric TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem injective_scaled {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousConstSMul ℝ F]
    (L : E →L[ℝ] F) {ρ : ℝ} (hρ : ρ ≠ 0) (hi : Injective L) :
    Injective ((ρ • L : E →L[ℝ] F) : E → F) := by
  intro x y h
  apply hi
  change ρ • L x = ρ • L y at h
  have hh := congrArg (fun z : F => ρ⁻¹ • z) h
  simpa only [smul_smul,inv_mul_cancel₀ hρ,one_smul] using hh

private theorem range_scaled {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousConstSMul ℝ F]
    (L : E →L[ℝ] F) {ρ : ℝ} (hρ : ρ ≠ 0) :
    LinearMap.range (ρ • L : E →L[ℝ] F).toLinearMap = LinearMap.range L.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨ρ • x,by simp⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨ρ⁻¹ • x,?_⟩
    change ρ • L (ρ⁻¹ • x) = L x
    rw [map_smul,smul_smul,mul_inv_cancel₀ hρ,one_smul]

variable {B : B2CProductBornStateR3b} (G : B2CProductCubicStripR3b B)

private def sectionsWithDimensions (n m : ℕ)
    (hn : n = Index B.T.val (productBornPairR3b G).q - 1)
    (hm : m = 5 - Index B.T.val (productBornPairR3b G).p - 1)
    (u : (Fin n → ℝ) → ProductNativeR3b) (v : (Fin m → ℝ) → ProductNativeR3b)
    (hu : ContMDiff 𝓘(ℝ,Fin n → ℝ) nativeModel ∞ u)
    (hv : ContMDiff 𝓘(ℝ,Fin m → ℝ) nativeModel ∞ v)
    (hu0 : u 0 = G.gamma 0) (hv0 : v 0 = G.gamma 0)
    (hul : ∀ z, B.T.val.f (u z) = B.T.val.f (G.gamma 0))
    (hvl : ∀ z, B.T.val.f (v z) = B.T.val.f (G.gamma 0))
    (huT : ∀ z, Tendsto (fun t => G.flow.flow t (u z)) atBot (𝓝 B.q))
    (hvT : ∀ z, Tendsto (fun t => G.flow.flow t (v z)) atTop (𝓝 B.p))
    (huI : Injective (mfderiv 𝓘(ℝ,Fin n → ℝ) nativeModel u 0))
    (hvI : Injective (mfderiv 𝓘(ℝ,Fin m → ℝ) nativeModel v 0))
    (htr : LinearMap.range (mfderiv 𝓘(ℝ,Fin n → ℝ) nativeModel u 0).toLinearMap ⊔
      LinearMap.range (mfderiv 𝓘(ℝ,Fin m → ℝ) nativeModel v 0).toLinearMap =
      LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) B.T.val.f (G.gamma 0)).toLinearMap) :
    B2CProductCrossingSectionsR3b G := by
  subst n
  subst m
  exact ⟨u,v,hu,hv,hu0,hv0,fun z _ => hul z,fun z _ => hvl z,
    fun z _ => huT z,fun z _ => hvT z,huI,hvI,htr⟩

/-- Both native sections have their signed limits in the same actual
cubic strip, and their tangent spaces span the actual middle level. -/
theorem exists_product_crossing_sectionsR3b : Nonempty (B2CProductCrossingSectionsR3b G) := by
  obtain ⟨u,ρ,hρ,hu,hu0,huS,hul,huD⟩ := exists_product_section_paramR3b G true
  obtain ⟨v,σ,hσ,hv,hv0,hvS,hvl,hvD⟩ := exists_product_section_paramR3b G false
  let J := mfderiv 𝓘(ℝ,E5) nativeModel B.e (0 : E5)
  change mfderiv 𝓘(ℝ,B2CSectionPlaneR3b) nativeModel u 0 = ρ • (J ∘L birthExpandingAxesR3b) at huD
  change mfderiv 𝓘(ℝ,B2CSectionPlaneR3b) nativeModel v 0 = σ • (J ∘L birthContractingAxesR3b) at hvD
  obtain ⟨hJu,hJv,htr⟩ := product_midlevel_tangent_splitR3b B
  have hn : 2 = Index B.T.val (productBornPairR3b G).q - 1 := by
    change 2 = Index B.T.val B.q - 1
    rw [B.q_index]
  have hm : 2 = 5 - Index B.T.val (productBornPairR3b G).p - 1 := by
    change 2 = 5 - Index B.T.val B.p - 1
    rw [B.p_index]
  refine ⟨sectionsWithDimensions G 2 2 hn hm u v hu hv hu0 hv0 hul hvl
    (fun z => G.section_ascends (huS z)) (fun z => G.section_descends (hvS z)) ?_ ?_ ?_⟩
  · rw [huD]
    exact injective_scaled _ hρ.ne' hJu
  · rw [hvD]
    exact injective_scaled _ hσ.ne' hJv
  · rw [huD,hvD,range_scaled _ hρ.ne',range_scaled _ hσ.ne']
    have hMid : G.gamma 0 = B.e 0 := by
      change G.flow.flow 0 (B.e (axis 0)) = _
      rw [G.flow.initial]
      congr 1
      funext i
      simp [axis]
    rw [hMid]
    exact htr

namespace StandaloneR3b

abbrev compactProductInputR3b := compactProductA3b.toStandalone

/-- The sections are produced from the actual cubic strip. -/
theorem product_cancellation_of_sectionsR3b {B : B2CProductBornStateR3b}
    (G : B2CProductCubicStripR3b B) :
    ∃ T : StandaloneR3b.AdmissibleState compactProductInputR3b,
      Changes B.T.val T.val ∧ Crit T.val = ∅ := by
  obtain ⟨R⟩ := exists_product_crossing_sectionsR3b G
  exact Poincare4D.B2S.product_cancellation_of_sectionsR3b G R

/-- The standalone cancellation leaf acts on the actual born state and
strip. There are two points before the move and exactly zero afterwards. -/
theorem exists_product_exercised_cancellationR3b :
    ∃ (S : StandaloneR3b.AdmissibleState compactProductInputR3b)
      (C : NativePair S.val) (_ : OneCrossing C)
      (T : StandaloneR3b.AdmissibleState compactProductInputR3b),
      StandaloneR3b.B2CActiveStripBand compactProductInputR3b S.val C.strip ∧
      C.p ≠ C.q ∧ Crit S.val = {C.p,C.q} ∧
      Changes S.val T.val ∧ Crit T.val = Crit S.val \ {C.p,C.q} ∧ Crit T.val = ∅ := by
  obtain ⟨B⟩ := exists_product_born_stateR3b
  obtain ⟨G⟩ := exists_cubic_product_stripR3b B
  obtain ⟨R⟩ := exists_product_crossing_sectionsR3b G
  let C := productBornPairR3b G
  let X := product_crossing_of_sectionsR3b G R
  have A : StandaloneR3b.B2CActiveStripBand compactProductInputR3b B.T.val C.strip := by
    have H := B.active_pair_strip G.strip G.flow
    exact ⟨H.a_in,H.b_in,H.fixed,H.defect_in⟩
  obtain ⟨T,hT,hcrit,_⟩ := StandaloneR3b.b2s7R3b_holds compactProductInputR3b B.T C A X
  refine ⟨B.T,C,X,T,A,?_,B.critical,hT,hcrit,?_⟩
  · exact C.distinct
  · rw [hcrit,B.critical]
    exact Set.sdiff_self

end StandaloneR3b
end Poincare4D.B2S
