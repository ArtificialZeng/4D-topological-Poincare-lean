import B2CBandedSeedHeightR3b
import B2CIntrinsicOrderingR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

private theorem reference_rate_continuous : Continuous (dfV fiveModel D.base D.Vref) := by
  have hF : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ D.base :=
    D.smooth.comp (modelChange U).symm.contMDiff
  have hV : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,D.Vref x⟩ : TangentBundle fiveModel (W U))) := D.Vref_smooth
  have hD : ContMDiff fiveModel.tangent (𝓘(ℝ,ℝ)).tangent ∞
      (tangentMap fiveModel 𝓘(ℝ,ℝ) D.base) :=
    hF.contMDiff_tangentMap (by simp)
  have hT := (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,ℝ) (⊤ : ℕ∞)).contMDiff
  let : ChartedSpace (ModelProd ℝ ℝ) (ModelProd ℝ ℝ) := chartedSpaceSelf _
  have hproj : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun v : ModelProd ℝ ℝ => v.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_snd : ContDiff ℝ ∞ (fun v : ℝ × ℝ => v.2)).contMDiff
  exact (hproj.comp (hT.comp (hD.comp hV))).continuous

/-- A reference height already known to be Morse in the middle band
needs no height perturbation. Only its descending field is corrected. -/
structure B2CReferenceMorseBandR3b (A : AdmissibleInputR3 D) : Prop where
  physical_marked : nativeModel.boundary (W U) ∩ Z.carrier ⊆ D.N
  finite : {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel D.base x}.Finite
  nondegenerate : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel D.base x →
    IsNondegenerateCriticalPointAt nativeModel D.base x
  middle : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel D.base x → D.base x ∈ Ioo A.δ (1-A.δ)

/-- The compact working set is exactly where the reference descent fails. -/
def bandedSeedHeight_of_reference_morseR3b {A : AdmissibleInputR3 D}
    (H : B2CReferenceMorseBandR3b A) : B2CBandedSeedHeightR3b A := by
  let K := Z.carrier ∩ (dfV fiveModel D.base D.Vref) ⁻¹' Ici 0
  have hKN {x : W U} (hx : x ∈ K) : x ∉ closure D.N := by
    intro hn
    exact (not_lt_of_ge hx.2) (A.toAdmissibleInput.closed_collar_descent x ⟨hn,hx.1⟩)
  refine {
    f := D.base
    smooth := D.smooth
    range := D.range
    K := K
    compact := Z.compact.inter_right (isClosed_Ici.preimage reference_rate_continuous)
    clear := ?_
    physical := ?_
    eq_off := fun _ _ => rfl
    descent_off := ?_
    finite := H.finite
    critical_in := ?_
    nondegenerate := H.nondegenerate
    middle := H.middle }
  · intro x hx
    refine ⟨?_,hKN hx⟩
    by_contra hi
    exact hKN hx (subset_closure (A.frontier_in ⟨subset_closure hx.1,hi⟩))
  · intro x hx
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    intro he
    exact hKN hx (subset_closure (H.physical_marked ⟨he,hx.1⟩))
  · intro x hx hK
    exact lt_of_not_ge (fun h => hK ⟨hx,h⟩)
  · intro x hx hc
    refine ⟨hx,?_⟩
    have h := (isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates D.base x).2 hc
    change mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x = 0 at h
    change 0 ≤ dfV fiveModel D.base D.Vref x
    unfold dfV
    rw [h,ContinuousLinearMap.zero_apply]
    exact le_rfl

theorem b2s1R3b_of_reference_morse_band [SecondCountableTopology P]
    {A : AdmissibleInputR3 D} (H : B2CReferenceMorseBandR3b A) : B2S1R3b A := by
  let : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  exact b2s1R3b_of_banded_seed_height (bandedSeedHeight_of_reference_morseR3b H)

end Poincare4D.B2S.StandaloneR3b
