import B2SHeightMixedTarget

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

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
theorem heightMixed_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,HeightMixedSpace C) ∞ (heightMixed B) B.domain := by
  have hp : ContMDiffOn fiveModel 𝓘(ℝ,LowerMixed C) ∞ (lowerMixedRead B) B.domain :=
    (ModelField.negPartL (lowerChart C).hk).contDiff.contMDiff.comp_contMDiffOn B.both_reads_smooth.1
  have hq : ContMDiffOn fiveModel 𝓘(ℝ,UpperMixed C) ∞ (upperMixedRead B) B.domain :=
    (ModelField.posPartL (upperNativeChart C).hk).contDiff.contMDiff.comp_contMDiffOn B.both_reads_smooth.2
  exact (original_height_smooth_five S).contMDiffOn.prodMk_space (hp.prodMk_space hq)

omit [T2Space P] in
theorem heightMixed_deriv {x : W U} (hx : x ∈ B.domain) :
    HasMFDerivAt fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) x
      ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).prod (mixedDifferential B x)) := by
  have hp : MDifferentiableAt fiveModel 𝓘(ℝ,LowerMixed C) (lowerMixedRead B) x :=
    ((ModelField.negPartL (lowerChart C).hk).contDiff.contDiffAt.comp_contMDiffAt
      (B.both_reads_smooth.1.contMDiffAt (B.open_tube.mem_nhds hx))).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt fiveModel 𝓘(ℝ,UpperMixed C) (upperMixedRead B) x :=
    ((ModelField.posPartL (upperNativeChart C).hk).contDiff.contDiffAt.comp_contMDiffAt
      (B.both_reads_smooth.2.contMDiffAt (B.open_tube.mem_nhds hx))).mdifferentiableAt (by simp)
  have hf := ((original_height_smooth_five S).contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hm : HasMFDerivAt fiveModel 𝓘(ℝ,LowerMixed C × UpperMixed C)
      (fun y => (lowerMixedRead B y, upperMixedRead B y)) x (mixedDifferential B x) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hp.hasMFDerivAt.prodMk hq.hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hf.hasMFDerivAt.prodMk hm

theorem heightMixed_deriv_injective {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
    (hs : transportedKernelSpan B x) :
    Injective (mfderiv fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) x) := by
  have hi := B.mixed_injective_of_transported_kernel_span hx hγ hs
  rw [(heightMixed_deriv B hx).mfderiv]
  intro v w he
  let d : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x
  have ht : (d v, mixedDifferential B x v) = (d w, mixedDifferential B x w) := he
  have h0 : d (v - w) = 0 := by
    rw [map_sub, show d v = d w from congrArg Prod.fst ht, sub_self]
  have hM : mixedDifferential B x (v - w) = 0 := by
    rw [map_sub, show mixedDifferential B x v = mixedDifferential B x w from congrArg Prod.snd ht,
      sub_self]
  exact sub_eq_zero.mp (hi h0 (Submodule.zero_mem _) (hM.trans (map_zero _).symm))

omit [T2Space P] in
theorem heightMixedSpace_finrank (C : NativePair S) : Module.finrank ℝ (HeightMixedSpace C) = 5 := by
  change Module.finrank ℝ (ℝ × (LowerMixed C × UpperMixed C)) = 5
  rw [Module.finrank_prod, Module.finrank_self, OriginalCommonRegularTube.mixed_target_finrank C]

theorem heightMixed_deriv_bijective {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
    (hs : transportedKernelSpan B x) :
    Bijective (mfderiv fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) x) := by
  let A := mfderiv fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) x
  have hi := heightMixed_deriv_injective B hx hγ hs
  have hdim : Module.finrank ℝ (TangentSpace fiveModel x) = Module.finrank ℝ (HeightMixedSpace C) := by
    rw [heightMixedSpace_finrank C]
    change Module.finrank ℝ (Fin 5 → ℝ) = 5
    simp
  have hsurj : Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨hi, hsurj⟩

end Poincare4D.B2S
