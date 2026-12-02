import B2SHeightMixedDifferential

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

/-- Local inverse on an actual open coordinate patch, with smoothness on
both open sides. The derivative remains invertible after shrinking. -/
private theorem normed_smooth_inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) {f : E → F} (hf : ContDiffOn ℝ ∞ f G)
    {a : E} (ha : a ∈ G) (L : E ≃L[ℝ] F) (hL : HasFDerivAt f (L : E →L[ℝ] F) a) :
    ∃ j : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞, a ∈ j.source ∧
      j.source ⊆ G ∧ (fun z => j z) = f := by
  have hfA := hf.contDiffAt (hG.mem_nhds ha)
  let j₀ := hfA.toOpenPartialHomeomorph f hL (by simp)
  let R := G ∩ (fderiv ℝ f) ⁻¹' {A | ContinuousLinearMap.IsInvertible A}
  have hR : IsOpen R :=
    (hf.continuousOn_fderiv_of_isOpen hG (by simp)).isOpen_inter_preimage hG
      ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let j := j₀.restr R
  have hsrc : j.source = j₀.source ∩ R := j₀.restr_source' _ hR
  have hsa : a ∈ j.source := by
    rw [hsrc]
    refine ⟨hfA.mem_toOpenPartialHomeomorph_source hL (by simp), ha,?_⟩
    change (fderiv ℝ f a).IsInvertible
    rw [hL.fderiv]
    exact ⟨L,rfl⟩
  have hG' : j.source ⊆ G := by
    rw [hsrc]
    exact fun _ hx => hx.2.1
  have hfwd : ContDiffOn ℝ ∞ (j : E → F) j.source := hf.mono hG'
  have hinv : ContDiffOn ℝ ∞ (j.symm : F → E) j.target := by
    intro y hy
    have hx := j.map_target hy
    have hv : (fderiv ℝ f (j.symm y)).IsInvertible := (hsrc ▸ hx).2.2
    obtain ⟨L',hL'⟩ := hv
    have hs := hf.contDiffAt (hG.mem_nhds (hG' hx))
    have hd : HasFDerivAt (j : E → F) (L' : E →L[ℝ] F) (j.symm y) := by
      change HasFDerivAt f (L' : E →L[ℝ] F) (j.symm y)
      rw [hL']
      exact hs.differentiableAt (by simp) |>.hasFDerivAt
    exact (j.contDiffAt_symm hy hd hs).contDiffWithinAt
  refine ⟨⟨j.toPartialEquiv, j.open_source, j.open_target,
    hfwd.contMDiffOn, hinv.contMDiffOn⟩, hsa, hG', rfl⟩

/-- The manifold inverse theorem applied in the pinned lower model chart.
The new chart has exactly the requested forward coordinates on its source. -/
theorem exists_heightMixedLocalInverse {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
    (hspan : transportedKernelSpan B x) :
    Nonempty (HeightMixedLocalInverse B x) := by
  let e := B.lower.chart
  let a := e x
  let F := heightMixed B ∘ (e.symm : (Fin 5 → ℝ) → W U)
  let G := e.target ∩ (e.symm : (Fin 5 → ℝ) → W U) ⁻¹' B.domain
  have he : x ∈ e.source := B.lower.chart_source.symm ▸ hx.1.1
  have ea : a ∈ e.target := e.map_source he
  have hi : e.symm a = x := e.left_inv he
  have hG : IsOpen G := e.isOpen_inter_preimage_symm B.open_tube
  have ha : a ∈ G := ⟨ea, by change e.symm a ∈ B.domain; rwa [hi]⟩
  have hF : ContDiffOn ℝ ∞ F G :=
    ((heightMixed_smooth B).comp (B.lower.inverse_smooth.mono
      (show G ⊆ e.target from inter_subset_left)) (fun _ hz => hz.2)).contDiffOn
  have hI := (B.lower.inverse_smooth.contMDiffAt (e.open_target.mem_nhds ea)).mdifferentiableAt (by simp)
  have hD' : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) e (e.symm a) := by
    rw [hi]
    exact (B.lower.smooth.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have hi_inj : Injective (mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel e.symm a) := by
    have hEq : (e : W U → Fin 5 → ℝ) ∘ e.symm =ᶠ[𝓝 a] id := by
      filter_upwards [e.open_target.mem_nhds ea] with y hy
      exact e.right_inv hy
    have h := ((hD'.hasMFDerivAt.comp a hI.hasMFDerivAt)
      |>.congr_of_eventuallyEq_abuse hEq.symm).mfderiv
    rw [mfderiv_id] at h
    intro u v huv
    have e1 := DFunLike.congr_fun h u
    have e2 := DFunLike.congr_fun h v
    exact e1.trans ((congrArg _ huv).trans e2.symm)
  have hMd : MDifferentiableAt fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) (e.symm a) := by
    rw [hi]
    exact (heightMixed_deriv B hx).mdifferentiableAt
  let D₁ : TangentSpace fiveModel (e.symm a) →L[ℝ] HeightMixedSpace C :=
    mfderiv fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) (e.symm a)
  let D₂ : (Fin 5 → ℝ) →L[ℝ] TangentSpace fiveModel (e.symm a) :=
    mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel e.symm a
  have hMF : HasMFDerivAt 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,HeightMixedSpace C) F a (D₁.comp D₂) :=
    hMd.hasMFDerivAt.comp a hI.hasMFDerivAt
  have hd : HasFDerivAt F (D₁.comp D₂) a := hasMFDerivAt_iff_hasFDerivAt.mp hMF
  have hinj : Injective (fderiv ℝ F a) := by
    rw [hd.fderiv]
    exact (show Injective (mfderiv fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) (e.symm a)) by
      rw [hi]
      exact heightMixed_deriv_injective B hx hγ hspan).comp hi_inj
  have hdim : Module.finrank ℝ (Fin 5 → ℝ) = Module.finrank ℝ (HeightMixedSpace C) := by
    rw [heightMixedSpace_finrank C]
    simp
  let L := ((fderiv ℝ F a).toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : (Fin 5 → ℝ) →L[ℝ] HeightMixedSpace C) a := (hF.contDiffAt (hG.mem_nhds ha)).differentiableAt
    (by simp) |>.hasFDerivAt
  obtain ⟨j,hj,hjG,hjf⟩ := normed_smooth_inverse hG hF ha L hL
  let ep : PartialDiffeomorph fiveModel 𝓘(ℝ,Fin 5 → ℝ) (W U) (Fin 5 → ℝ) ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,B.lower.smooth,B.lower.inverse_smooth⟩
  refine ⟨⟨ep.trans j, ⟨he,hj⟩, ?_, ?_⟩⟩
  · intro y hy
    have h := (hjG hy.2).2
    change e.symm (e y) ∈ B.domain at h
    rwa [e.left_inv hy.1] at h
  · intro y hy
    change j (e y) = heightMixed B y
    rw [show j (e y) = F (e y) from congrFun hjf (e y)]
    change heightMixed B (e.symm (e y)) = heightMixed B y
    rw [e.left_inv hy.1]

end Poincare4D.B2S
