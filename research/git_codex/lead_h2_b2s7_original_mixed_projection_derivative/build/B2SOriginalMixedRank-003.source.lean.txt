import B2SOriginalMixedChain

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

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
private theorem tangent_of_chart_vector
    (e : OpenPartialHomeomorph (W U) (Fin 5 → ℝ))
    (he : ContMDiffOn fiveModel 𝓘(ℝ,Fin 5 → ℝ) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) fiveModel ∞ e.symm e.target)
    {x : W U} (hx : x ∈ e.source) {k : ℕ} (hk : k ≤ 5) (c : ℝ)
    (hh : (morseNormalForm hk c ∘ e) =ᶠ[𝓝 x] S.f) (w : Fin 5 → ℝ)
    (hw : fderiv ℝ (morseNormalForm hk c) (e x) w = 0) :
    ∃ v ∈ oldHeightKernel S x, mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x v = w := by
  have hxe := e.map_source hx
  have hD := (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hI := (hi.contMDiffAt (e.open_target.mem_nhds hxe)).mdifferentiableAt (by simp)
  let v : TangentSpace fiveModel x := mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel e.symm (e x) w
  have hinv : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds hxe] with y hy
    exact e.right_inv hy
  have hv : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x v = w := by
    have hD' : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) e (e.symm (e x)) := by
      rwa [e.left_inv hx]
    have hc := hD'.hasMFDerivAt.comp (e x) hI.hasMFDerivAt
    have hd := DFunLike.congr_fun (hc.congr_of_eventuallyEq_abuse hinv.symm).mfderiv w
    have hd' : (mfderiv 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,Fin 5 → ℝ) id (e x)) w =
        (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e (e.symm (e x))) v := hd
    rw [e.left_inv hx, mfderiv_id] at hd'
    exact hd'.symm
  have hN := (ModelField.hasFDerivAt_nf hk c (e x)).hasMFDerivAt
  have hc := hN.comp x hD.hasMFDerivAt
  have hd := DFunLike.congr_fun (hc.congr_of_eventuallyEq_abuse hh.symm).mfderiv v
  have hd' : mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v =
      ModelField.nfDeriv hk (e x) (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x v) := hd
  rw [hv, ← (ModelField.hasFDerivAt_nf hk c (e x)).fderiv] at hd'
  exact ⟨v, hd'.trans hw, hv⟩

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
private theorem projected_derivative_of_chart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : W U} {e : W U → Fin 5 → ℝ} {g : W U → E}
    (M : (Fin 5 → ℝ) →L[ℝ] E) (he : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x)
    (heq : g =ᶠ[𝓝 x] M ∘ e) (v : TangentSpace fiveModel x) :
    mfderiv fiveModel 𝓘(ℝ,E) g x v = M (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x v) := by
  have h := M.hasFDerivAt.hasMFDerivAt.comp x he.hasMFDerivAt
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq_abuse heq).mfderiv v

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- Each block separately has a right inverse on the old-height kernel
at the orbit. The witnesses are differentiated through the actual smooth
inverses of the two extended model charts. -/
theorem mixed_blocks_surj_on_oldHeightKernel {x : W U} (hx : x ∈ B.domain)
    (hγ : x ∈ range X.gamma) :
    (∀ a : LowerMixed C, ∃ v ∈ oldHeightKernel S x, (mixedDifferential B x v).1 = a) ∧
    (∀ b : UpperMixed C, ∃ v ∈ oldHeightKernel S x, (mixedDifferential B x v).2 = b) := by
  let d := lowerChart C
  let d' := upperNativeChart C
  let ep := B.lower.chart
  let eq := B.upper.chart
  have hp : x ∈ ep.source := B.lower.chart_source.symm ▸ hx.1.1
  have hq : x ∈ eq.source := B.upper.chart_source.symm ▸ hx.1.2
  have hP : lowerExtendedModelChart C B.cp =ᶠ[𝓝 x] (ep : W U → Fin 5 → ℝ) := by
    filter_upwards [B.open_tube.mem_nhds hx] with y hy
    rw [show (ep : W U → Fin 5 → ℝ) = lowerModelLift C B.cp from B.lower.chart_forward]
    exact lowerExtendedModelChart_on_tube C B.lower.sectionData.radius_le
      (Ioo_subset_Icc_self B.lower.sectionData.cut_mem) B.lower.sectionData.cut_lower hy.1.1
  have hQ : upperExtendedModelChart C B.cq =ᶠ[𝓝 x] (eq : W U → Fin 5 → ℝ) := by
    filter_upwards [B.open_tube.mem_nhds hx] with y hy
    rw [show (eq : W U → Fin 5 → ℝ) = upperModelLift C B.cq from B.upper.chart_forward]
    exact upperExtendedModelChart_on_tube C B.upper.radius_le
      (Ioo_subset_Icc_self B.upper.cut_mem) B.upper.cut_lt hy.1.2
  have hp0 : negPart d.hk (ep x) = 0 := by
    rw [← hP.eq_of_nhds, lowerTube_coord_on_crossing B.lower hx.1.1 hγ, ModelField.negPart_recombine]
  have hq0 : posPart d'.hk (eq x) = 0 := by
    rw [← hQ.eq_of_nhds, upperTube_coord_on_crossing B.upper hx.1.2 hγ, ModelField.posPart_recombine]
  have hnp : morseNormalForm d.hk (S.f C.p) ∘ ep =ᶠ[𝓝 x] S.f := by
    filter_upwards [B.open_tube.mem_nhds hx, hP] with y hy he
    exact (congrArg (morseNormalForm d.hk (S.f C.p)) he).symm.trans (B.both_reads_height hy).1
  have hnq : morseNormalForm d'.hk (S.f C.q) ∘ eq =ᶠ[𝓝 x] S.f := by
    filter_upwards [B.open_tube.mem_nhds hx, hQ] with y hy he
    exact (congrArg (morseNormalForm d'.hk (S.f C.q)) he).symm.trans (B.both_reads_height hy).2
  constructor
  · intro a
    let w := recombine d.hk a 0
    have hw : fderiv ℝ (morseNormalForm d.hk (S.f C.p)) (ep x) w = 0 := by
      rw [ModelField.fderiv_nf_apply, ModelField.posPart_recombine, hp0]
      simp
    obtain ⟨v,hv,hd⟩ := tangent_of_chart_vector ep B.lower.smooth B.lower.inverse_smooth hp d.hk
      (S.f C.p) hnp w hw
    have he : lowerMixedRead B =ᶠ[𝓝 x] ((ModelField.negPartL d.hk) ∘ ep) :=
      hP.mono (fun _ hh => congrArg (negPart d.hk) hh)
    refine ⟨v,hv,?_⟩
    change mfderiv fiveModel 𝓘(ℝ,LowerMixed C) (lowerMixedRead B) x v = a
    rw [projected_derivative_of_chart _ ((B.lower.smooth.contMDiffAt
      (ep.open_source.mem_nhds hp)).mdifferentiableAt (by simp)) he v, hd]
    exact ModelField.negPart_recombine d.hk _ _
  · intro b
    let w := recombine d'.hk 0 b
    have hw : fderiv ℝ (morseNormalForm d'.hk (S.f C.q)) (eq x) w = 0 := by
      rw [ModelField.fderiv_nf_apply, ModelField.negPart_recombine, hq0]
      simp
    obtain ⟨v,hv,hd⟩ := tangent_of_chart_vector eq B.upper.smooth B.upper.inverse_smooth hq d'.hk
      (S.f C.q) hnq w hw
    have he : upperMixedRead B =ᶠ[𝓝 x] ((ModelField.posPartL d'.hk) ∘ eq) :=
      hQ.mono (fun _ hh => congrArg (posPart d'.hk) hh)
    refine ⟨v,hv,?_⟩
    change mfderiv fiveModel 𝓘(ℝ,UpperMixed C) (upperMixedRead B) x v = b
    rw [projected_derivative_of_chart _ ((B.upper.smooth.contMDiffAt
      (eq.open_source.mem_nhds hq)).mdifferentiableAt (by simp)) he v, hd]
    exact ModelField.posPart_recombine d'.hk _ _

end OriginalCommonRegularTube

end Poincare4D.B2S
