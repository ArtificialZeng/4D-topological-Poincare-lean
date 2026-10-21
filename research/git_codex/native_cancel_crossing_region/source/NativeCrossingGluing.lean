import NativeCrossingMiddleGeometry
import NativeCrossingQComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K

include G

theorem qBall_inverse {x : CappedCylinder (U:Set P)} (hx : x∈qBall C) :
    morseNorm 5 ((D.chart q hq).χ.symm x)^2<3*ε ∧
      (D.chart q hq).χ ((D.chart q hq).χ.symm x)=x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y
    (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2))]
  exact ⟨hy,rfl⟩

theorem isOpen_pBall : IsOpen (pBall C) := by
  refine (OpenPartialHomeomorph.isOpen_image_iff_of_subset_source (D.chart p hp).χ (fun y hy=>?_)).mpr ?_
  · exact (D.chart p hp).hsrc y (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).le.trans (D.hrm p hp).2)
  · exact isOpen_lt (continuous_morseNorm.pow 2) continuous_const

theorem isOpen_qBall : IsOpen (qBall C) := by
  refine (OpenPartialHomeomorph.isOpen_image_iff_of_subset_source (D.chart q hq).χ (fun y hy=>?_)).mpr ?_
  · exact (D.chart q hq).hsrc y (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2)
  · exact isOpen_lt (continuous_morseNorm.pow 2) continuous_const

theorem middle_norm {x : CappedCylinder (U:Set P)} (hx : x∈middle C K hg hε hchart hlt) :
    ‖(k).middle.ζ x‖≤ K.δ' :=
  ((NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
    D F hq (k).middle hg x ((k).middle.carrier_subset_orientedTube hg hx.1)).mp hx.1).2

theorem lyapunov_of_middle {x : CappedCylinder (U:Set P)} (hx : x∈middle C K hg hε hchart hlt) :
    lyapunovFunction C K hg hε hchart hlt x=sheetAxialDefect C ((k).middle.ζ x) := by
  have hT := (k).middle.carrier_subset_orientedTube hg hx.1
  by_cases hpB : x∈pBall C
  · rw [lyapunov_of_pBall D F hg hp hq hε hchart hlt C K hpB]
    exact (sheet_eq_pDefect D F hg hp hq hε hchart hlt C K G hpB hT
      ((middle_norm D F hg hp hq hε hchart hlt C K G hx).trans_lt G.hδ'δ'')).symm
  by_cases hqB : x∈qBall C
  · rw [lyapunov_of_qBall D F hg hp hq hε hchart hlt C K hqB]
    obtain ⟨hs,hχ⟩ := qBall_inverse D F hg hp hq hε hchart hlt C K G hqB
    have h := ζ_eq_ζhat D F hg hp hq hε hchart hlt C K G hs (by rw [hχ];exact hT)
    rw [hχ] at h
    exact congrArg (sheetAxialDefect C) h.symm
  · simp only [lyapunovFunction,ite_eq_right hpB,ite_eq_right hqB,ite_eq_left hT]

theorem height_le_lo₂_of_pClosedAnnulus {ρs : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x∈pClosedAnnulus C ρs) : g x≤(k).middle.lo₂ := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hf := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
    (hy.2.trans (C.data.right.le.trans (D.hrm p hp).2))
  have hs := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy.2 2
  have hB := rhoB_sq D F hg hp hq hε hchart hlt C K
  change g ((D.chart p hp).χ y)≤g p+C.data.γ+bufferEta D hp hq ε/4
  linarith

theorem middle_of_crossing_between {ρs : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x∈crossingRegion C K hg hε hchart hlt ρs)
    (hl : (k).middle.lo₂<g x) (hh : g x<(k).middle.hi₁) : x∈middle C K hg hε hchart hlt := by
  rcases hx with (hpB|hm)|hqB
  · exact False.elim (not_le.mpr hl (height_le_lo₂_of_pClosedAnnulus D F hg hp hq hε hchart hlt C K G hpB))
  · exact hm
  · exact False.elim (not_le.mpr hh (hi₁_le_of_qPositive D F hg hp hq hε hchart hlt C K G hqB))

theorem p_inverse_nonzero_of_crossing {ρs : ℝ} (hAs : C.data.ρA≤ρs)
    {x : CappedCylinder (U:Set P)} (hx : x∈crossingRegion C K hg hε hchart hlt ρs)
    (hpB : x∈pBall C) : (D.chart p hp).χ.symm x≠0 := by
  intro hz
  rcases hx with (hA|hM)|hQ
  · have hn := (pClosedAnnulus_inverse D F hp hq C hA).1
    rw [hz,morseNorm_zero] at hn
    linarith [C.data.rhoA_pos]
  · have hs := pBall_inverse_sq D F hg hp hq hε hchart hlt C K hpB
    have hf := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
      (((k).norm_lt_rm_of_sq_lt_three_ε hp hs).le.trans (D.hrm p hp).2)
    rw [(D.chart p hp).χ.right_inv (pBall_target D F hg hp hq hε hchart hlt C K hpB),hz,morseNorm_zero] at hf
    have hl := hM.2.1
    change g p+C.data.γ+bufferEta D hp hq ε/4≤g x at hl
    have hη : 0<bufferEta D hp hq ε := (k).middle.hη
    linarith [C.data.hγ]
  · exact (disjoint_pBall_qBall D F hg hp hq hε hchart hlt C K).notMem_of_mem_left hpB
      (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ)

theorem signed_q_pos_of_oriented_nonaxis {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε)
    (hT : (D.chart q hq).χ y∈(k).middle.orientedTube) (hv : posPart (D.chart q hq).hk y≠0) :
    0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y := by
  have hstay := NativeQPositiveFaceCore.chart_segment_stay D F hp hq hg hε hchart hlt C K G hy hT.1.1
  have hstayπ := NativeQScaleTargets.flow_segment_pi_mem_qChartBall F (hq:=hq) hstay
  obtain ⟨μ,hμ,hζ⟩ := NativeQScaleTargets.exists_smul_posPart_of_stay F hg rfl C.data.hν
    (k).middle.hc₂ab (k).middle.hreg ((k).norm_lt_rm_of_sq_lt_three_ε hq hy) hT.1 hstay
  let w := NativeTransverseFieldTargets.nativeTransverseCoordinates F hq (k).middle.c₂ ((D.chart q hq).χ y)
  have hζw : posPart (D.chart q hq).hk w=μ • posPart (D.chart q hq).hk y := hζ
  obtain ⟨j,hj⟩ : ∃ j,posPart (D.chart q hq).hk y j≠0 := by
    by_contra h
    push Not at h
    exact hv (by ext j;exact h j)
  let i : Fin (D.chart q hq).k := ⟨0,by have := C.data.hkq;omega⟩
  have hp := QChartTransport.product_w_eq F hq (k).middle.hν hT.1 hstayπ i j
  rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y
    (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2))] at hp
  change CancelModel.uq (D.chart q hq).hk C.data.hkq y*posPart (D.chart q hq).hk y j=
    CancelModel.uq (D.chart q hq).hk C.data.hkq w*posPart (D.chart q hq).hk w j at hp
  rw [hζw,PiLp.smul_apply,smul_eq_mul] at hp
  have he : CancelModel.uq (D.chart q hq).hk C.data.hkq y=
      μ*CancelModel.uq (D.chart q hq).hk C.data.hkq w := by
    apply (mul_eq_zero.mp (show (CancelModel.uq (D.chart q hq).hk C.data.hkq y-
      μ*CancelModel.uq (D.chart q hq).hk C.data.hkq w)*posPart (D.chart q hq).hk y j=0 by nlinarith)).resolve_right hj |> sub_eq_zero.mp
  rw [he]
  have hpos : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq w := hT.2
  nlinarith [mul_pos hμ hpos]

theorem q_data_of_crossing {ρs : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x∈crossingRegion C K hg hε hchart hlt ρs) (hqB : x∈qBall C) :
    NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm x)≤
      NativeQPositiveFaceTargets.qNormProductBound C K ∧
      (posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0 ∨
        0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)) := by
  rcases hx with (hpA|hm)|hqP
  · have hpB := pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hpA
    exact False.elim ((disjoint_pBall_qBall D F hg hp hq hε hchart hlt C K).notMem_of_mem_left hpB hqB)
  · obtain ⟨hs,hχ⟩ := qBall_inverse D F hg hp hq hε hchart hlt C K G hqB
    have hT := (k).middle.carrier_subset_orientedTube hg hm.1
    have hprod := NativeQPositiveFaceCore.qNormProductSq_eq_ζ D F hp hq hg hε hchart hlt C K G hs (by rw [hχ];exact hT)
    rw [hχ] at hprod
    have hn := middle_norm D F hg hp hq hε hchart hlt C K G hm
    have hns := pow_le_pow_left₀ (norm_nonneg _) hn 2
    refine ⟨?_,?_⟩
    · rw [←hprod]
      exact mul_le_mul hns (by linarith)
        (add_nonneg (mul_nonneg (by norm_num) C.data.hν.le) (sq_nonneg _)) (sq_nonneg _)
    · by_cases hv : posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0
      · exact Or.inl hv
      · exact Or.inr (signed_q_pos_of_oriented_nonaxis D F hg hp hq hε hchart hlt C K G hs
          (by rw [hχ];exact hT) hv).le
  · have hcoord := qPositive_inverse D F hg hp hq hε hchart hlt C K G hqP
    exact ⟨hcoord.2.2.2,Or.inr hcoord.1⟩

theorem continuousAt_pDefect {x : CappedCylinder (U:Set P)} (hx : x∈pBall C)
    (h0 : (D.chart p hp).χ.symm x≠0) :
    ContinuousAt (fun z=>CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm z)) x := by
  have hmem : x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,mem_ball_of_morseNorm_lt (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).trans (D.rm_lt_R' p hp)),rfl⟩
  exact (CancelModel.contDiffAt_axialDefect C.e₁ h0).continuousAt.comp
    ((D.chart p hp).contMDiffAt_symm hmem).continuousAt

theorem continuousAt_qDefect {x : CappedCylinder (U:Set P)} (hx : x∈qBall C)
    (hQ : NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm x)≤
      NativeQPositiveFaceTargets.qNormProductBound C K) :
    ContinuousAt (fun z=>qAxialDefect C ((D.chart q hq).χ.symm z)) x := by
  have hnorm := (norm_ζhat_le_δ' D F hg hp hq hε hchart hlt C K hQ).trans_lt G.hδ'δ''
  have hqcont : ContinuousAt (qAxialDefect C) ((D.chart q hq).χ.symm x) :=
    (hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hnorm).continuousAt.comp
      (continuous_ζhat D F hg hp hq hε hchart hlt C K).continuousAt
  have hmem : x∈(D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,mem_ball_of_morseNorm_lt (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).trans (D.rm_lt_R' q hq)),rfl⟩
  exact hqcont.comp ((D.chart q hq).contMDiffAt_symm hmem).continuousAt

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
