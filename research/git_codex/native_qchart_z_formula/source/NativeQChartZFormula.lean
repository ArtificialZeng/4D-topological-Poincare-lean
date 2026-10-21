import NativeQChartTransport
import NativeQDeformationSegment

/-! The actual q-chart pullback of the existing transverse field. The proof
differentiates the actual level deformation and its coordinate products.
The terminal theorem assembles all three original DS187 clauses. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.QChartZFormula
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQChartZTargets QChartTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} (F : RelativeGradientFlow D)
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))

/-- Native port of CancelTransverse.transverseField_chart_q. The internal
segment hypothesis is actually supplied by CP1 in the terminal raw theorem. -/
theorem qChartZ_eq
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0<ν)
    (hc₂ : c₂=g q-ν) (hreg : g ⁻¹' Ioo lo hi⊆F.regularFlowDomain c₂)
    (hc₂ab : c₂∈Ioo a b) (hc₂lh : c₂∈Ioo lo hi) (hhi : hi≤g q)
    {y : Fin 5→ℝ} (hy : morseNorm 5 y<D.rm q hq)
    (hx : (D.chart q hq).χ y∈nativeTransverseTube F hq lo hi c₂)
    (hstay : ∀ s∈uIcc 0 (g ((D.chart q hq).χ y)-c₂),
      F.flow s ((D.chart q hq).χ y)∈
        (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq}) :
    qChartZ F hq c₂ ν y =
      recombine (D.chart q hq).hk
        ((-qTransportKappa F hq c₂ ν ((D.chart q hq).χ y)*
          (‖posPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
              negPart (D.chart q hq).hk y)
        ((-qTransportKappa F hq c₂ ν ((D.chart q hq).χ y)*
          (‖negPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
              posPart (D.chart q hq).hk y) := by
  set x := (D.chart q hq).χ y with hxdef
  have hyR : morseNorm 5 y≤(D.chart q hq).R := hy.le.trans (D.hrm q hq).2
  have hysrc := (D.chart q hq).hsrc y hyR
  have hyball : y∈Metric.ball (0:Fin 5→ℝ) (D.chart q hq).R' :=
    mem_ball_of_morseNorm_lt (hy.trans (D.rm_lt_R' q hq))
  have hsymm : (D.chart q hq).χ.symm x=y := (D.chart q hq).χ.left_inv hysrc
  have hstayπ := NativeQScaleTargets.flow_segment_pi_mem_qChartBall F (hq:=hq) hstay
  set Zr := (NormedSpace.fromTangentSpace ((D.chart q hq).χ.symm x))
    (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm x
      (nativeTransverseField F hq c₂ ν x)) with hZr
  have hρ : HasDerivAt (fun r => (D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x)) Zr 0 :=
    TransverseField.hasDerivAt_G F hq hg hν hx
      ((D.chart q hq).mdifferentiableAt_symm ⟨y,hyball,rfl⟩)
  have hev := NativeQDeformationSegment.eventually_segment_mem F hq hν hx hstayπ
  have hneg : HasDerivAt (fun r => negPart (D.chart q hq).hk ((D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x))) (negPart (D.chart q hq).hk Zr) 0 :=
    (ModelField.negPartL (D.chart q hq).hk).hasFDerivAt.comp_hasDerivAt 0 hρ
  have hpos : HasDerivAt (fun r => posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x))) (posPart (D.chart q hq).hk Zr) 0 :=
    (ModelField.posPartL (D.chart q hq).hk).hasFDerivAt.comp_hasDerivAt 0 hρ
  have hprod : ∀ i j,
      negPart (D.chart q hq).hk Zr i*posPart (D.chart q hq).hk y j+
        negPart (D.chart q hq).hk y i*posPart (D.chart q hq).hk Zr j =
          -qTransportKappa F hq c₂ ν x*
            (negPart (D.chart q hq).hk y i*posPart (D.chart q hq).hk y j) := by
    intro i j
    have h1 : HasDerivAt (fun r => negPart (D.chart q hq).hk ((D.chart q hq).χ.symm
        (nativeLevelDeformation F hq c₂ ν r x)) i) (negPart (D.chart q hq).hk Zr i) 0 := by
      have H := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 hneg
      exact H
    have h2 : HasDerivAt (fun r => posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
        (nativeLevelDeformation F hq c₂ ν r x)) j) (posPart (D.chart q hq).hk Zr j) 0 := by
      have H := (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt 0 hpos
      exact H
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun r => transverseScale F hq c₂ ν x r*
        (negPart (D.chart q hq).hk y i*posPart (D.chart q hq).hk y j))
        (-qTransportKappa F hq c₂ ν x*
          (negPart (D.chart q hq).hk y i*posPart (D.chart q hq).hk y j)) 0 :=
      (hasDerivAt_transverseScale F hq hν x).mul_const _
    have h5 : HasDerivAt (fun r =>
        negPart (D.chart q hq).hk ((D.chart q hq).χ.symm
          (nativeLevelDeformation F hq c₂ ν r x)) i *
        posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
          (nativeLevelDeformation F hq c₂ ν r x)) j)
        (-qTransportKappa F hq c₂ ν x*
          (negPart (D.chart q hq).hk y i*posPart (D.chart q hq).hk y j)) 0 := by
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [hev] with r hr
      rw [product_deformation_eq F hq hν hx hr.1 hr.2 hstayπ i j,hsymm]
    have H := h3.unique h5
    rw [TransverseField.G_zero F hq hν hx,hsymm] at H
    exact H
  have hlev : inner ℝ (posPart (D.chart q hq).hk y) (posPart (D.chart q hq).hk Zr) =
      inner ℝ (negPart (D.chart q hq).hk y) (negPart (D.chart q hq).hk Zr) := by
    have h3 := hpos.norm_sq.sub hneg.norm_sq
    have h4 : HasDerivAt (fun r =>
        ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
          (nativeLevelDeformation F hq c₂ ν r x))‖^2-
        ‖negPart (D.chart q hq).hk ((D.chart q hq).χ.symm
          (nativeLevelDeformation F hq c₂ ν r x))‖^2) 0 0 := by
      refine (hasDerivAt_const (0:ℝ) (2*(g x-g q))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with r hr
      obtain ⟨z,hz,hzG⟩ := hr.2 _ right_mem_uIcc
      change (D.chart q hq).χ z=nativeLevelDeformation F hq c₂ ν r x at hzG
      have hz' : (D.chart q hq).χ.symm (nativeLevelDeformation F hq c₂ ν r x)=z := by
        rw [← hzG,(D.chart q hq).χ.left_inv
          ((D.chart q hq).hsrc z (hz.le.trans (D.hrm q hq).2))]
      have hnf := (D.chart q hq).hnorm z (hz.le.trans (D.hrm q hq).2)
      rw [morseNormalForm_split,hzG,
        TransverseField.g_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr.1] at hnf
      rw [hz']
      linarith
    have H := h3.unique h4
    rw [TransverseField.G_zero F hq hν hx,hsymm] at H
    linarith
  have hv0 : posPart (D.chart q hq).hk y=0 →
      negPart (D.chart q hq).hk Zr=0 ∧ posPart (D.chart q hq).hk Zr=0 := by
    intro hv
    obtain ⟨μ,_,hζ⟩ := NativeQScaleTargets.exists_smul_posPart_of_stay F hg
      hc₂ hν hc₂ab hreg hy hx hstay
    have hζ0 : nativeTransverseZeta F hq c₂ x=0 := by rw [hζ,hv,smul_zero]
    have hZ : nativeTransverseField F hq c₂ ν x=0 :=
      (TransverseField.Z_eq_zero_iff F hq hg hν hc₂ hreg hc₂ab hc₂lh hx).2 hζ0
    have hZr0 : Zr=0 := by rw [hZr,hZ,map_zero,map_zero]
    rw [hZr0]
    exact ⟨(ModelField.negPartL (D.chart q hq).hk).map_zero,
      (ModelField.posPartL (D.chart q hq).hk).map_zero⟩
  have hu : negPart (D.chart q hq).hk y≠0 := by
    intro hu0
    have hnf := (D.chart q hq).hnorm y hyR
    rw [morseNormalForm_split,hu0,norm_zero] at hnf
    have hlevlt : g x<g q := hx.1.2.trans_le hhi
    nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
  obtain ⟨hu',hv'⟩ := solve_transport hu hprod hlev hv0
  have hfinal : Zr = recombine (D.chart q hq).hk
      ((-qTransportKappa F hq c₂ ν x*
        (‖posPart (D.chart q hq).hk y‖^2/
          (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
            negPart (D.chart q hq).hk y)
      ((-qTransportKappa F hq c₂ ν x*
        (‖negPart (D.chart q hq).hk y‖^2/
          (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
            posPart (D.chart q hq).hk y) := by
    rw [← recombine_decompose (D.chart q hq).hk Zr,hu',hv']
  exact hfinal

/-- All three original DS187 clauses, with the original hypotheses and
internally produced chart-stay and positive scaling; no new certificate. -/
theorem nativeQChartZTarget_proof [_instT2 : T2Space P] :
    nativeQChartZTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq hk ε hε hchart hlt
  dsimp only
  intro hc₂ab hreg y hy hx
  have hstay := NativeQStayCheckpoint.native_qstay_from_original D F hg hp hq hε hchart hlt hy hx
  have hyrm : morseNorm 5 y<D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    nlinarith [(hchart q hq).2,hε]
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hν : 0<((D.chart q hq).r₀^2/2+ε)/2 := buf.eps_right.2.2
  have hη := buf.eta_pos
  have hc := buf.c_lt
  have hc₂lh : g q-((D.chart q hq).r₀^2/2+ε)/2 ∈
      Ioo (g p+((D.chart p hp).r₀^2/2+ε)/2-
        min (((D.chart p hp).r₀^2/2+ε)/2-(D.chart p hp).r₀^2/2)
          (((D.chart q hq).r₀^2/2+ε)/2-(D.chart q hq).r₀^2/2)/2)
        (g q-((D.chart q hq).r₀^2/2+ε)/2+
        min (((D.chart p hp).r₀^2/2+ε)/2-(D.chart p hp).r₀^2/2)
          (((D.chart q hq).r₀^2/2+ε)/2-(D.chart q hq).r₀^2/2)/2) :=
    ⟨by linarith,by linarith⟩
  have hhi : g q-((D.chart q hq).r₀^2/2+ε)/2+
      min (((D.chart p hp).r₀^2/2+ε)/2-(D.chart p hp).r₀^2/2)
        (((D.chart q hq).r₀^2/2+ε)/2-(D.chart q hq).r₀^2/2)/2≤g q := by
    have H := buf.level_right
    nlinarith [sq_nonneg (D.chart q hq).r₀]
  refine ⟨hstay,?_,?_⟩
  · exact NativeQScaleTargets.exists_smul_posPart_of_stay F hg
      rfl hν hc₂ab hreg hyrm hx hstay
  · exact qChartZ_eq F hq hg hν rfl hreg hc₂ab hc₂lh hhi hyrm hx hstay

end Poincare4D.NativeRelativeCriticalSwap.QChartZFormula
