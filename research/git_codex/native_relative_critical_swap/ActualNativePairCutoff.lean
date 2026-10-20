import NativeTwoPointRearrangement

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
  {f₀:P→ℝ} {f₁:U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
open CountableMorseSupplier

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual proper real-valued original data gives sigma compactness of the
literal W. No exhaustion/compactness certificate is an external input. -/
theorem original_native_sigmaCompact (D₀:OriginalMorseData U g f₀ f₁) :
    SigmaCompactSpace (CappedCylinder (U:Set P)) := by
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  refine ⟨fun n:ℕ=>g ⁻¹' Icc (-(n:ℝ)) n,fun n=>D₀.proper.isCompact_preimage isCompact_Icc,?_⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt |g x|
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  change -(n:ℝ)≤g x∧g x≤n
  constructor
  · have := neg_abs_le (g x);linarith
  · exact (le_abs_self (g x)).trans hn.le

/-- Actual two-point original-window gradient data internally generates
the full relative GP and the required trajectory cutoff. All GP/flow/
cutoff certificates are outputs, not desired input assumptions. -/
theorem exists_native_pair_trajectory_cutoff
    (D₀:OriginalMorseData U g f₀ f₁)
    {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (hcrit:∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x)
    (htan:NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {p q:CappedCylinder (U:Set P)} (hp:p∈crit) (hq:q∈crit) (hpq:p≠q)
    (hpair:∀x∈crit,x=p∨x=q)
    (hidx:morseIndex nativeModel g q<morseIndex nativeModel g p)
    {ε c:ℝ} (hε:0<ε)
    (hr₀p:(D.chart p hp).r₀^2<2*ε) (hr₀q:(D.chart q hq).r₀^2<2*ε)
    (hrmp:24*ε<D.rm p hp^2) (hrmq:4*ε<D.rm q hq^2)
    (hc:g p+8*ε<c) (hcq:c<g q-ε) :
    ∃ (D':GradientLikeStrip fiveModel g a b crit) (μ:CappedCylinder (U:Set P)→ℝ),
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a b) ∧
      (∀x,μ x∈Icc 0 1) ∧
      (∀x∈g ⁻¹' Ioo a b,(mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D'.V x)=0) ∧
      (∀x∈D'.smallBall p hp,μ x=0) ∧ (∀x∈D'.smallBall q hq,μ x=1) ∧
      (∀x∈nativeModel.boundary (CappedCylinder (U:Set P)),g x∈Ioo a b→
        ∀ᶠ y in 𝓝 x,μ y=0) := by
  let := original_native_sigmaCompact D₀
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq:g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hidx5:morseIndex fiveModel g q<morseIndex fiveModel g p := by
    rw [original_native_five_index_eq D₀ q ((hcrit q).mp hq).2,
      original_native_five_index_eq D₀ p ((hcrit p).mp hp).2]
    exact hidx
  have hlev := D.levels_avoid_pair hp hq hpair hr₀p.le hr₀q.le
  obtain ⟨D',F',_,hchart,_,hD'rmp,hD'rmne,_,_,_,_,r',hr'0,hr'p,hr'q,hr'ε,hnocommon,_⟩ :=
    exists_native_gradient_generalPosition hg5 F htan hint hp hq hpq hidx5 hε
      hr₀p hr₀q hrmp hrmq hc hcq hlev
  have hpa := (D.f_mem_Ioo p hp).1
  have hqb := (D.f_mem_Ioo q hq).2
  have hD'r₀p:(D'.chart p hp).r₀^2<ε :=
    (pow_lt_pow_left₀ hr'p (D'.chart p hp).hr₀.le two_ne_zero).trans hr'ε
  have hD'r₀q:(D'.chart q hq).r₀^2<ε :=
    (pow_lt_pow_left₀ hr'q (D'.chart q hq).hr₀.le two_ne_zero).trans hr'ε
  have hD'rmq:D'.rm q hq=D.rm q hq := hD'rmne q hq hpq.symm
  have hε2:0<ε/2 := by positivity
  have hcab:c∈Ioo a b := ⟨by linarith,by linarith⟩
  have hlev' := D'.levels_avoid_pair hp hq hpair (ε:=ε/2) (by linarith) (by linarith)
  have hcU:∀p' hp',∀y∈D'.smallBall p' hp',g y≠c := by
    intro p' hp' y hy hyc
    exact hlev' y (by rw [hyc];constructor <;> linarith) p' hp' hy
  have hεr:∀p' hp',(D'.chart p' hp').r₀^2<2*(ε/2)∧8*(ε/2)<D'.rm p' hp'^2 := by
    intro p' hp'
    rcases hpair p' hp' with rfl|rfl
    · constructor
      · linarith
      · rw [hD'rmp];linarith
    · constructor
      · linarith
      · rw [hD'rmq];linarith
  have hcε:∀p'∈crit,(g p'<c→g p'+ε/2<c)∧(c<g p'→c<g p'-ε/2) := by
    intro p' hp';rcases hpair p' hp' with rfl|rfl
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  have hr':∀p' hp',(D'.chart p' hp').r₀<(fun _ _=>r':∀p∈crit,ℝ) p' hp' := by
    intro p' hp';rcases hpair p' hp' with rfl|rfl
    · exact hr'p
    · exact hr'q
  have hnocommon':∀p' hp' q' hq',p'∈({p}:Set (CappedCylinder (U:Set P)))→
      q'∈({q}:Set (CappedCylinder (U:Set P)))→
      ∀x∈(D'.chart p' hp').χ '' {y|morseNorm 5 y<r'},∀t,
        F'.flow t x∉(D'.chart q' hq').χ '' {y|morseNorm 5 y<r'} := by
    intro p' hp' q' hq' hpp hqq
    simp only [mem_singleton_iff] at hpp hqq
    subst p' q';exact hnocommon
  have hint':∀p' hp' x,x∈(D'.chart p' hp').χ '' Metric.ball 0 (D'.chart p' hp').R'→
      nativeModel.IsInteriorPoint x := by
    intro p' hp' x hx
    rw [(hchart p' hp').1,(hchart p' hp').2.2.2] at hx
    exact hint p' hp' x hx
  obtain ⟨μ,hμ,hμ01,hμV,hμ0,hμ1,hμB⟩ :=
    exists_native_trajectoryCutoff hg5 F' hint' {p} {q}
      (fun p' hp'=>by rcases hpair p' hp' with rfl|rfl <;> simp)
      (fun p' hpp hqq=>by simp only [mem_singleton_iff] at hpp hqq;exact hpq (hpp.symm.trans hqq))
      hcab hcU hε2 hεr hcε (fun _ _=>r') hr' hnocommon'
  exact ⟨D',μ,hμ,hμ01,hμV,hμ0 p hp rfl,hμ1 q hq rfl,hμB⟩

end Poincare4D.NativeRelativeCriticalSwap
