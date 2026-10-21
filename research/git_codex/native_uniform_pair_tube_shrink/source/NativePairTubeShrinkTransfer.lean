import NativeEqualIndexStage
import NativeFiniteShrinkAll
import NativePairTubeControl

/-! Native counterpart of the flow-comparison part of reference
EqualIndexPosition.lean:1285–1326. All trajectories are the actual relative
flows on the original physical-boundary W. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeShrink
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts EqualIndexStage
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- The actual right tube lies in the original normal chart and has height
g q+ε. Structural port of reference1199–1209; no boundaryless flow is used. -/
theorem rightTube_height (D : GradientLikeStrip fiveModel g a b crit)
    {q : CappedCylinder (U:Set P)} {hq : q∈crit} {ε δ : ℝ}
    (hδ : δ≤ε) (hR : 4*ε≤(D.chart q hq).R^2) {y : Fin 5→ℝ}
    (hy : y∈D.rightTube q hq ε δ) :
    morseNorm 5 y≤(D.chart q hq).R ∧ g ((D.chart q hq).χ y)=g q+ε := by
  have h1 := ModelField.nf_sub_eq (D.chart q hq).hk (g q) y
  rw [hy.1] at h1
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk y
  have hyR : morseNorm 5 y≤(D.chart q hq).R := by
    refine MorseNormalChart.morseNorm_le_of_sq_le (D.chart q hq).R_pos.le ?_
    linarith [hy.2]
  exact ⟨hyR,by rw [(D.chart q hq).hnorm y hyR]; exact hy.1⟩

/-- One actual ordered pair retains both transported whole tubes when the
field is shrunk inside the OLD closed half-balls. The left-tube compact-time
avoidance is supplied by the actual pair-tube producer; right-tube negative
avoidance is derived here from the explicit 40ε height gaps. -/
theorem pair_tube_images_eq_of_shrink
    {D₀ D E : GradientLikeStrip fiveModel g a b crit}
    {F₀ : RelativeGradientFlow D₀} (F : RelativeGradientFlow D)
    (FE : RelativeGradientFlow E)
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε : ℝ}
    (hS : NativeStageSetup D₀ crit₁ ε)
    (hD : NativeStageInv D₀ F₀ D F crit₁ crit₁ ε)
    (hE : ∀q hq,(E.chart q hq).χ=(D.chart q hq).χ ∧
      (E.chart q hq).k=(D.chart q hq).k)
    (hV : ∀x∈(PairTubeControl.halfBalls D)ᶜ,D.V x=E.V x)
    {δ : ℝ} (hδε : δ≤ε)
    {q q' : CappedCylinder (U:Set P)} (hq : q∈crit) (hq' : q'∈crit)
    (hq₁ : q∈crit₁) (hq'₁ : q'∈crit₁) (hlt : g q<g q')
    (havoid : ∀y∈D.leftTube q' hq' ε δ,
      ∀s∈Icc 0 (g q'-ε-(g q+33*ε)),
        F.flow s ((D.chart q' hq').χ y)∉PairTubeControl.halfBalls D) :
    (FE.flow (g q+ε-(g q+33*ε)) ''
      ((E.chart q hq).χ '' E.rightTube q hq ε δ) =
      F.flow (g q+ε-(g q+33*ε)) ''
        ((D.chart q hq).χ '' D.rightTube q hq ε δ)) ∧
    (FE.flow (g q'-ε-(g q+33*ε)) ''
      ((E.chart q' hq').χ '' E.leftTube q' hq' ε δ) =
      F.flow (g q'-ε-(g q+33*ε)) ''
        ((D.chart q' hq').χ '' D.leftTube q' hq' ε δ)) := by
  have hε := hS.hε
  have hKo : IsOpen (PairTubeControl.halfBalls D)ᶜ :=
    (PairTubeControl.isClosed_halfBalls D).isOpen_compl
  have hR4 : ∀m hm,m∈crit₁ → 4*ε≤(D.chart m hm).R^2 := by
    intro m hm hm₁
    have h1 := pow_le_pow_left₀ (D.rm_pos m hm).le (D.hrm m hm).2 2
    rw [hD.2.2.1 m hm hm₁] at h1
    linarith
  have hfar : ∀m∈crit,m≠q → g m+40*ε<g q ∨ g q+40*ε<g m := by
    intro m hm hmq
    rcases lt_trichotomy (g m) (g q) with h|h|h
    · exact Or.inl (hS.hgap m hm q hq h)
    · exact absurd (hS.hinj m hm q hq h) hmq
    · exact Or.inr (hS.hgap q hq m hm h)
  constructor
  · rw [(hE q hq).1,rightTube_eq (D:=D) hq (hE q hq).2]
    refine image_congr fun x hx=>?_
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨_,hfy⟩ := rightTube_height D hδε (hR4 q hq hq₁) hy
    refine relative_flow_eq_of_agree_neg F FE hKo hV (T:=32*ε) (by positivity)
      (fun s hs hmem=>?_) _ ⟨by linarith,by linarith⟩
    obtain ⟨m,hm,hmem⟩ := (PairTubeControl.mem_halfBalls_iff D).1 hmem
    have hsmall : F.flow s ((D.chart q hq).χ y)∈D.smallBall m hm :=
      image_mono (fun z (hz : morseNorm 5 z≤_)=>show morseNorm 5 z<_ by
        linarith [(D.chart m hm).hr₀]) hmem
    have hlev := hD.f_mem_of_mem_smallBall hS hsmall
    have h1 := F.le_f_flow_of_nonpos hS.hf ((D.chart q hq).χ y) hs.2.le
    have h2 := F.f_flow_le_sub_of_nonpos hS.hf ((D.chart q hq).χ y) hs.2.le
    rw [hfy] at h1 h2
    by_cases hmq : m=q
    · subst hmq; linarith [hlev.2]
    · rcases hfar m hm hmq with h|h <;> linarith [hlev.1,hlev.2,hs.1]
  · rw [(hE q' hq').1,leftTube_eq (D:=D) hq' (hE q' hq').2]
    refine image_congr fun x hx=>?_
    obtain ⟨y,hy,rfl⟩ := hx
    exact relative_flow_eq_of_agree F FE hKo hV
      (fun s hs=>havoid y hy s (Ico_subset_Icc_self hs)) _
      (right_mem_Icc.2 (by linarith [hS.hgap q hq q' hq' hlt]))

end Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeShrink

