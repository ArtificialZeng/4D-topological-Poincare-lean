import NativePairTubeShrinkTransfer
import NativeUniformPairTubeWidth

/-! Actual counterpart of reference EqualIndexPosition.lean:1224–1326.
The already constructed finite stage supplies sphere/arm data; root pair-tube
control and DS176 supply one positive width. DS172 produces the actual shrunk
field and complete relative flow. All transported tubes are compared by native
ODE uniqueness outside the OLD closed half-balls, never by Boundaryless D.flow. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeShrink
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts EqualIndexStage

private theorem shrink_radius_bounds {ε δ ρ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hρ : 0<ρ) (hRhoBound : ρ^2<min (ε/4) (Real.sqrt (2*ε*δ/16))) :
    4*ρ^2<ε ∧ (2*ρ)^4≤2*ε*δ := by
  have h1 := hRhoBound.trans_le (min_le_left _ _)
  have h2 := hRhoBound.trans_le (min_le_right _ _)
  have hA : 0≤2*ε*δ/16 := by positivity
  have hsq := pow_le_pow_left₀ (sq_nonneg ρ) h2.le 2
  rw [Real.sq_sqrt hA] at hsq
  constructor
  · linarith
  · nlinarith [hsq]

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Produce one actual uniformly shrunk strip and native flow carrying separated
whole tubes for every ordered selected pair. Original charts and model radii,
original physical-end fields and full real-time end flows are retained. The
positive common width and positive radius are both chosen internally. -/
theorem exists_gradientLikeStrip_disjoint_tubes
    {D₀ D : GradientLikeStrip fiveModel g a b crit}
    {F₀ : RelativeGradientFlow D₀} {F : RelativeGradientFlow D}
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε : ℝ}
    (hS : NativeStageSetup D₀ crit₁ ε)
    (hD : NativeStageInv D₀ F₀ D F crit₁ crit₁ ε) :
    ∃ (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E) (ρ : ℝ),
      0<ρ ∧ 4*ρ^2<ε ∧
      (∀q hq,(E.chart q hq).χ=(D₀.chart q hq).χ ∧
        (E.chart q hq).k=(D₀.chart q hq).k ∧
        (E.chart q hq).R=(D₀.chart q hq).R ∧
        (E.chart q hq).R'=(D₀.chart q hq).R') ∧
      (∀q hq,(E.chart q hq).r₀=ρ/2) ∧
      (∀q hq,q∈crit₁ → E.rm q hq^2=32*ε) ∧
      (∀q hq,q∉crit₁ → E.rm q hq=D₀.rm q hq) ∧
      ∃ δ₀,0<δ₀ ∧ δ₀≤ε ∧ (2*ρ)^4≤2*ε*δ₀ ∧
        (∀q hq q' hq',q∈crit₁ → q'∈crit₁ → g q<g q' →
          Disjoint
            (FE.flow (g q+ε-(g q+33*ε)) ''
              ((E.chart q hq).χ '' E.rightTube q hq ε δ₀))
            (FE.flow (g q'-ε-(g q+33*ε)) ''
              ((E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀))) ∧
        NativeFlow.TangentToEnds U (toNativeField E.V) ∧
        (∀p hp x,x∈(E.chart p hp).χ '' Metric.ball 0 (E.chart p hp).R' →
          nativeModel.IsInteriorPoint x) ∧
        (∀x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),E.V x=D₀.V x) ∧
        (∀x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
          toNativeField E.V x=toNativeField D₀.V x) ∧
        (∀x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
          ∀t,FE.flow t x=F₀.flow t x) ∧
        (∀x∈(PairTubeControl.halfBalls D)ᶜ,E.V x=D.V x) := by
  classical
  have hε := hS.hε
  obtain ⟨δ₀,hδ₀,hδ₀ε,hpair⟩ :=
    UniformPairTubeWidth.exists_uniform_pair_tube_width F (S:=crit₁) hε (by
      rintro ⟨q,q'⟩ hx
      obtain ⟨hq₁,hq'₁⟩ := Finset.mem_product.1 hx
      by_cases hlt : g q<g q'
      · have hq : q∈crit := ((hS.hcrit₁ q).1 hq₁).1
        have hq' : q'∈crit := ((hS.hcrit₁ q').1 hq'₁).1
        obtain ⟨δ,hδ,hδP⟩ := PairTubeControl.exists_pair_tube F hS.hf hε
          hS.hgap (fun {p} hp {q} hq h=>hS.hinj p hp q hq h) hS.hmid
          (fun m hm _=>hD.R_sq hS m hm) (hD.r₀_sq_lt hS) hq hq' hq₁ hq'₁ hlt
          (hD.disjoint hq hq₁ hq' hq'₁ hlt)
          (fun m hm hm₁ hm_lt x hx s hs=>hD.arm hm hm₁ hq' hq'₁ hm_lt hx hs)
        exact ⟨δ,hδ,fun d hd hdle _ _ _=>hδP d hd hdle⟩
      · exact ⟨1,one_pos,fun _ _ _ _ _ h=>absurd h hlt⟩)
  let shrinkBound : ℝ := min (ε/4) (Real.sqrt (2*ε*δ₀/16))
  have hBound : 0<shrinkBound := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  obtain ⟨ρ,E,FE,hρ,hρle,hRhoBound,hEchart,hEr₀,_hEr₀small,hErm,hEV,htanE,_hFEzero,_hendNative⟩ :=
    NativeFiniteShrinkAll.exists_uniform_shrink_native D hS.hf (hD.htan hS) (hD.hint hS) hBound
  obtain ⟨hρε,hρδ⟩ := shrink_radius_bounds hε hδ₀ hρ hRhoBound
  have hVout : ∀x∈(PairTubeControl.halfBalls D)ᶜ,E.V x=D.V x := by
    intro x hx
    exact hEV x (fun p hp h=>hx ((PairTubeControl.mem_halfBalls_iff D).2 ⟨p,hp,h⟩))
  have hintE : ∀p hp x,x∈(E.chart p hp).χ '' Metric.ball 0 (E.chart p hp).R' →
      nativeModel.IsInteriorPoint x := by
    intro p hp x hx
    rw [(hEchart p hp).1,(hEchart p hp).2.2.2] at hx
    exact hD.hint hS p hp x hx
  have hendV : ∀x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),E.V x=D₀.V x := by
    intro x hx
    refine (hEV x ?_).trans (hD.end_field hx)
    intro p hp hxhalf
    have hxfull : x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      image_mono (GradientLikeStrip.half_r₀_ball_subset (D:=D) (p:=p) (hp:=hp)) hxhalf
    have hbdy : x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hx
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
      (hD.hint hS p hp x hxfull) hbdy
  refine ⟨E,FE,ρ,hρ,hρε,fun q hq=>?_,hEr₀,fun q hq hq₁=>?_,
    fun q hq hq₁=>?_,δ₀,hδ₀,hδ₀ε,hρδ,?_,htanE,hintE,hendV,?_,?_,hVout⟩
  · obtain ⟨h1,h2,h3,h4⟩ := hEchart q hq
    obtain ⟨h1',h2',h3',h4'⟩ := hD.1 q hq
    exact ⟨h1.trans h1',h2.trans h2',h3.trans h3',h4.trans h4'⟩
  · rw [hErm q hq,hD.2.2.1 q hq hq₁]
  · rw [hErm q hq,hD.2.2.2.1 q hq hq₁]
  · intro q hq q' hq' hq₁ hq'₁ hlt
    obtain ⟨hdisj,havoid⟩ :=
      hpair (q,q') (Finset.mem_product.2 ⟨hq₁,hq'₁⟩) hq hq' hlt
    obtain ⟨hRT,hLT⟩ := pair_tube_images_eq_of_shrink F FE hS hD
      (fun p hp=>⟨(hEchart p hp).1,(hEchart p hp).2.1⟩)
      (fun x hx=>(hVout x hx).symm) hδ₀ε hq hq' hq₁ hq'₁ hlt havoid
    rw [hRT,hLT]
    exact hdisj
  · intro x hx
    exact congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hendV x hx)
  · intro x hx t
    exact EqualIndex.flow_eq_on_ends_of_V_eq F₀ FE hendV hx t

end Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeShrink

