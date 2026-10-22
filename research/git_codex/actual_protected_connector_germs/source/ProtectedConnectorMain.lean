import ProtectedConnectorFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedConnectorMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets ProtectedConnectorTargets ProtectedConnectorField ProtectedConnectorFlow NativeFlow
open MonotoneConnectorArc MonotoneConnectorNormalize InteriorCorridorField
open NativeRelativeCriticalSwap.NativeLocalRateCutoff
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {O U0 U1 : Set (CappedCylinder (U:Set P))} {a b eta delta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}
  {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}

/-- Whole signed descending segment, including both orientations. -/
theorem descending_intermediate {s t r : ℝ} (hs : s∈Icc a b) (ht : t∈Icc a b)
    (hr : r∈uIcc 0 (s-t)) : s-r∈Icc a b := by
  rcases le_total t s with h | h
  · rw [uIcc_of_le (sub_nonneg.mpr h)] at hr
    constructor <;> linarith [ht.1,hs.2,hr.1,hr.2]
  · rw [uIcc_of_ge (sub_nonpos.mpr h)] at hr
    constructor <;> linarith [hs.1,ht.2,hr.1,hr.2]

/-- Identify from an interior parameter, extend to the CLOSED endpoints by
actual continuity, and use the group law to start at ANY central point.
No compatibility of the original endpoint fields outside [a,b] is invented. -/
theorem passage_of_field (hArc : MonotoneArc g O a b delta gamma)
    (A : ProtectedField g O a b eta gamma X0 X1 U0 U1)
    (F : CompleteProtectedFlow A) : ProtectedPassage A F := by
  let c := (a+b)/2
  have hc : c∈Ioo a b := ⟨by dsimp [c];linarith [hArc.ordered],by dsimp [c];linarith [hArc.ordered]⟩
  have hgamma : IsMIntegralCurveOn (I:=nativeModel) gamma (fun x=>-A.V x) (Ioo a b) := by
    intro t ht
    have ht' : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
    have hd := ((arc_smoothAt hArc ht').mdifferentiableAt (by simp)).hasMFDerivAt
    apply (hd.congr_mfderiv ?_).hasMFDerivWithinAt
    simp only [A.along t ht',neg_neg]
    apply ContinuousLinearMap.ext
    intro r
    convert (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t).map_smul (r:ℝ) (1:ℝ) using 1 <;>
      first | rfl | simp only [smul_eq_mul,mul_one]
  have hf : IsMIntegralCurve (I:=nativeModel) (fun r=>F.flow (c-r) (gamma c)) (fun x=>-A.V x) := by
    have he : (fun r=>F.flow (c-r) (gamma c))=
        ((fun r=>F.flow r (gamma c)) ∘ (· * (-1:ℝ))) ∘ (· + (-c)) := by
      funext r
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [he]
    have hmul : IsMIntegralCurve (I:=nativeModel)
        ((fun r=>F.flow r (gamma c)) ∘ (· * (-1:ℝ)))
        (fun x=>(-1:ℝ) • A.V x) :=
      IsMIntegralCurve.comp_mul (I:=nativeModel) (F.integral (gamma c)) (-1)
    have hadd : IsMIntegralCurve (I:=nativeModel)
        (((fun r=>F.flow r (gamma c)) ∘ (· * (-1:ℝ))) ∘ (· + (-c)))
        (fun x=>(-1:ℝ) • A.V x) :=
      IsMIntegralCurve.comp_add (I:=nativeModel) hmul (-c)
    have hvneg : (fun x=>(-1:ℝ) • A.V x)=(fun x=>-A.V x) := by
      funext x
      exact neg_one_smul ℝ (A.V x)
    rw [hvneg] at hadd
    exact hadd
  have he : EqOn gamma (fun t=>F.flow (c-t) (gamma c)) (Ioo a b) :=
    integralCurveOn_Ioo_eqOn hc (A.smooth.neg_section.of_le (by simp)) hgamma
      (hf.isMIntegralCurveOn _) (by rw [sub_self,F.initial])
  have hfc : Continuous (fun t=>F.flow (c-t) (gamma c)) :=
    F.smooth.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hec : EqOn gamma (fun t=>F.flow (c-t) (gamma c)) (Icc a b) :=
    he.of_subset_closure
      (fun t ht=>(arc_smoothAt hArc ht).continuousAt.continuousWithinAt)
      hfc.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo hArc.ordered.ne])
  have horbit : ∀ s∈Icc a b,∀ t∈Icc a b,F.flow (s-t) (gamma s)=gamma t := by
    intro s hs t ht
    rw [hec hs,F.add]
    rw [show (c-s)+(s-t)=c-t by ring]
    exact (hec ht).symm
  have hwhole : ∀ s∈Icc a b,∀ t∈Icc a b,∀ r∈uIcc 0 (s-t),
      s-r∈Icc a b ∧ F.flow r (gamma s)=gamma (s-r) ∧ g (F.flow r (gamma s))=s-r := by
    intro s hs t ht r hr
    have hm := descending_intermediate hs ht hr
    have hfollows : F.flow r (gamma s)=gamma (s-r) := by
      convert horbit s hs (s-r) hm using 1 <;> congr 1 <;> ring
    refine ⟨hm,hfollows,?_⟩
    rw [hfollows]
    exact hArc.height _ (central_subset_enlarged hArc hm)
  refine ⟨horbit,hwhole,?_⟩
  intro s hs
  have hsc : s∈Icc a b := ⟨hs.1.le,hs.2⟩
  have ha : a∈Icc a b := ⟨le_rfl,hArc.ordered.le⟩
  have hm : ∀ r∈Icc 0 (s-a),r∈uIcc 0 (s-a) := by
    intro r hr
    rwa [uIcc_of_le (sub_nonneg.mpr hs.1.le)]
  refine ⟨sub_pos.mpr hs.1,horbit s hsc a ha,?_,?_⟩
  · intro r hr
    have hh := hwhole s hsc a ha r (hm r hr)
    rw [hh.2.1]
    exact ⟨s-r,hh.1,rfl⟩
  · intro r hr
    rw [(hwhole s hsc a ha r (hm r ⟨hr.1,hr.2.le⟩)).2.2]
    linarith [hr.2]

/-- TRUE raw complete producer: actual germs, flow and closed first hitting
are all outputs from original compatible fields and the honest monotone arc. -/
theorem actualProtectedConnectorTarget_holds :
    actualProtectedConnectorTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ O hO hInt hReg a b delta gamma hArc X0 X1 U0 U1 eta hG
  obtain ⟨A⟩ := actualProtectedConnectorFieldTarget_holds D₀ O hO hInt hReg a b delta gamma hArc X0 X1 U0 U1 eta hG
  obtain ⟨F⟩ := exists_complete_protected_flow A
  exact ⟨A,F,passage_of_field hArc A F⟩

#print axioms actualProtectedConnectorTarget_holds
end Poincare4D.ProtectedConnectorMain
