import NativeLocalRateTimeChange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeLocalRateTargets NativeLocalRateFlowTargets NativeLocalRateField
open NativeFlow NativeBoundaryFlow BoundaryCompatibleSeed

/-- Existing actual end-preserving F supplies native tangency of its field.
The height of each physical-end trajectory is constant; differentiate it. -/
theorem old_field_tangent (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D) :
    TangentToEnds U (toNativeField D.V) := by
  have hH : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))
  intro x hx
  have hconst : (height U ∘ fun t=>F.flow t x)=(fun _=>height U x) := by
    rcases hx with hx | hx
    · have hb : ∀ z : CappedCylinder (U:Set P),z∈range (bottom (U:Set P))→ height U z=0 := by
        rintro z ⟨y,rfl⟩
        rfl
      funext t
      exact (hb _ ((F.ends x t).1.mpr hx)).trans (hb x hx).symm
    · have ht : ∀ z : CappedCylinder (U:Set P),z∈range (top (U:Set P))→ height U z=1 := by
        rintro z ⟨y,rfl⟩
        rfl
      funext t
      exact (ht _ ((F.ends x t).2.mpr hx)).trans (ht x hx).symm
  have hd := DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve
    (height U) hH (toNativeField D.V) (F.native_integral x) 0
  rw [hconst] at hd
  have hz := hd.unique (hasDerivAt_const 0 (height U x))
  let Q : CappedCylinder (U:Set P)→ℝ := fun z=>(NormedSpace.fromTangentSpace (height U z))
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z (toNativeField D.V z))
  have hz' : Q (F.flow 0 x)=0 := by
    have hh := congrArg (NormedSpace.fromTangentSpace (height U (F.flow 0 x))) hz
    simpa only [map_zero] using hh
  rw [F.initial] at hz'
  exact hz' 

/-- TRUE new flow construction. Tangency is derived from old F and actual
lambda=1 on ends; the native compact-field completeness/smooth-flow API supplies Fp. -/
theorem exists_normalized_flow (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {lam : CappedCylinder (U:Set P)→ℝ} {B : ℝ} {hp : p∈crit} {hq : q∈crit}
    {Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}}
    (N : NormalizedPairResult D hp hq lam B Dp) : Nonempty (RelativeGradientFlow Dp) := by
  apply exists_relative_gradient_flow Dp
  intro x hx
  have hl : lam x=1 := (N.nearEnds x hx).eq_of_nhds
  change (NormedSpace.fromTangentSpace (height U x))
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x (toNativeField Dp.V x))=0
  rw [N.nativeField x,hl,one_smul]
  exact old_field_tangent D F x hx

/-- On both physical ends the new flow is literally the old F, not only
an unspecified end-preserving reparametrization. -/
theorem normalized_flow_ends (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {lam : CappedCylinder (U:Set P)→ℝ} {B : ℝ} {hp : p∈crit} {hq : q∈crit}
    {Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}} (Fp : RelativeGradientFlow Dp)
    (N : NormalizedPairResult D hp hq lam B Dp)
    (x : CappedCylinder (U:Set P)) (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (t : ℝ) : Fp.flow t x=F.flow t x := by
  have hc : IsMIntegralCurve (fun s=>F.flow s x) (toNativeField Dp.V) := by
    intro s
    have he : F.flow s x∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
      rcases hx with hx | hx
      · exact Or.inl ((F.ends x s).1.mpr hx)
      · exact Or.inr ((F.ends x s).2.mpr hx)
    have hl : lam (F.flow s x)=1 := (N.nearEnds _ he).eq_of_nhds
    have hv : toNativeField Dp.V (F.flow s x)=toNativeField D.V (F.flow s x) := by
      rw [N.nativeField,hl,one_smul]
    change HasMFDerivAt 𝓘(ℝ,ℝ) nativeModel (fun s=>F.flow s x) s
      ((1 : ℝ→L[ℝ] ℝ).smulRight (toNativeField Dp.V (F.flow s x)))
    rw [hv]
    exact F.native_integral x s
  have hh := NativeFlow.integralCurve_eq (I:=nativeModel)
    ((toNativeField_smooth Dp.V Dp.smooth).of_le (by simp : (1:ℕ∞ω)≤∞))
    (Fp.native_integral x) hc (t₀:=0) (by rw [Fp.initial,F.initial])
  exact congrFun hh t

/-- Full chart equality transports the dependent index-one arm witness. -/
theorem arm_condition_congr (eps : ℝ) (S : Set (CappedCylinder (U:Set P)))
    (d e : MorseNormalChart fiveModel g q) (hde : d=e) :
    (∃ hk : d.k=1,∃ i : Fin 2,
      d.χ (NativeBridgeArmGeometry.armPt d hk eps i)∈S ∧
      d.χ (NativeBridgeArmGeometry.armPt d hk eps (i+1))∉S) ↔
    (∃ hk : e.k=1,∃ i : Fin 2,
      e.χ (NativeBridgeArmGeometry.armPt e hk eps i)∈S ∧
      e.χ (NativeBridgeArmGeometry.armPt e hk eps (i+1))∉S) := by
  cases hde
  rfl

/-- CP2 FULL: actual new flow and every original oriented orbit/capture/basin
fact, using the positive UNIFORMLY BOUNDED scalar and global native uniqueness. -/
theorem nativeLocalRateFlowTarget_holds :
    nativeLocalRateFlowTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) := by
  intro hg hM D F hp hq ha hcut hb hpImage hqImage hcentre
  obtain ⟨lam,B,Dp,N⟩ := nativeLocalRateNormalizationTarget_holds hg hM D F hp hq ha hcut hb hpImage hqImage hcentre
  obtain ⟨Fp⟩ := exists_normalized_flow D F N
  have hhitting := NativeLocalRateTimeChange.exists_native_flow_mem_iff
    F Fp N.scalarSmooth.continuous zero_lt_one N.bounds N.field
  have hforward := NativeLocalRateTimeChange.exists_native_nonneg_flow_mem_iff
    F Fp N.scalarSmooth.continuous zero_lt_one N.bounds N.field
  have hbasin : ∀ r hr hrold,Fp.indexZeroBasin r hr=F.indexZeroBasin r hrold := by
    intro r hr hrold
    ext x
    change (∃ t,0≤t ∧ Fp.flow t x∈(Dp.chart r hr).χ '' {y | morseNorm 5 y<Dp.rm r hr}) ↔
      ∃ t,0≤t ∧ F.flow t x∈(D.chart r hrold).χ '' {y | morseNorm 5 y<D.rm r hrold}
    rw [(N.charts r hr hrold).1,(N.charts r hr hrold).2]
    exact hforward x _
  have hcap : ∀ r hr hrold,Fp.nativeCaptured r hr=F.nativeCaptured r hrold := by
    intro r hr hrold
    ext x
    change (∃ t,Fp.flow t x∈(Dp.chart r hr).χ '' {y | morseNorm 5 y<Dp.rm r hr ∧ negPart (Dp.chart r hr).hk y=0}) ↔
      ∃ t,F.flow t x∈(D.chart r hrold).χ '' {y | morseNorm 5 y<D.rm r hrold ∧ negPart (D.chart r hrold).hk y=0}
    rw [(N.charts r hr hrold).1,(N.charts r hr hrold).2]
    exact hhitting x _
  refine ⟨lam,B,Dp,Fp,N,?_,normalized_flow_ends D F Fp N,hforward,hhitting,hbasin,hcap,?_⟩
  · intro x
    obtain ⟨tau,hmono,hzero,hsurj,hflow⟩ := NativeLocalRateTimeChange.exists_native_reparam
      F Fp N.scalarSmooth.continuous zero_lt_one N.bounds N.field x
    let e : ℝ≃oℝ := StrictMono.orderIsoOfSurjective tau hmono hsurj
    exact ⟨e,hzero,e.tendsto_atTop,hflow⟩
  · intro eps hp' hq'
    unfold RelativeGradientFlow.nativeGoodPairAt
    rw [(N.charts p hp' hp).1,hbasin p hp' hp]
    exact and_congr Iff.rfl (arm_condition_congr eps (F.indexZeroBasin p hp)
      (Dp.chart q hq') (D.chart q hq) (N.charts q hq' hq).1)

#print axioms nativeLocalRateFlowTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateFlow
