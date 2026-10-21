import NativeCrossingExit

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
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε< D.rm r hr^2)
  (hlt : g p+2*ε< g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K


include G
open NativeQChartFlowODETargets


variable (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
  (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))


include Hhigh in
theorem exists_lyapunov_lt_of_notMem_exceptional {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hzC : z∈crossingRegion C K hg hε hchart hlt ρs)
    (hZ : z∉lyapunovExceptionalSet D F hg hp hq hε hchart hlt C K ρs)
    (hcon : ∀ t : ℝ,0≤t → Φ t z∈crossingRegion C K hg hε hchart hlt ρs) :
    ∃ t : ℝ,0<t ∧ lyapunovFunction C K hg hε hchart hlt (Φ t z)<lyapunovFunction C K hg hε hchart hlt z := by
  by_cases hA : z∈pClosedAnnulus C ρs
  · have hT : z∈(k).middle.orientedTube := by
      by_contra hn
      exact hZ (Or.inl (Or.inl ⟨hA,Or.inl hn⟩))
    have h0 : (k).middle.ζ z≠0 := fun hh=>hZ (Or.inl (Or.inl ⟨hA,Or.inr (Or.inl hh)⟩))
    have hn : ‖(k).middle.ζ z‖<K.δ' := lt_of_not_ge (fun hh=>hZ (Or.inl (Or.inl ⟨hA,Or.inr (Or.inr hh)⟩)))
    exact exists_lyapunov_lt_pClosedAnnulus D F hg hp hq hε hchart hlt C K G hAs Φ hΦ hA hT h0 hn
  by_cases hQ : z∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt
  · have hqB := qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ
    let y := (D.chart q hq).χ.symm z
    have hu0 : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≠0 := fun hh=>hZ (Or.inr ⟨hQ,Or.inl hh⟩)
    have hQ0 : NativeQPositiveFaceTargets.qNormProductSq C y≠0 := fun hh=>hZ (Or.inr ⟨hQ,Or.inr (Or.inl hh)⟩)
    have hy := qPositive_inverse D F hg hp hq hε hchart hlt C K G hQ
    have hu : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y := lt_of_le_of_ne hy.1 hu0.symm
    have hprod : 0<NativeQPositiveFaceTargets.qNormProductSq C y :=
      lt_of_le_of_ne (qNormProduct_nonneg D F hg hp hq hε hchart hlt C K y) hQ0.symm
    have hw : qPushWeight D F hg hp hq hε hchart hlt C K y≠0 ∨ qTransverseWeight D F hg hp hq hε hchart hlt C K y≠0 := by
      by_cases hh : qPushWeight D F hg hp hq hε hchart hlt C K y=0
      · exact Or.inr (fun h=>hZ (Or.inr ⟨hQ,Or.inr (Or.inr ⟨hh,h⟩)⟩))
      · exact Or.inl hh
    exact exists_lyapunov_lt_qBall D F hg hp hq hε hchart hlt C K G Φ hΦ hqB hu hprod hw hcon
  have hzM : z∈middle C K hg hε hchart hlt := by
    rcases hzC with (ha|hm)|hq0
    · exact False.elim (hA ha)
    · exact hm
    · exact False.elim (hQ hq0)
  have h0 : (k).middle.ζ z≠0 := fun hh=>hZ (Or.inl (Or.inr ⟨hzM,Or.inl hh⟩))
  have hn : ‖(k).middle.ζ z‖<K.δ' := lt_of_not_ge (fun hh=>hZ (Or.inl (Or.inr ⟨hzM,Or.inr hh⟩)))
  have hlo : (k).middle.lo₂<g z := lt_of_le_of_ne hzM.2.1 (fun hh=>hA (middle_lo₂_annulus D F hg hp hq hε hchart hlt C K G hsB hzM hh.symm))
  have hhi : g z<(k).middle.hi₁ := lt_of_le_of_ne hzM.2.2 (fun hh=>hQ (Hhigh D F hp hq hg hε hchart hlt C K G z hzM.1 hh.ge))
  exact exists_lyapunov_lt_middle D F hg hp hq hε hchart hlt C K G Φ hΦ hzM hlo hhi h0 hn hcon

/-- Same exceptional-set escape predicate as the reference. The native finite
exit proof above uses a compact invariant-level minimum argument, so these
escape results are corollaries rather than premises of finite exit. -/
def leaves (ρs : ℝ) (Φ : Flow ℝ (CappedCylinder (U:Set P))) (z : CappedCylinder (U:Set P)) : Prop :=
  ∃ t : ℝ,0≤t ∧ Φ t z∉crossingRegion C K hg hε hchart hlt ρs∩lyapunovExceptionalSet D F hg hp hq hε hchart hlt C K ρs

include Hhigh in
theorem leaves_all {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (z : CappedCylinder (U:Set P)) : leaves D F hg hp hq hε hchart hlt C K ρs Φ z := by
  obtain ⟨t,ht,hex⟩ := exists_exit_crossingRegion D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z
  exact ⟨t,ht,fun h=>hex h.1⟩

theorem leaves_of_notMem_exceptional {ρs : ℝ} (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    {z : CappedCylinder (U:Set P)} {t : ℝ} (ht : 0≤t)
    (hZ : Φ t z∉lyapunovExceptionalSet D F hg hp hq hε hchart hlt C K ρs) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := ⟨t,ht,fun h=>hZ h.2⟩

theorem leaves_shift {ρs : ℝ} (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    {z : CappedCylinder (U:Set P)} {t : ℝ} (ht : 0≤t)
    (h : leaves D F hg hp hq hε hchart hlt C K ρs Φ (Φ t z)) : leaves D F hg hp hq hε hchart hlt C K ρs Φ z := by
  obtain ⟨T,hT,hex⟩ := h
  exact ⟨T+t,add_nonneg hT ht,by simpa only [Φ.map_add] using hex⟩

include Hhigh in
theorem leaves_of_mem_middle_ζ_zero {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (_hz : z∈middle C K hg hε hchart hlt) (_hζ : (k).middle.ζ z=0) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := leaves_all D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z

include Hhigh in
theorem leaves_of_mem_pClosedBall {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (_hz : z∈NativePFirstAxialEntryTargets.pClosedBall C) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := leaves_all D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z

include Hhigh in
theorem leaves_of_mem_middle_δ' {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (_hz : z∈middle C K hg hε hchart hlt) (_hζ : K.δ'≤‖(k).middle.ζ z‖) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := leaves_all D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z

include Hhigh in
theorem leaves_of_mem_qPositiveRegion {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (_hz : z∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := leaves_all D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z

include Hhigh in
theorem leaves_of_mem_middle {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (_hz : z∈middle C K hg hε hchart hlt) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := leaves_all D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z

include Hhigh in
theorem leaves_of_mem_crossingRegion {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (_hz : z∈crossingRegion C K hg hε hchart hlt ρs) :
    leaves D F hg hp hq hε hchart hlt C K ρs Φ z := leaves_all D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
