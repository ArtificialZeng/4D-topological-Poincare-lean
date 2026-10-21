import NativeCrossingInvariant
import NativeCrossingQMinimum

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
/-- The actual crossing region admits no confined forward orbit. Compactness
and antitonicity give an invariant constant-Lyapunov limit set; the minimum
of the original height on that set contradicts the actual field rates. -/
theorem exists_exit_crossingRegion {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) :
    ∃ t : ℝ,0≤t ∧ Φ t x∉crossingRegion C K hg hε hchart hlt ρs := by
  by_contra hnone
  have hcon : ∀ t : ℝ,0≤t → Φ t x∈crossingRegion C K hg hε hchart hlt ρs := by
    simpa only [not_exists,not_and,not_not] using hnone
  obtain ⟨Ω,hne,hcompact,hsub,hinv,ell,hlevel⟩ :=
    CrossingCompactExit.exists_invariant_level_of_antitone Φ
      (isCompact_crossingRegion D F hg hp hq hε hchart hlt C K G ρs)
      (continuousOn_lyapunov_crossing D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB)
      (fun z T hT=>lyapunov_antitone_segment D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ z T hT) hcon
  obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hne hg.continuous.continuousOn
  have hzC := hsub hz
  have hge : ∀ t : ℝ,g z≤g (Φ t z) := fun t=>hmin (hinv t hz)
  have hloc : IsLocalMin (fun t=>g (Φ t z)) 0 := by
    filter_upwards [] with t
    simpa only [Φ.map_zero_apply] using hge t
  have hconst : ∀ t : ℝ,lyapunovFunction C K hg hε hchart hlt (Φ t z)=lyapunovFunction C K hg hε hchart hlt z :=
    fun t=>(hlevel _ (hinv t hz)).trans (hlevel z hz).symm
  have hc : ∀ t : ℝ,0≤t → Φ t z∈crossingRegion C K hg hε hchart hlt ρs := fun t _=>hsub (hinv t hz)
  by_cases hpB : z∈pBall C
  · exact no_min_pBall D F hg hp hq hε hchart hlt C K G hAs Φ hΦ hzC hpB hloc hconst
  by_cases hqB : z∈qBall C
  · exact no_min_qBall D F hg hp hq hε hchart hlt C K G Φ hΦ hqB hc hge hconst
  have hzM : z∈middle C K hg hε hchart hlt := by
    rcases hzC with (hA|hM)|hQ
    · exact False.elim (hpB (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hA))
    · exact hM
    · exact False.elim (hqB (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ))
  have hlo : (k).middle.lo₂<g z := by
    rcases hzM.2.1.eq_or_lt with h|h
    · exact False.elim (hpB (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs
        (middle_lo₂_annulus D F hg hp hq hε hchart hlt C K G hsB hzM h.symm)))
    · exact h
  have hhi : g z<(k).middle.hi₁ := by
    rcases hzM.2.2.eq_or_lt with h|h
    · exact False.elim (hqB (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G
        (Hhigh D F hp hq hg hε hchart hlt C K G z hzM.1 h.ge)))
    · exact h
  exact no_min_middle D F hg hp hq hε hchart hlt C K G Φ hΦ hzM hlo hhi hc hloc hconst

include Hhigh in
theorem exists_hit_crossingExitSet {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {x : CappedCylinder (U:Set P)} (hx : x∈crossingRegion C K hg hε hchart hlt ρs) :
    ∃ t : ℝ,0≤t ∧ Φ t x∈crossingExitSet C K hg hε hchart hlt ρs ∧
      ∀ s∈Icc 0 t,Φ s x∈crossingRegion C K hg hε hchart hlt ρs := by
  obtain ⟨T,hT,hexit⟩ := exists_exit_crossingRegion D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ x
  exact crossing_hit_of_exit_time D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ hx hT hexit

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
