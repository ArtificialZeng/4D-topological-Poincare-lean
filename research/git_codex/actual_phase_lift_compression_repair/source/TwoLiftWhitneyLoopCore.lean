import TwoLiftHalfParameters

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage CompressionSphere
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- The actual two-lift sphere kills every path between its reflected cap
points. The proof fills two real-angle lifts, uses the original torus longitude
nullity at the equator, and only then uses source-sphere simple connectivity.
This is an unperturbed group-label statement, not an embedded Whitney disk. -/
theorem actual_cap_pair_paths_null
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) :
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (d : ℂ→ieSet T v) (ε a b δ : ℝ)
      (β : Circle) (θ ell : ℝ→ℝ),
    0<ε → 0<a → a<b → b<1/2 → Continuous θ → Continuous ell →
    (∀ h,h≤-b → θ h=δ) → (∀ h,b≤h → θ h=2*Real.pi-δ) →
    (∀ h,b≤|h| → ell h=2/Real.sqrt 3) →
    (∀ h,|h|≤a → ell h=(Real.sqrt (1-h^2))⁻¹) →
    (∀ p : CellBoundary 3,|sh p|≤b → |‖ell (sh p) • sxy p‖-1|<ε/4) →
    (∀ z : ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) →
    Continuous (jointCap (ieMarkedChart T v hT j) d ε β) →
    ∀ hS : Continuous (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell),
    CapPairPathsNull ⟨twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell,hS⟩ ε := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j d ε a b δ β θ ell hε ha hab hbh hθ hell hlo hup houter hinner hm hcol hJ hS q hq γ
  let c:=ieMarkedChart T v hT j
  let J : C(ℝ × ℂ,ieSet T v):=⟨jointCap c d ε β,hJ⟩
  let S : C(CellBoundary 3,ieSet T v):=⟨twoLiftCompressionMap c d ε β θ ell,hS⟩
  have hb:0<b:=ha.trans hab
  have hqneg:sh q<0:=by have hh:=hq.1;linarith
  let lam:=lowerHalfPath q hqneg
  let μ : Path (capReflect q) sourceEquator :=
    (lam.map continuous_reflect).cast rfl reflect_sourceEquator.symm
  let LP:=lowerParameters θ ell
  let UP:=upperParameters θ ell
  have hLP:Continuous LP:=lowerParameters_continuous θ ell hθ hell
  have hUP:Continuous UP:=upperParameters_continuous θ ell hθ hell
  obtain ⟨hstartL,hstartU⟩:=half_parameters_start θ ell hbh hlo hup houter q hq.1
  obtain ⟨hendL,hendU⟩:=half_parameters_equator θ ell ha.le hinner
  change LP q=(δ,capCoord q) at hstartL
  change UP q=(-δ,capCoord q) at hstartU
  change LP sourceEquator=(θ 0,(1:ℂ)) at hendL
  change UP sourceEquator=(θ 0-2*Real.pi,(1:ℂ)) at hendU
  let c0 : Path (LP q) (UP q):=
    (phaseParameterPath δ (-δ) (capCoord q)).cast hstartL hstartU
  let c1 : Path (LP sourceEquator) (UP sourceEquator):=
    (phaseParameterPath (θ 0) (θ 0-2*Real.pi) (1:ℂ)).cast hendL hendU
  have hfar:ε/2≤|‖capCoord q‖-1|:=by
    have hn:=hq.2
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hfixed (t : ℝ):J (t,capCoord q)=d (capCoord q):=
    jointCap_fixed c hε β d hcol hfar
  have h0:J (LP q)=J (UP q):=by
    rw [hstartL,hstartU]
    exact (hfixed δ).trans (hfixed (-δ)).symm
  have hc0:Path.Homotopic ((c0.map J.continuous).cast rfl h0) (Path.refl (J (LP q))):=by
    have he:((c0.map J.continuous).cast rfl h0)=Path.refl (J (LP q)):=by
      apply Path.ext
      funext t
      change J ((1-(t:ℝ))*δ+(t:ℝ)*(-δ),capCoord q)=J (LP q)
      rw [hstartL,hfixed,hfixed]
    exact he ▸ Path.Homotopic.refl _
  obtain ⟨h1raw,hc1raw⟩:=original_angular_bridge_null T hT v j d ε β 1 hε (θ 0) hJ
  have h1:J (LP sourceEquator)=J (UP sourceEquator):=by
    rw [hendL,hendU]
    exact h1raw
  have hc1:Path.Homotopic ((c1.map J.continuous).cast rfl h1) (Path.refl (J (LP sourceEquator))):=by
    have hx:J (LP sourceEquator)=J (θ 0,(1:ℂ)):=congrArg J hendL
    have hh:=hc1raw.pathCast hx hx
    have hr:(Path.refl (J (θ 0,(1:ℂ)))).cast hx hx=Path.refl (J (LP sourceEquator)):=by
      apply Path.ext
      funext t
      exact hx.symm
    change Path.Homotopic ((c1.map J.continuous).cast rfl h1)
      ((Path.refl (J (θ 0,(1:ℂ)))).cast hx hx) at hh
    rw [hr] at hh
    exact hh
  have hp:=paired_lift_paths_homotopic J (lam.map hLP) (lam.map hUP) c0 c1 h0 h1 hc0 hc1
  have hSq:S q=J (LP q):=actual_lower_lift_value c d ε β θ ell q hqneg.le
  have hSr:S (capReflect q)=J (UP q):=actual_upper_lift_value c d hε hb β θ ell hm q hqneg.le
  have hSe:S sourceEquator=J (LP sourceEquator):=
    actual_lower_lift_value c d ε β θ ell sourceEquator (by rw [sourceEquator_height])
  have hcap:S q=S (capReflect q):=hSq.trans (h0.trans hSr.symm)
  have hp':=hp.pathCast hSq hSe
  have heL:(((lam.map hLP).map J.continuous).cast hSq hSe)=lam.map S.continuous:=by
    apply Path.ext
    funext t
    exact (actual_lower_lift_value c d ε β θ ell (lam t) (lowerHalfPath_height q hqneg t)).symm
  have heU:((((lam.map hUP).map J.continuous).cast h0 h1).cast hSq hSe)=
      (μ.map S.continuous).cast hcap rfl:=by
    apply Path.ext
    funext t
    exact (actual_upper_lift_value c d hε hb β θ ell hm (lam t) (lowerHalfPath_height q hqneg t)).symm
  rw [heL,heU] at hp'
  have hn:= (hp'.hcomp (Path.Homotopic.refl ((μ.map S.continuous).cast hcap rfl).symm)).trans
    (Path.Homotopic.trans_symm _)
  have hΓ:Path.Homotopic (((lam.trans μ.symm).map S.continuous).cast rfl hcap) (Path.refl (S q)):=by
    simp only [Path.map_trans,←Path.map_symm]
    exact hn
  letI:=sourceSphere_simplyConnected
  have hg:=((SimplyConnectedSpace.paths_homotopic γ (lam.trans μ.symm)).map S).pathCast rfl hcap
  exact ⟨hcap,hg.trans hΓ⟩
end Poincare4D.ActualPhaseLiftCompression
