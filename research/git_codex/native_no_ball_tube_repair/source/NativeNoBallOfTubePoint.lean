import NativeArmAvoidsOfTube

/-! Actual native port of the finite maximal-visited-critical-point
argument in EqualIndexPosition.lean:1327–1383. The actual complete flow F
is used in every trajectory and tube image. The dynamic middle-avoidance
premise of DS173 is proved from finite maximality, not assumed. -/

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
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A point of an actual selected left tube never visits the rho-ball of
any lower selected critical point under the same original nonnegative-time
native flow. Static selected-height interval closure suffices: the local
dynamic middle-avoidance condition is produced by finite maximality. -/
theorem no_ball_of_tube_point
    {E : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow E)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {S : Finset (CappedCylinder (U:Set P))} {ε : ℝ} (hε : 0<ε)
    (hgap : ∀p∈crit,∀q∈crit,g p<g q→g p+40*ε<g q)
    (hab : ∀p∈crit,a+40*ε<g p ∧ g p+40*ε<b)
    (hinj : ∀p∈crit,∀q∈crit,g p=g q→p=q)
    (hmid : ∀m∈crit,∀q∈S,∀q'∈S,g q<g m→g m<g q'→m∈S)
    {ρ : ℝ} (hρ : 0<ρ) (hρε : 4*ρ^2<ε)
    (hE2 : ∀q (hq:q∈crit),(E.chart q hq).r₀=ρ/2)
    (hE3 : ∀q (hq:q∈crit),q∈S→E.rm q hq^2=32*ε)
    {δ₀ : ℝ} (hδ₀ε : δ₀≤ε) (hρδ : (2*ρ)^4≤2*ε*δ₀)
    (htube : ∀q (hq:q∈crit) q' (hq':q'∈crit),q∈S→q'∈S→g q<g q'→
      Disjoint
        (F.flow (g q+ε-(g q+33*ε)) '' ((E.chart q hq).χ '' E.rightTube q hq ε δ₀))
        (F.flow (g q'-ε-(g q+33*ε)) '' ((E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀)))
    {q' : CappedCylinder (U:Set P)} (hq' : q'∈crit) (hq'S : q'∈S)
    {e : CappedCylinder (U:Set P)}
    (he : e∈(E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀) :
    ∀q (hq:q∈crit),q∈S→g q<g q'→∀t,0≤t→
      F.flow t e∉(E.chart q hq).χ '' {z | morseNorm 5 z<ρ} := by
  classical
  have hR4 : ∀m (hm:m∈crit),m∈S→4*ε≤(E.chart m hm).R^2 := by
    intro m hm hmS
    have h1 : E.rm m hm^2≤(E.chart m hm).R^2 :=
      pow_le_pow_left₀ (E.rm_pos m hm).le (E.hrm m hm).2 2
    rw [hE3 m hm hmS] at h1
    linarith
  have hfe : g e=g q'-ε := by
    obtain ⟨y,hy,rfl⟩ := he
    have h1 := ModelField.nf_sub_eq (E.chart q' hq').hk (g q') y
    rw [hy.1] at h1
    have hsq := morseNorm_sq_eq_negPart_add_posPart (E.chart q' hq').hk y
    have hyR : morseNorm 5 y≤(E.chart q' hq').R := by
      refine MorseNormalChart.morseNorm_le_of_sq_le (E.chart q' hq').R_pos.le ?_
      linarith [hy.2,hR4 q' hq' hq'S]
    rw [(E.chart q' hq').hnorm y hyR]
    exact hy.1
  have hsbE : ∀m (hm:m∈crit) x,x∈E.smallBall m hm→
      g x∈Icc (g m-ε/4) (g m+ε/4) := by
    intro m hm x hx
    obtain ⟨y,hy,rfl⟩ := hx
    change morseNorm 5 y<(E.chart m hm).r₀ at hy
    have hyR : morseNorm 5 y≤(E.chart m hm).R := hy.le.trans (E.r₀_lt_R m hm).le
    have hyρ : morseNorm 5 y<ρ/2 := by rwa [hE2 m hm] at hy
    have hysq : morseNorm 5 y^2<(ρ/2)^2 :=
      pow_lt_pow_left₀ hyρ (ModelField.morseNorm_nonneg y) two_ne_zero
    have hsq := morseNorm_sq_eq_negPart_add_posPart (E.chart m hm).hk y
    have hn := morseNormalForm_split (E.chart m hm).hk (g m) y
    rw [(E.chart m hm).hnorm y hyR,hn]
    constructor <;> nlinarith [sq_nonneg ‖negPart (E.chart m hm).hk y‖,
      sq_nonneg ‖posPart (E.chart m hm).hk y‖]
  have hfar : ∀q∈crit,∀m∈crit,m≠q→g m+40*ε<g q ∨ g q+40*ε<g m := by
    intro q hq m hm hmq
    rcases lt_trichotomy (g m) (g q) with h|h|h
    · exact Or.inl (hgap m hm q hq h)
    · exact absurd (hinj m hm q hq h) hmq
    · exact Or.inr (hgap q hq m hm h)
  intro q hq hqS hlt t ht hmem
  let A : Finset (CappedCylinder (U:Set P)) := S.filter fun m =>
    g q≤g m ∧ g m<g q' ∧ ∃t,0≤t ∧ ∃hm:m∈crit,
      F.flow t e∈(E.chart m hm).χ '' {z | morseNorm 5 z<ρ}
  have hqA : q∈A := Finset.mem_filter.mpr ⟨hqS,le_rfl,hlt,t,ht,hq,hmem⟩
  obtain ⟨m₀,hm₀A,hm₀max⟩ := Finset.exists_max_image A g ⟨q,hqA⟩
  obtain ⟨hm₀S,-,hm₀lt,t₀,ht₀,hm₀,hmem₀⟩ := Finset.mem_filter.mp hm₀A
  have hm₀ab := hab m₀ hm₀
  refine arm_avoids_of_tube F F hg hε hm₀ hq' hm₀lt (c:=g m₀+33*ε) rfl
    ⟨by linarith [hm₀ab.1],by linarith [hm₀ab.2]⟩ (r':=2*ρ) (by positivity) (by nlinarith)
    hρδ (hE3 m₀ hm₀ hm₀S) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hsbE (hfar m₀ hm₀) (hab q' hq') hm₀ab
    (htube m₀ hm₀ q' hq' hm₀S hq'S hm₀lt) he hfe ?_ ht₀ ?_
  · intro p' hp' hfm hfq' s hs hmem'
    have hp'S : p'∈S := hmid p' hp' m₀ hm₀S q' hq'S hfm hfq'
    have hp'A : p'∈A := Finset.mem_filter.mpr
      ⟨hp'S,by linarith [hm₀max q hqA],hfq',s,hs.1,hp',
        image_mono (fun z (hz:morseNorm 5 z<(E.chart p' hp').r₀) =>
          show morseNorm 5 z<ρ by rw [hE2 p' hp'] at hz; linarith) hmem'⟩
    exact absurd (hm₀max p' hp'A) (not_le.mpr hfm)
  · have hh : 2*ρ/2=ρ := by ring
    rw [hh]
    exact hmem₀

end Poincare4D.NativeRelativeCriticalSwap
