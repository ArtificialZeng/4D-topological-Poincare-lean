import NativeLocalRateGeometry
import NativeLocalRateScalar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateField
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

open NativeLocalRateTargets NativeLocalRateGeometry
open NativePairRestrictionCore

/-- Internal OUTPUT of the actual compact cutoff construction, never a raw
normalization premise. It contains no field or flow success assertion. -/
structure RateCutoffData (D : GradientLikeStrip fiveModel g a b crit) (hp : p∈crit) (hq : q∈crit)
    (phi : CappedCylinder (U:Set P)→ℝ) : Prop where
  smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ phi
  bounds : ∀ x,phi x∈Icc 0 1
  one : ∀ x∈correctionSet D p q a₁ a₂,phi x=1
  compact : IsCompact (tsupport phi)
  zone : tsupport phi⊆cutoffZone D hp hq

def profile (D : GradientLikeStrip fiveModel g a b crit) (phi : CappedCylinder (U:Set P)→ℝ) :
    CappedCylinder (U:Set P)→ℝ := fun x=>NativeLocalRateScalar.scalar (rate D x) (phi x)

section Coefficients
variable (D : GradientLikeStrip fiveModel g a b crit) {hp : p∈crit} {hq : q∈crit}
  {phi : CappedCylinder (U:Set P)→ℝ} (C : RateCutoffData (a₁:=a₁) (a₂:=a₂) D hp hq phi)

include C in
theorem one_implies_negative (x : CappedCylinder (U:Set P)) (he : phi x=1) : rate D x<0 := by
  have hn : phi x≠0 := by rw [he];norm_num
  exact (C.zone (subset_tsupport phi hn)).1.1

include C in
theorem profile_bounds (x : CappedCylinder (U:Set P)) :
    1≤profile D phi x ∧ -1≤profile D phi x*rate D x ∧ profile D phi x*rate D x≤0 :=
  NativeLocalRateScalar.scalar_bounds (D.rate x) (C.bounds x) (one_implies_negative D C x)

include C in
theorem profile_denominator (x : CappedCylinder (U:Set P)) :
    0<NativeLocalRateScalar.denominator (rate D x) (phi x) ∧
      NativeLocalRateScalar.denominator (rate D x) (phi x)≤1 ∧
      -rate D x≤NativeLocalRateScalar.denominator (rate D x) (phi x) :=
  NativeLocalRateScalar.denominator_bounds (D.rate x) (C.bounds x) (one_implies_negative D C x)

include C in
theorem profile_smooth (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (profile D phi) := by
  have hd := ((contMDiff_const (c:=(1:ℝ))).sub C.smooth).add (C.smooth.mul (rate_smooth D hg).neg)
  exact hd.inv₀ fun x=>(profile_denominator D C x).1.ne'

include C in
theorem selected_not_support {x : CappedCylinder (U:Set P)} (hx : x∈selectedClosed D hp hq) :
    x∉tsupport phi := fun ht=>(C.zone ht).1.2 hx

include C in
theorem ends_not_support {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P))) : x∉tsupport phi := by
  intro ht
  have hi := otherOpen_interior D (C.zone ht).2
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi
  change x∈nativeModel.boundary (CappedCylinder (U:Set P))
  rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
  exact hx

include C in
theorem profile_selected {x : CappedCylinder (U:Set P)} (hx : x∈selectedClosed D hp hq) :
    profile D phi=ᶠ[𝓝 x] (fun _=>1) :=
  NativeLocalRateScalar.scalar_eventually_one (selected_not_support D C hx)

include C in
theorem profile_ends {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P))) :
    profile D phi=ᶠ[𝓝 x] (fun _=>1) :=
  NativeLocalRateScalar.scalar_eventually_one (ends_not_support D C hx)

end Coefficients

theorem scaled_rate (D : GradientLikeStrip fiveModel g a b crit) (lam : CappedCylinder (U:Set P)→ℝ) (x : CappedCylinder (U:Set P)) :
    dfV fiveModel g (fun y=>lam y • D.V y) x=lam x*rate D x := by
  unfold rate dfV
  rw [map_smul]
  change (NormedSpace.fromTangentSpace (g x)) (lam x • (mfderiv fiveModel 𝓘(ℝ,ℝ) g x) (D.V x))=
    lam x • (NormedSpace.fromTangentSpace (g x)) ((mfderiv fiveModel 𝓘(ℝ,ℝ) g x) (D.V x))
  exact map_smul _ _ _

/-- The genuine produced normalized field and two-point gradient strip.
No old other-small-ball clearance is used. -/
def normalizedStrip (D : GradientLikeStrip fiveModel g a b crit)
    {phi : CappedCylinder (U:Set P)→ℝ} (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (C : RateCutoffData (a₁:=a₁) (a₂:=a₂) D hp hq phi) :
    GradientLikeStrip fiveModel g a₁ a₂ {p,q} where
  V := fun x=>profile D phi x • D.V x
  smooth := by
    exact (profile_smooth D C hg).smul_section (I:=fiveModel) (F:=Fin 5→ℝ)
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace fiveModel x) (s:=D.V) D.smooth
  compact := by
    apply D.compact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx hz
    apply hx
    change profile D phi x • D.V x=0
    rw [hz,smul_zero]
  rate := by
    intro x
    change -1≤dfV fiveModel g (fun y=>profile D phi y • D.V y) x ∧
      dfV fiveModel g (fun y=>profile D phi y • D.V y) x≤0
    rw [scaled_rate D]
    exact (profile_bounds D C x).2
  chart := fun r hr=>D.chart r (pair_mem hp hq hr)
  disjoint := fun r hr s hs hne=>D.disjoint r (pair_mem hp hq hr) s (pair_mem hp hq hs) hne
  inStrip := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hpImage
    · exact hqImage
  unit := by
    intro x hx hout
    change dfV fiveModel g (fun y=>profile D phi y • D.V y) x= -1
    rw [scaled_rate D]
    change NativeLocalRateScalar.scalar (rate D x) (phi x)*rate D x= -1
    by_cases he : rate D x= -1
    · rw [he]
      exact NativeLocalRateScalar.normalized_unit_of_rate (phi x)
    have hsome : ∃ r, ∃ hr : r∈crit, x∈(D.chart r hr).χ '' {y | morseNorm 5 y<(D.chart r hr).r₀} := by
      by_contra hn
      apply he
      apply D.unit x ⟨ha.trans hx.1,hx.2.trans hb⟩
      intro r hr hball
      exact hn ⟨r,hr,hball⟩
    obtain ⟨r,hr,hball⟩ := hsome
    have hrp : r≠p := by
      intro h
      subst r
      exact hout p (by simp) hball
    have hrq : r≠q := by
      intro h
      subst r
      exact hout q (by simp) hball
    have hK : x∈correctionSet D p q a₁ a₂ :=
      ⟨hx,r,hr,hrp,hrq,image_mono (fun y hy=>(show morseNorm 5 y<(D.chart r hr).r₀ from hy).le) hball⟩
    rw [C.one x hK]
    exact NativeLocalRateScalar.normalized_unit_of_one (correction_negative D hp hq hcentre hK ha hb)
  neg := by
    intro x hx hn
    change dfV fiveModel g (fun y=>profile D phi y • D.V y) x<0
    rw [scaled_rate D]
    have hold : x∉crit := by
      intro hmem
      have hxp : x≠p := fun he=>hn (by simp [he])
      have hxq : x≠q := fun he=>hn (by simp [he])
      exact hcentre x hmem hxp hxq hx
    exact mul_neg_of_pos_of_neg (lt_of_lt_of_le zero_lt_one (profile_bounds D C x).1)
      (D.neg x ⟨ha.trans hx.1,hx.2.trans hb⟩ hold)
  rm := fun r hr=>D.rm r (pair_mem hp hq hr)
  hrm := fun r hr=>D.hrm r (pair_mem hp hq hr)
  model := by
    intro r hr y hy
    let hrold := pair_mem hp hq hr
    have hsel : (D.chart r hrold).χ y∈selectedClosed D hp hq := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Or.inl ⟨y,hy.le,rfl⟩
      · exact Or.inr ⟨y,hy.le,rfl⟩
    have hprof := (profile_selected D C hsel).eq_of_nhds
    change mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart r hrold).χ.symm ((D.chart r hrold).χ y)
      (profile D phi ((D.chart r hrold).χ y) • D.V ((D.chart r hrold).χ y))=_
    rw [hprof,one_smul]
    exact D.model r hrold y hy

/-- Actual Morse substrip from the original compact band and the PRODUCED
normalized D; endpoint regularity is derived, not assumed. -/
theorem morse_substrip (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hM : MorseStrip fiveModel g a b) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) : MorseStrip fiveModel g a₁ a₂ := by
  refine ⟨hg,hcut,hM.compact.of_isClosed_subset (isClosed_Icc.preimage hg.continuous)
    (fun x hx=>⟨ha.trans hx.1,hx.2.trans hb⟩),?_,?_⟩
  · intro x he hc
    have hx : g x∈Icc a₁ a₂ := by
      rcases he with he | he
      · rw [he];exact ⟨le_rfl,hcut.le⟩
      · rw [he];exact ⟨hcut.le,le_rfl⟩
    have hn : x∉({p,q}:Finset _) := by
      intro hm
      have hi := Dp.inStrip x hm (Dp.chart x hm).p_mem_image_ball
      rcases he with he | he <;> linarith [hi.1,hi.2]
    have hrate := Dp.neg x hx hn
    change mfderiv fiveModel 𝓘(ℝ,ℝ) g x=0 at hc
    change dfV fiveModel g Dp.V x<0 at hrate
    unfold dfV at hrate
    rw [hc] at hrate
    simpa using hrate
  · intro x hx hc
    exact hM.nondegenerate x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩ hc

/-- TRUE CP1 Final: actual scalar, uniform bound and normalized Dpair are
all internally constructed from original data and CENTRE exclusion alone. -/
theorem nativeLocalRateNormalizationTarget_holds :
    nativeLocalRateNormalizationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) := by
  intro hg hM D F hp hq ha hcut hb hpImage hqImage hcentre
  obtain ⟨phi,hsm,hbounds,hK,hc,hzone⟩ := exists_rate_cutoff D hp hq ha hb hcentre hg
  let C : RateCutoffData (a₁:=a₁) (a₂:=a₂) D hp hq phi := ⟨hsm,hbounds,hK,hc,hzone⟩
  let lam := profile D phi
  let Dp := normalizedStrip D hp hq ha hb hpImage hqImage hcentre hg C
  obtain ⟨B,hB1,hB,_,_⟩ := NativeLocalRateScalar.uniform_bounds (rate_smooth D hg).continuous hsm.continuous hc
    (fun x=>(profile_denominator D C x).1)
  have hls := profile_smooth D C hg
  have hsupp : tsupport (fun x=>lam x-1)⊆tsupport phi := NativeLocalRateScalar.scalar_support_subset
  refine ⟨lam,B,Dp,hls,CancelOriginalMorse.smooth_native hls,
    fun x=>⟨(profile_bounds D C x).1,hB x⟩,?_,?_,hc.of_isClosed_subset (isClosed_tsupport _) hsupp,?_,
    fun _=>rfl,?_,?_,morse_substrip hg hM ha hcut hb Dp⟩
  · intro x hx
    exact profile_selected D C hx
  · intro x hx
    exact profile_ends D C hx
  · intro x hx
    exact otherOpen_interior D (C.zone (hsupp hx)).2
  · intro x
    change mfderiv fiveModel nativeModel (modelChange U).symm x (lam x • D.V x)=
      lam x • mfderiv fiveModel nativeModel (modelChange U).symm x (D.V x)
    exact map_smul _ _ _
  · intro r hr hrold
    exact ⟨rfl,rfl⟩

#print axioms nativeLocalRateNormalizationTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateField
