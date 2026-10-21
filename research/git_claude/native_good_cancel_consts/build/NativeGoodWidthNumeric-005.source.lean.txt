import NativeGoodWidthNumericTarget
import NativeSmallFullCancelConsts
import NativeFullConstsDeltaShrink

/-!
# CL-NATIVE-GOOD-WIDTH-NUMERICS: actual full constants below the Good width ceilings

Phase 1 of the native Good producer. From the SAME raw data and the SAME supplied canonical
`C : CanonicalBufferCone`, and for arbitrary positive ceilings `δ''` and `rCarrier`, we select
a literal `NativeFullCancelConsts C.data C.σ ε` (DS194's actual arbitrary-small producer) and
prove the numeric width facts the reference Good selection needs:

* `K.δ' < δ''`, `K.δ' ≤ rCarrier`;
* `8 K.δ'² ≤ ε` and `K.δ'² ≤ ε/16`;
* the reference G6 bound `K.δ'² ≤ 21(2ε - r_q₀²)(2ν - η)/(384ε)`.

The G6 ceiling is positive by `hchart q` and the literal canonical equalities
`C.nu_eq : ν = upperEps` together with the actual `bufferEta` definition, which gives
`η ≤ (upperEps - r_q₀²/2)/2`. No τ bound beyond `K.hτ1` is used.

Not proved here: the full fourteen-field `NativeGood` (parent target stays OPEN), any sign,
capture, ζmin or escape statement.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.GoodWidthNumeric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

section Numerics
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}

/-- The actual buffer width is at most half of the upper excess, by its literal definition. -/
theorem bufferEta_le_upper (ε : ℝ) :
    bufferEta D hp hq ε ≤ (upperEps D hq ε-(D.chart q hq).r₀^2/2)/2 := by
  have h := min_le_right (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
    (upperEps D hq ε-(D.chart q hq).r₀^2/2)
  unfold bufferEta
  linarith

/-- `2ν - η > 0` for the canonical cone, from `ν = upperEps` and the buffer definition. -/
theorem two_nu_sub_eta_pos [T2Space P] {ε : ℝ} (hε : 0<ε)
    (C : CanonicalBufferCone D F hp hq ε) :
    0<2*C.data.ν-bufferEta D hp hq ε := by
  have hη := bufferEta_le_upper (D := D) (hp := hp) (hq := hq) ε
  have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
  have hr2 : 0 ≤ (D.chart q hq).r₀^2 := sq_nonneg _
  rw [C.nu_eq]
  linarith

/-- The literal reference G6 ceiling is positive. -/
theorem g6_pos [T2Space P] {ε : ℝ} (hε : 0<ε) (hq2 : (D.chart q hq).r₀^2<2*ε)
    (C : CanonicalBufferCone D F hp hq ε) :
    0<21*(2*ε-(D.chart q hq).r₀^2)*(2*C.data.ν-bufferEta D hp hq ε)/(384*ε) := by
  have h1 : 0<2*ε-(D.chart q hq).r₀^2 := by linarith
  have h2 := two_nu_sub_eta_pos hε C
  exact div_pos (mul_pos (mul_pos (by norm_num) h1) h2) (mul_pos (by norm_num) hε)

end Numerics

/-- A positive number strictly below `√c` has square strictly below `c`. -/
theorem sq_lt_of_lt_sqrt {x c : ℝ} (hx : 0<x) (hc : 0<c) (h : x<Real.sqrt c) : x^2<c := by
  have hs : Real.sqrt c^2 = c := Real.sq_sqrt hc.le
  have := mul_lt_mul'' h h hx.le hx.le
  nlinarith

/-- **CL-NATIVE-GOOD-WIDTH-NUMERICS.** Actual full constants on the SAME canonical cone below
arbitrary positive ceilings, with the reference 8-, ε/16- and G6-width bounds. -/
theorem nativeGoodWidthNumericTarget_holds [T2Space P] :
    GoodWidthNumericTargets.nativeGoodWidthNumericTarget
      (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold GoodWidthNumericTargets.nativeGoodWidthNumericTarget
  intro p q D F hg hp hq ε hε hchart hlt C δ'' rC hδ'' hrC
  set G : ℝ := 21*(2*ε-(D.chart q hq).r₀^2)*(2*C.data.ν-bufferEta D hp hq ε)/(384*ε)
    with hGdef
  have hG : 0<G := g6_pos hε (hchart q hq).1 C
  set R : ℝ := min δ'' (min rC (min (Real.sqrt ε/4) (Real.sqrt G))) with hRdef
  have hR : 0<R :=
    lt_min hδ'' (lt_min hrC (lt_min (div_pos (Real.sqrt_pos.2 hε) (by norm_num))
      (Real.sqrt_pos.2 hG)))
  have H := NativeSmallFullCancelConstsTargets.nativeSmallFullCancelConstsTarget_proof
    (P := P) (U := U) (g := g) (a := a) (b := b) (p := p) (q := q)
  obtain ⟨K, hK⟩ := H D F hg hp hq hε hchart hlt C R hR
  have hK1 : K.δ'<δ'' := hK.trans_le (min_le_left _ _)
  have hK2 : K.δ'≤rC := (hK.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hK3 : K.δ'<Real.sqrt ε/4 :=
    hK.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hK4 : K.δ'<Real.sqrt G :=
    hK.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h16 : K.δ'^2<ε/16 := by
    have hs : Real.sqrt ε^2 = ε := Real.sq_sqrt hε.le
    have := mul_lt_mul'' hK3 hK3 K.hδ'.le K.hδ'.le
    nlinarith
  have h6 : K.δ'^2<G := sq_lt_of_lt_sqrt K.hδ' hG hK4
  exact ⟨K, hK1, hK2, by linarith, h16.le, h6.le⟩

#print axioms nativeGoodWidthNumericTarget_holds

/-! ## Final positive-δ shrink and actual carrier inclusion

These helpers feed the later full Good assembly. They use only the literal definitions of the
actual assembled-field parameters `GoodCancelConsts.parameters C K` and the existing
`FullConstsDeltaShrink.shrink` producer. No avoidance, subset, sign or Good certificate is an
input; every inclusion is proved from the literal p/q support regions and the fixed middle
carrier. -/

section Numerics'
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}

/-- The actual buffer width is positive under the raw radius inequalities. -/
theorem bufferEta_pos_of_chart {ε : ℝ}
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) :
    0<bufferEta D hp hq ε := by
  have h1 := (hchart p hp).1
  have h2 := (hchart q hq).1
  have hl : lowerEps D hp ε = ((D.chart p hp).r₀^2/2+ε)/2 := rfl
  have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
  have hA : 0<lowerEps D hp ε-(D.chart p hp).r₀^2/2 := by rw [hl]; linarith
  have hB : 0<upperEps D hq ε-(D.chart q hq).r₀^2/2 := by rw [hu]; linarith
  have hm := lt_min hA hB
  unfold bufferEta
  linarith

end Numerics'

/-- Monotonicity of the literal p support region in `δ`. -/
theorem pSupportRegion_mono {δ δ₁ τ : ℝ} (e₁ : Fin 5→ℝ) (ρB : ℝ) (h0 : 0≤δ) (h : δ≤δ₁) :
    NativeCancelSupportTargets.pSupportRegion δ τ e₁ ρB ⊆
      NativeCancelSupportTargets.pSupportRegion δ₁ τ e₁ ρB := by
  rintro y ⟨h1, h2, h3⟩
  have h4 : δ^2≤δ₁^2 := pow_le_pow_left₀ h0 h 2
  exact ⟨h1, by linarith, by linarith⟩

/-- Monotonicity of the literal q support region in `δ`. -/
theorem qSupportRegion_mono {k : ℕ} (hk : k≤5) (hk1 : k=1) {δ δ₁ τ σ uB : ℝ}
    (h0 : 0≤δ) (h : δ≤δ₁) :
    NativeCancelSupportTargets.qSupportRegion hk hk1 δ τ σ uB ⊆
      NativeCancelSupportTargets.qSupportRegion hk hk1 δ₁ τ σ uB := by
  rintro y ⟨h1, h2, h3⟩
  have h4 : δ^2≤δ₁^2 := pow_le_pow_left₀ h0 h 2
  exact ⟨h1, by linarith, by linarith⟩

/-- The reference G6 arithmetic (CancelGoodExists.G6_arith), re-proved verbatim on reals. -/
theorem g6_arith {ε r₀ ε₂ η δ' τ δ uB νm : ℝ} (hε : 0<ε)
    (hε₂ : ε₂=(r₀^2/2+ε)/2) (hη0 : 0<η) (hη : η≤(2*ε-r₀^2)/8)
    (huB : uB^2=2*ε₂+η/2) (hτ : τ^2≤1/4)
    (hν : νm^2=δ'^2*(2*ε₂+δ'^2)/(2*ε₂-η))
    (hδ'1 : δ'^2≤ε/16)
    (hδ'2 : δ'^2≤21*(2*ε-r₀^2)*(2*ε₂-η)/(384*ε))
    (hδ : 4*δ^2<21*(2*ε-r₀^2)/64) :
    4*δ^2<3*ε-(1+2*τ^2)*uB^2-2*νm^2 := by
  have hr0 : 0≤r₀^2 := sq_nonneg _
  have hpos : 0<2*ε₂-η := by rw [hε₂]; linarith
  have h3 : δ'^2*(2*ε₂+δ'^2)≤δ'^2*(3*ε) :=
    mul_le_mul_of_nonneg_left (by rw [hε₂]; linarith) (sq_nonneg _)
  have h4 : δ'^2*(384*ε)≤21*(2*ε-r₀^2)*(2*ε₂-η) :=
    (le_div_iff₀ (by positivity)).1 hδ'2
  have h1 : νm^2≤21*(2*ε-r₀^2)/128 := by
    rw [hν, div_le_iff₀ hpos]; nlinarith
  have huB0 : 0≤uB^2 := sq_nonneg _
  have h2 : (1+2*τ^2)*uB^2≤(3/2)*uB^2 := by nlinarith
  subst hε₂
  linarith [h1, h2, hδ, hη, huB]

section Shrink
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
  (C : CanonicalBufferCone D F hp hq ε)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)

/-- The middle transverse coordinate ζ is independent of the full constants (literal
definition: `nativeTransverseZeta F hq (g q-ν)`). -/
theorem middle_zeta_indep (K K₁ : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).middle.ζ =
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.ζ := rfl

/-- The middle oriented tube is independent of the full constants (literal definition). -/
theorem middle_orientedTube_indep (K K₁ : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).middle.orientedTube =
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.orientedTube := rfl

/-- The q support radius `uB` is independent of the full constants. -/
theorem uB_indep (K K₁ : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).uB =
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).uB := rfl

/-- The p support radius `ρB` is independent of the full constants. -/
theorem ρB_indep (K K₁ : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).ρB =
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).ρB := rfl

/-- Literal p support of the actual assembled field. -/
theorem pK_eq (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).pK =
      NativeCancelSupportTargets.pSupportRegion K.δ K.τ C.e₁
        (GoodCancelConsts.parameters C K hg hε hchart hlt).ρB := rfl

/-- Literal q support of the actual assembled field. -/
theorem qK_eq (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).qK =
      NativeCancelSupportTargets.qSupportRegion (D.chart q hq).hk C.data.hkq K.δ K.τ C.σ
        (GoodCancelConsts.parameters C K hg hε hchart hlt).uB := rfl

/-- Literal middle carrier: the closed middle flow tube, depending on the constants only
through `δ'`. -/
theorem middle_carrier_eq (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).middle.carrier =
      CancelMiddleTube.closedFlowTube F hq C.data.hkq
        (g p+C.data.γ-bufferEta D hp hq ε/2) (g q-C.data.ν+bufferEta D hp hq ε/2)
        (g q-C.data.ν) K.δ' C.data.ν C.σ := rfl

/-- **Actual carrier inclusion.** Smaller `δ`, with the same `τ` and `δ'`, gives a smaller
actual modification carrier: p/q supports by literal monotonicity, the middle carrier
literally unchanged. -/
theorem carrier_subset_of_le (K K₁ : NativeFullCancelConsts C.data C.σ ε)
    (hδ : K.δ≤K₁.δ) (hτ : K.τ=K₁.τ) (hδ' : K.δ'=K₁.δ') :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).carrier ⊆
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).carrier := by
  have hpK : (GoodCancelConsts.parameters C K hg hε hchart hlt).pK ⊆
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).pK := by
    rw [pK_eq, pK_eq, ρB_indep C hg hε hchart hlt K K₁, hτ]
    exact pSupportRegion_mono _ _ K.hδ.le hδ
  have hqK : (GoodCancelConsts.parameters C K hg hε hchart hlt).qK ⊆
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).qK := by
    rw [qK_eq, qK_eq, uB_indep C hg hε hchart hlt K K₁, hτ]
    exact qSupportRegion_mono _ _ K.hδ.le hδ
  have hM : (GoodCancelConsts.parameters C K hg hε hchart hlt).middle.carrier =
      (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.carrier := by
    rw [middle_carrier_eq, middle_carrier_eq, hδ']
  rintro x ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | hx)
  · exact Or.inl (Or.inl ⟨y, hpK hy, rfl⟩)
  · exact Or.inl (Or.inr ⟨y, hqK hy, rfl⟩)
  · exact Or.inr (hM ▸ hx)

/-- `uB² = 2ν + η/2` for the actual assembled field. -/
theorem uB_sq (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2 =
      2*C.data.ν+bufferEta D hp hq ε/2 := by
  have h : (GoodCancelConsts.parameters C K hg hε hchart hlt).uB =
      Real.sqrt (2*upperEps D hq ε+bufferEta D hp hq ε/2) := rfl
  have hη := bufferEta_pos_of_chart (D := D) (hp := hp) (hq := hq) hchart
  have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
  have hr := sq_nonneg (D.chart q hq).r₀
  rw [h, Real.sq_sqrt (by rw [hu]; linarith), C.nu_eq]

include hε in
/-- The literal `νm` squared. -/
theorem νm_sq (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.νm C K)^2 =
      K.δ'^2*(2*C.data.ν+K.δ'^2)/(2*C.data.ν-bufferEta D hp hq ε) := by
  have hpos := two_nu_sub_eta_pos hε C
  have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
  have hr := sq_nonneg (D.chart q hq).r₀
  have hν : 0<C.data.ν := by rw [C.nu_eq, hu]; linarith
  unfold GoodCancelConsts.νm
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg _)
    (by nlinarith [sq_nonneg K.δ'])) hpos.le)

/-- The literal `νMax` squared. -/
theorem νMax_sq (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.νMax C K hg hε hchart hlt)^2 =
      (GoodCancelConsts.νm C K)^2+
        K.τ^2*(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2+2*K.δ^2 := by
  unfold GoodCancelConsts.νMax
  exact Real.sq_sqrt (by positivity)

theorem νMax_pos (K : NativeFullCancelConsts C.data C.σ ε) :
    0<GoodCancelConsts.νMax C K hg hε hchart hlt := by
  unfold GoodCancelConsts.νMax
  have h1 := pow_pos K.hδ 2
  have h2 := sq_nonneg (GoodCancelConsts.νm C K)
  have h3 := mul_nonneg (sq_nonneg K.τ)
    (sq_nonneg (GoodCancelConsts.parameters C K hg hε hchart hlt).uB)
  exact Real.sqrt_pos.2 (by linarith)

/-- The Good `hδq` field from the numeric width bounds and a numeric δ bound. -/
theorem hδq_of_bounds (K : NativeFullCancelConsts C.data C.σ ε)
    (hδ'16 : K.δ'^2≤ε/16)
    (hG6 : K.δ'^2≤21*(2*ε-(D.chart q hq).r₀^2)*(2*C.data.ν-bufferEta D hp hq ε)/(384*ε))
    (hδ : 4*K.δ^2<21*(2*ε-(D.chart q hq).r₀^2)/64) :
    4*K.δ^2<3*ε-(1+2*K.τ^2)*(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2-
      2*(GoodCancelConsts.νm C K)^2 := by
  have hη0 := bufferEta_pos_of_chart (D := D) (hp := hp) (hq := hq) hchart
  have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
  have hνeq : C.data.ν = ((D.chart q hq).r₀^2/2+ε)/2 := C.nu_eq.trans hu
  have hη : bufferEta D hp hq ε≤(2*ε-(D.chart q hq).r₀^2)/8 := by
    have := bufferEta_le_upper (D := D) (hp := hp) (hq := hq) ε
    rw [hu] at this
    linarith
  exact g6_arith hε hνeq hη0 hη (uB_sq C hg hε hchart hlt K) K.hτ1 (νm_sq C hε K) hδ'16 hG6 hδ

/-- **Final positive-δ shrink.** From the selected width constants `K₁` (numeric bounds), the
actual `mζ` output for `K₁` and the actual whole-carrier escape family for `K₁`, the existing
shrink producer gives final constants with the SAME `δ'`/`τ` and the Good fields `hζmin`
(unrestricted), `hδq`, whole-carrier `harm` and `hδarm`. -/
theorem exists_final_shrink (K₁ : NativeFullCancelConsts C.data C.σ ε)
    (hδ'16 : K₁.δ'^2≤ε/16)
    (hG6 : K₁.δ'^2≤21*(2*ε-(D.chart q hq).r₀^2)*(2*C.data.ν-bufferEta D hp hq ε)/(384*ε))
    {m : ℝ} (hm : 0<m)
    (hζ₁ : ∀ y : Fin 5→ℝ, C.data.ρA≤morseNorm 5 y → morseNorm 5 y≤C.data.ρB →
      K₁.τ^2/4≤CancelModel.axialDefect C.e₁ y →
      (D.chart p hp).χ y∈(GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.orientedTube →
      ‖(GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.ζ ((D.chart p hp).χ y)‖≤K₁.δ' →
      m≤‖(GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.ζ ((D.chart p hp).χ y)‖)
    {ρ₁ T₂ : ℝ} (hρ₁ : 0<ρ₁)
    (harm₁ : ∀ y : Fin 5→ℝ, morseNormalForm (D.chart q hq).hk (g q) y=g q-ε →
      C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y<0 →
      4*(‖negPart (D.chart q hq).hk y‖^2*‖posPart (D.chart q hq).hk y‖^2)≤ρ₁^4 →
      (∀ s∈Icc 0 T₂, F.flow s ((D.chart q hq).χ y)∉
          (GoodCancelConsts.parameters C K₁ hg hε hchart hlt).carrier) ∧
        g (F.flow T₂ ((D.chart q hq).χ y))<a) :
    ∃ K : NativeFullCancelConsts C.data C.σ ε, K.δ'=K₁.δ' ∧ K.τ=K₁.τ ∧ K.δ≤K₁.δ ∧
      (∀ y : Fin 5→ℝ, C.data.ρA≤morseNorm 5 y → morseNorm 5 y≤C.data.ρB →
        K.τ^2/4≤CancelModel.axialDefect C.e₁ y →
        (D.chart p hp).χ y∈(GoodCancelConsts.parameters C K hg hε hchart hlt).middle.orientedTube →
        2*K.δ≤‖(GoodCancelConsts.parameters C K hg hε hchart hlt).middle.ζ ((D.chart p hp).χ y)‖) ∧
      4*K.δ^2<3*ε-(1+2*K.τ^2)*(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2-
        2*(GoodCancelConsts.νm C K)^2 ∧
      (∀ y : Fin 5→ℝ, morseNormalForm (D.chart q hq).hk (g q) y=g q-ε →
        C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y<0 →
        4*(‖negPart (D.chart q hq).hk y‖^2*‖posPart (D.chart q hq).hk y‖^2)≤ρ₁^4 →
        (∀ s∈Icc 0 T₂, F.flow s ((D.chart q hq).χ y)∉
            (GoodCancelConsts.parameters C K hg hε hchart hlt).carrier) ∧
          g (F.flow T₂ ((D.chart q hq).χ y))<a) ∧
      16*K.δ^2*(GoodCancelConsts.νMax C K hg hε hchart hlt)^2≤ρ₁^4 := by
  set νmax := GoodCancelConsts.νMax C K₁ hg hε hchart hlt with hνmaxdef
  have hνmax : 0<νmax := νMax_pos C hg hε hchart hlt K₁
  set R6 : ℝ := 21*(2*ε-(D.chart q hq).r₀^2)/64 with hR6def
  have hR6 : 0<R6 := by
    have : 0<2*ε-(D.chart q hq).r₀^2 := by linarith [(hchart q hq).1]
    positivity
  set δ : ℝ := min (min K₁.δ (m/2)) (min (Real.sqrt R6/4) (ρ₁^2/(4*νmax))) with hδdef
  have hδ0 : 0<δ := lt_min (lt_min K₁.hδ (by linarith))
    (lt_min (div_pos (Real.sqrt_pos.2 hR6) (by norm_num)) (by positivity))
  have hδK : δ≤K₁.δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδm : δ≤m/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδR6 : δ≤Real.sqrt R6/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδρ : δ≤ρ₁^2/(4*νmax) := (min_le_right _ _).trans (min_le_right _ _)
  set K := FullConstsDeltaShrink.shrink K₁ δ hδ0 hδK with hKdef
  have hKδ : K.δ=δ := rfl
  have hKδ' : K.δ'=K₁.δ' := rfl
  have hKτ : K.τ=K₁.τ := rfl
  have hsub := carrier_subset_of_le C hg hε hchart hlt K K₁ (by rw [hKδ]; exact hδK) hKτ hKδ'
  refine ⟨K, hKδ', hKτ, by rw [hKδ]; exact hδK, ?_, ?_, ?_, ?_⟩
  · -- unrestricted ζ lower bound: two cases on `‖ζ‖ ≤ δ'`
    intro y h1 h2 h3 hT
    rw [middle_zeta_indep C hg hε hchart hlt K K₁, hKδ]
    rw [middle_orientedTube_indep C hg hε hchart hlt K K₁] at hT
    by_cases hz : ‖(GoodCancelConsts.parameters C K₁ hg hε hchart hlt).middle.ζ
        ((D.chart p hp).χ y)‖≤K₁.δ'
    · have := hζ₁ y h1 h2 (hKτ ▸ h3) hT hz
      linarith
    · push Not at hz
      have := K₁.hδδ'
      linarith
  · -- G6 numeric field
    have hδ4 : 4*K.δ^2<R6 := by
      rw [hKδ]
      have h1 : δ^2≤(Real.sqrt R6/4)^2 := pow_le_pow_left₀ hδ0.le hδR6 2
      have h2 := Real.sq_sqrt hR6.le
      have h3 : (Real.sqrt R6/4)^2=R6/16 := by rw [div_pow, h2]; ring
      linarith only [h1, h3, hR6]
    exact hδq_of_bounds C hg hε hchart hlt K hδ'16 hG6 hδ4
  · -- whole-carrier harm transported along the actual inclusion
    intro y hnf hu hprod
    obtain ⟨havoid, hf⟩ := harm₁ y hnf hu hprod
    exact ⟨fun s hs hK => havoid s hs (hsub hK), hf⟩
  · -- hδarm
    have hν2 : (GoodCancelConsts.νMax C K hg hε hchart hlt)^2≤νmax^2 := by
      rw [νMax_sq C hg hε hchart hlt K, hνmaxdef, νMax_sq C hg hε hchart hlt K₁]
      have : δ^2≤K₁.δ^2 := pow_le_pow_left₀ hδ0.le hδK 2
      rw [hKδ, hKτ, uB_indep C hg hε hchart hlt K K₁]
      have hνm : GoodCancelConsts.νm C K = GoodCancelConsts.νm C K₁ := rfl
      rw [hνm]
      linarith
    have h1 : δ^2≤(ρ₁^2/(4*νmax))^2 := pow_le_pow_left₀ hδ0.le hδρ 2
    have h2 : (ρ₁^2/(4*νmax))^2*νmax^2=ρ₁^4/16 := by
      field_simp; ring
    have h3 : 16*δ^2*(GoodCancelConsts.νMax C K hg hε hchart hlt)^2≤
        16*((ρ₁^2/(4*νmax))^2*νmax^2) := by
      have := mul_le_mul h1 hν2 (sq_nonneg _) (sq_nonneg _)
      linarith
    rw [h2] at h3
    rw [hKδ]
    linarith

end Shrink

#print axioms carrier_subset_of_le
#print axioms exists_final_shrink

end Poincare4D.NativeRelativeCriticalSwap.GoodWidthNumeric
