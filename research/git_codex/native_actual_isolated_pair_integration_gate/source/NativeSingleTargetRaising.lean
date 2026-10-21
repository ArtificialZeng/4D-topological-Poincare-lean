import NativeTranslationIntervalShift
import NativeLoweredStrip

/-! Actual p-only height raising from the raw native basin cutoff fields.
The cutoff itself is the separate Claude supplier. The scalar shift, model
radii, original Morse data, rescaled strip, and actual flow are constructed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.SingleTargetRaising
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open ActualNativeCriticalValueShift CountableMorseSupplier SingleTargetLowering
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- Every actual original critical point belongs to its forward model basin. -/
theorem native_critical_mem_indexZeroBasin
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) : p∈F.indexZeroBasin p hp := by
  refine ⟨0,le_rfl,?_⟩
  rw [F.flow_zero]
  exact image_mono (fun z (hz : morseNorm 5 z<(D.chart p hp).r₀) =>
    hz.trans (D.r₀_lt_rm p hp)) (D.p_mem_smallBall p hp)

/-- For an actual index-zero critical point, any positive smaller model
ball detects the same forward basin. Actual uniform attraction supplies the
entry time; the relative flow law joins the two physical orbit segments. -/
theorem native_indexZeroBasin_eq_smaller_radius
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) (hk : (D.chart p hp).k=0)
    {ρ : ℝ} (hρ : 0<ρ) (hρrm : ρ≤D.rm p hp) :
    F.indexZeroBasin p hp={x | ∃ t : ℝ, 0≤t ∧ F.flow t x∈
      (D.chart p hp).χ '' {z | morseNorm 5 z<ρ}} := by
  ext x
  constructor
  · rintro ⟨t,ht,y,hy,hyx⟩
    obtain ⟨T,hT,hattr⟩ := F.index_zero_uniform_attraction hp hk
      (ModelField.morseNorm_nonneg y) hy hρ
    refine ⟨t+T,add_nonneg ht hT,?_⟩
    have h := hattr y le_rfl T le_rfl
    rw [hyx,F.add] at h
    exact h
  · rintro ⟨t,ht,hmem⟩
    exact ⟨t,ht,image_mono (fun z (hz : morseNorm 5 z<ρ) => hz.trans_le hρrm) hmem⟩

omit [T2Space P] in
private theorem chart_level_of_model_bound
    {D : GradientLikeStrip fiveModel g a b crit} {r : CappedCylinder (U:Set P)} {hr : r∈crit}
    {ρ : ℝ} (hρR : ρ≤(D.chart r hr).R) {y : Fin 5→ℝ} (hy : morseNorm 5 y≤ρ) :
    g ((D.chart r hr).χ y)∈Icc (g r-ρ^2/2) (g r+ρ^2/2) := by
  rw [(D.chart r hr).hnorm y (hy.trans hρR),morseNormalForm_split]
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have hysq := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith [sq_nonneg ‖negPart (D.chart r hr).hk y‖,
    sq_nonneg ‖posPart (D.chart r hr).hk y‖]

omit [T2Space P] in
private theorem deriv_eq_one_of_interval_translation
    {σ : ℝ→ℝ} {lo hi Δ t : ℝ}
    (htr : ∀ s∈Icc lo hi, σ s=s+Δ) (ht : t∈Ioo lo hi) : deriv σ t=1 := by
  have hev : ∀ᶠ s in 𝓝 t, σ s=s+Δ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact htr s (Ioo_subset_Icc_self hs)
  exact (eventually_deriv_eq_one_of_translation hev).self_of_nhds

omit [T2Space P] in
/-- Whole-interval scalar translation and explicit positive chart radii for
p-only raising. Whole actual basin cutoff values imply both raw constness
identities on every selected closed model ball. -/
theorem exists_native_raising_scalar_radii
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {a₁ b₁ a₃ b₃ y₁ : ℝ} (h₃ : a₁<a₃ ∧ b₃<b₁)
    (hsep : ∀ r hr, g r∉Ioo a₁ b₁ →
      g r+(D.chart r hr).R^2/2<a₁ ∨ b₁<g r-(D.chart r hr).R^2/2)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) (hpI : g p∈Ioo a₁ b₁)
    (hy₁ : g p<y₁)
    (hplat : a₃<g p-D.rm p hp^2/2 ∧ y₁+D.rm p hp^2/2<b₃)
    (hr₀ : ∀ r hr, 4*(D.chart r hr).r₀<D.rm r hr)
    {μ : CappedCylinder (U:Set P)→ℝ}
    (hμ1 : ∀ x∈F.indexZeroBasin p hp, μ x=1)
    (hμ0 : ∀ r hr, r≠p → g r∈Ioo a₁ b₁ → ∀ x∈F.indexZeroBasin r hr, μ x=0) :
    ∃ (σ : ℝ→ℝ) (Rn rmn : ∀ r∈crit, ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
      MapsTo σ (Ioo a₁ b₁) (Ioo a₁ b₁) ∧ σ (g p)=y₁ ∧
      (∀ᶠ t in 𝓝 (g p), σ t=t+(y₁-g p)) ∧
      (∀ r hr, 4*(D.chart r hr).r₀<Rn r hr ∧ Rn r hr≤(D.chart r hr).R) ∧
      (∀ r hr, 2*(D.chart r hr).r₀<rmn r hr ∧ rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr) ∧
      (∀ r hr, g r∉Ioo a₁ b₁ → Rn r hr=(D.chart r hr).R ∧ rmn r hr=D.rm r hr) ∧
      D.rm p hp/2≤rmn p hp ∧ rmn p hp=Rn p hp ∧
      (∀ r hr y, morseNorm 5 y≤Rn r hr →
        μ ((D.chart r hr).χ y)*(σ (g ((D.chart r hr).χ y))-g ((D.chart r hr).χ y))=
          μ r*(σ (g r)-g r) ∧
        μ ((D.chart r hr).χ y)*(deriv σ (g ((D.chart r hr).χ y))-1)=0) := by
  obtain ⟨σ,hσ,hσ',_,hσid,hσmaps₃,hσtr⟩ :=
    MonotoneShift.exists_translationShift
      (c₀:=a₃) (c₁:=b₃) (lo:=g p-D.rm p hp^2/2) (hi:=g p+D.rm p hp^2/2)
      (d:=y₁-g p) (lt_min hplat.1 (by linarith [hplat.1]))
      (max_lt (by linarith [hplat.2]) (by linarith [hplat.2]))
      (by linarith [sq_nonneg (D.rm p hp)])
  have hσmaps : MapsTo σ (Ioo a₁ b₁) (Ioo a₁ b₁) := by
    intro t ht
    by_cases ht' : t∈Ioo a₃ b₃
    · exact ⟨h₃.1.trans (hσmaps₃ ht').1,(hσmaps₃ ht').2.trans h₃.2⟩
    · rw [hσid t ht']; exact ht
  have hppos : 0<D.rm p hp^2/2 := by have := D.rm_pos p hp; positivity
  have hpval : g p∈Ioo (g p-D.rm p hp^2/2) (g p+D.rm p hp^2/2) := by
    constructor <;> linarith
  have hσtrans : ∀ᶠ t in 𝓝 (g p), σ t=t+(y₁-g p) := by
    filter_upwards [isOpen_Ioo.mem_nhds hpval] with t ht
    exact hσtr t (Ioo_subset_Icc_self ht)
  have hσp : σ (g p)=y₁ := by rw [hσtrans.self_of_nhds]; ring
  let Rn : ∀ r∈crit, ℝ := fun r hr =>
    if g r∈Ioo a₁ b₁ then (D.rm r hr+4*(D.chart r hr).r₀)/2 else (D.chart r hr).R
  let rmn : ∀ r∈crit, ℝ := fun r hr =>
    if g r∈Ioo a₁ b₁ then (D.rm r hr+4*(D.chart r hr).r₀)/2 else D.rm r hr
  have hRnI : ∀ r hr, g r∈Ioo a₁ b₁ →
      Rn r hr=(D.rm r hr+4*(D.chart r hr).r₀)/2 := fun r hr h => by simp only [Rn,ite_eq_left h]
  have hRnO : ∀ r hr, g r∉Ioo a₁ b₁ → Rn r hr=(D.chart r hr).R :=
    fun r hr h => by simp only [Rn,ite_eq_right h]
  have hrmnI : ∀ r hr, g r∈Ioo a₁ b₁ →
      rmn r hr=(D.rm r hr+4*(D.chart r hr).r₀)/2 := fun r hr h => by simp only [rmn,ite_eq_left h]
  have hrmnO : ∀ r hr, g r∉Ioo a₁ b₁ → rmn r hr=D.rm r hr :=
    fun r hr h => by simp only [rmn,ite_eq_right h]
  have hRn : ∀ r hr, 4*(D.chart r hr).r₀<Rn r hr ∧ Rn r hr≤(D.chart r hr).R := by
    intro r hr
    by_cases hrI : g r∈Ioo a₁ b₁
    · rw [hRnI r hr hrI]
      exact ⟨by linarith [hr₀ r hr],by linarith [hr₀ r hr,(D.hrm r hr).2]⟩
    · rw [hRnO r hr hrI]
      exact ⟨(D.chart r hr).hr₀R,le_rfl⟩
  have hrmn : ∀ r hr, 2*(D.chart r hr).r₀<rmn r hr ∧
      rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr := by
    intro r hr
    by_cases hrI : g r∈Ioo a₁ b₁
    · rw [hrmnI r hr hrI,hRnI r hr hrI]
      exact ⟨by linarith [(D.chart r hr).hr₀,D.rm_pos r hr],by linarith [hr₀ r hr],le_rfl⟩
    · rw [hrmnO r hr hrI,hRnO r hr hrI]
      exact ⟨(D.hrm r hr).1,le_rfl,(D.hrm r hr).2⟩
  refine ⟨σ,Rn,rmn,hσ,hσ',hσid,hσmaps,hσp,hσtrans,hRn,hrmn,
    fun r hr h => ⟨hRnO r hr h,hrmnO r hr h⟩,?_,?_,?_⟩
  · rw [hrmnI p hp hpI]
    linarith [(D.chart p hp).hr₀]
  · rw [hrmnI p hp hpI,hRnI p hp hpI]
  · intro r hr y hy
    by_cases hrI : g r∈Ioo a₁ b₁
    · have hRnlt : Rn r hr<D.rm r hr := by rw [hRnI r hr hrI]; linarith [hr₀ r hr]
      have hymem : (D.chart r hr).χ y∈F.indexZeroBasin r hr := by
        refine ⟨0,le_rfl,?_⟩
        rw [F.flow_zero]
        exact ⟨y,hy.trans_lt hRnlt,rfl⟩
      have hrmem := native_critical_mem_indexZeroBasin F hr
      by_cases hrp : r=p
      · subst r
        have hlev := chart_level_of_model_bound (hRn p hr).2 hy
        have hRn2 : Rn p hr^2<D.rm p hr^2 :=
          pow_lt_pow_left₀ hRnlt (by rw [hRnI p hr hrI]; linarith [(D.chart p hr).hr₀,D.rm_pos p hr]) two_ne_zero
        have hlev' : g ((D.chart p hr).χ y)∈Ioo (g p-D.rm p hr^2/2) (g p+D.rm p hr^2/2) := by
          constructor <;> linarith [hlev.1,hlev.2]
        rw [hμ1 _ hymem,hμ1 _ hrmem,hσtr _ (Ioo_subset_Icc_self hlev'),
          hσtr _ (Ioo_subset_Icc_self hpval),deriv_eq_one_of_interval_translation hσtr hlev']
        constructor <;> ring
      · rw [hμ0 r hr hrp hrI _ hymem,hμ0 r hr hrp hrI _ hrmem]
        simp
    · rw [hRnO r hr hrI] at hy
      have hlev := chart_level_of_model_bound (D:=D) (r:=r) (hr:=hr) le_rfl hy
      have hout : g ((D.chart r hr).χ y)<a₃ ∨ b₃<g ((D.chart r hr).χ y) := by
        rcases hsep r hr hrI with h | h
        · left; linarith [hlev.2,h₃.1]
        · right; linarith [hlev.1,h₃.2]
      have hev : σ =ᶠ[𝓝 (g ((D.chart r hr).χ y))] id := by
        filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds hout] with t ht
        exact hσid t (by
          rcases ht with ht | ht
          · intro h; exact (not_lt_of_ge h.1.le) ht
          · intro h; exact (not_lt_of_ge h.2.le) ht)
      have hd : deriv σ (g ((D.chart r hr).χ y))=1 := by rw [hev.deriv_eq,deriv_id]
      have hsid := hev.self_of_nhds
      have hsrid := hσid (g r) (fun h => hrI ⟨h₃.1.trans h.1,h.2.trans h₃.2⟩)
      simp [hsid,hsrid,hd]

/-- Actual p-only raising from the separate native basin cutoff. The new
function is exactly `Rearrange.rearranged g μ σ`; original Morse data,
compact interior support, the rescaled strip and the actual complete flow
are outputs. The original p basin, and every original p-based good pair,
are preserved by actual attraction and positive time change. -/
theorem exists_native_single_target_raising_of_basin_cutoff
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    {a₁ b₁ a₃ b₃ y₁ : ℝ} (ha₁ : a≤a₁) (hb₁ : b₁≤b) (h₃ : a₁<a₃ ∧ b₃<b₁)
    (hsep : ∀ r hr, g r∉Ioo a₁ b₁ →
      g r+(D.chart r hr).R^2/2<a₁ ∨ b₁<g r-(D.chart r hr).R^2/2)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) (hkp : (D.chart p hp).k=0)
    (hpI : g p∈Ioo a₁ b₁) (hy₁ : g p<y₁)
    (hplat : a₃<g p-D.rm p hp^2/2 ∧ y₁+D.rm p hp^2/2<b₃)
    (hr₀ : ∀ r hr, 4*(D.chart r hr).r₀<D.rm r hr)
    {μ : CappedCylinder (U:Set P)→ℝ}
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₁ b₁))
    (hμ01 : ∀ x, μ x∈Icc 0 1)
    (hμV : ∀ x∈g ⁻¹' Ioo a₁ b₁, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμ1 : ∀ x∈F.indexZeroBasin p hp, μ x=1)
    (hμ0 : ∀ r hr, r≠p → g r∈Ioo a₁ b₁ → ∀ x∈F.indexZeroBasin r hr, μ x=0)
    (hμB : ∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₁ b₁ →
      ∀ᶠ y in 𝓝 x, μ y=0) :
    ∃ (σ : ℝ→ℝ) (D₁ : OriginalMorseData U (Rearrange.rearranged g μ σ) f₀ f₁)
      (K : Set (CappedCylinder (U:Set P)))
      (D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit)
      (F₂ : RelativeGradientFlow D₂),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
      K=tsupport (fun x => Rearrange.rearranged g μ σ x-g x) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a₁ b₁ ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn (Rearrange.rearranged g μ σ) g Kᶜ ∧
      ModifiedWithin g a₁ b₁ (Rearrange.rearranged g μ σ) ∧
      (∀ x, IsCriticalPointAt nativeModel (Rearrange.rearranged g μ σ) x ↔
        IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel (Rearrange.rearranged g μ σ) x=morseIndex nativeModel g x) ∧
      Rearrange.rearranged g μ σ p=y₁ ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠p → Rearrange.rearranged g μ σ x=g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠p → x∉K) ∧
      D₁.neighborhood=D₀.neighborhood ∧
      D₁.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D₁.top_neighborhood=D₀.top_neighborhood\K ∧
      (∀ r hr, (D₂.chart r hr).χ=(D.chart r hr).χ ∧ (D₂.chart r hr).k=(D.chart r hr).k ∧
        (D₂.chart r hr).r₀=(D.chart r hr).r₀ ∧ (D₂.chart r hr).R≤(D.chart r hr).R ∧
        (D₂.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, D₂.rm r hr≤D.rm r hr) ∧
      (∀ r hr, g r∉Ioo a₁ b₁ → D₂.rm r hr=D.rm r hr) ∧
      D.rm p hp/2≤D₂.rm p hp ∧ D₂.rm p hp=(D₂.chart p hp).R ∧
      F₂.indexZeroBasin p hp=F.indexZeroBasin p hp ∧
      (∀ q hq ε, F.nativeGoodPairAt ε p q hp hq → F₂.nativeGoodPairAt ε p q hp hq) ∧
      NativeFlow.TangentToEnds U (toNativeField D₂.V) ∧
      (∀ r hr x, x∈(D₂.chart r hr).χ '' Metric.ball 0 (D₂.chart r hr).R' →
        nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField D₂.V x=toNativeField D.V x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        ∀ t, F₂.flow t x=F.flow t x) := by
  obtain ⟨σ,Rn,rmn,hσ,hσ',hσid,hσmaps,hσp,hσtrans,hRn,hrmn,hRout,hrmp,hpr,hconst⟩ :=
    exists_native_raising_scalar_radii F h₃ hsep hp hpI hy₁ hplat hr₀ hμ1 hμ0
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hμ0local : ∀ r∈crit, r≠p → g r∈Ioo a₁ b₁ → ∀ᶠ x in 𝓝 r, μ x=0 := by
    intro r hr hrp hrI
    filter_upwards [(F.isOpen_indexZeroBasin r hr).mem_nhds (native_critical_mem_indexZeroBasin F hr)] with x hx
    exact hμ0 r hr hrp hrI x hx
  have hμplocal : ∀ᶠ x in 𝓝 p, μ x=1 := by
    filter_upwards [(F.isOpen_indexZeroBasin p hp).mem_nhds (native_critical_mem_indexZeroBasin F hp)] with x hx
    exact hμ1 x hx
  let g₂ := Rearrange.rearranged g μ σ
  have hshape : ∀ x, LocalShiftShape (I:=nativeModel) g g₂ (y₁-g p) x :=
    native_single_target_rearrangement_shape D₀ hcrit ha₁ hb₁ hμ hμ01 hμV hμ0local hμplocal
      hσ hσ' hσid h₃ hσtrans
  have hg₂5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g₂ :=
    Rearrange.contMDiff_rearranged hg5 hμ hσ hσid h₃
  have hg₂n : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g₂ := by
    have heq : g₂ ∘ modelChange U=g₂ := rfl
    simpa only [heq] using hg₂5.comp (modelChange U).contMDiff
  let K := tsupport (fun x => g₂ x-g x)
  obtain ⟨hK,hKsub,hKi,heq⟩ := native_rearrangement_compact_interior_support D₀ hμB hσid h₃
  let D₁ : OriginalMorseData U g₂ f₀ f₁ := originalMorseDataOfLocalShift D₀ hK hKi heq hg₂n hshape
  have hsame : ∀ x, IsCriticalPointAt nativeModel g x → x≠p → g₂ =ᶠ[𝓝 x] g := by
    intro x hc hxp
    by_cases hx : g x∈Ioo a₁ b₁
    · have hxc : x∈crit := (hcrit x).mpr ⟨⟨ha₁.trans_lt hx.1,hx.2.trans_le hb₁⟩,hc⟩
      filter_upwards [hμ0local x hxc hxp hx] with y hy
      simp only [g₂,Rearrange.rearranged_apply,hy,zero_mul,add_zero]
    · exact Rearrange.rearranged_eventuallyEq_of_notMem D₀.smooth.continuous hσid h₃ hx
  have hg₂p : g₂ p=y₁ := by
    simp only [g₂,Rearrange.rearranged_apply,hμplocal.self_of_nhds,one_mul,add_sub_cancel,hσp]
  obtain ⟨D₂,hD₂chart,hD₂rm,⟨φ,hφ,⟨m,M₀,hm,hb⟩,hφV,_,_⟩,hendD₂,htanD₂,hintD₂⟩ :=
    RescaledStrip.exists_native_rescaled_strip_ends hg5 ha₁ (hpI.1.trans hpI.2) hb₁ D μ
      hμ hμ01 hμV σ hσ hσ' hσid h₃ Rn rmn hRn hrmn hconst hμB
  have htan₂ := htanD₂ htan
  obtain ⟨F₂,_,_⟩ := exists_native_lowering_flow_of_scalar F htan₂ hφ hm hb hφV
  have hbasin : F₂.indexZeroBasin p hp=F.indexZeroBasin p hp := by
    have hsmall := native_indexZeroBasin_eq_smaller_radius F hp hkp
      (ρ:=rmn p hp) (by rw [←hD₂rm p hp]; exact D₂.rm_pos p hp) (hrmn p hp).2.1
    rw [hsmall]
    ext x
    simp only [RelativeGradientFlow.indexZeroBasin,mem_ofPred_eq,(hD₂chart p hp).1,hD₂rm p hp]
    exact PositiveTimeChange.exists_native_nonneg_flow_mem_iff F F₂ hφ hm hb hφV x _
  have hgood : ∀ q hq ε, F.nativeGoodPairAt ε p q hp hq → F₂.nativeGoodPairAt ε p q hp hq := by
    intro q hq ε hg
    obtain ⟨hk0,hk,i,hi,hi'⟩ := hg
    refine ⟨(hD₂chart p hp).2.1.trans hk0,(hD₂chart q hq).2.1.trans hk,i,?_,?_⟩
    · rw [native_armPt_eq_ite,(hD₂chart q hq).1,←native_armPt_eq_ite (D.chart q hq) hk,hbasin]
      exact hi
    · rw [native_armPt_eq_ite,(hD₂chart q hq).1,←native_armPt_eq_ite (D.chart q hq) hk,hbasin]
      exact hi'
  have hend : ∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      toNativeField D₂.V x=toNativeField D.V x := by
    intro x hx
    exact congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hendD₂ x hx)
  refine ⟨σ,D₁,K,D₂,F₂,hσ,hσ',hσid,rfl,hK,?_,hKi,heq,
    Rearrange.modifiedWithin_rearranged hμ01 hσid h₃ hσmaps,
    fun x => (hshape x).critical_iff D₀.smooth,fun x hx => (hshape x).index_eq hx,
    hg₂p,fun x hc hxp => (hsame x hc hxp).self_of_nhds,?_,rfl,rfl,rfl,?_,?_,?_,
    by rw [hD₂rm p hp]; exact hrmp,by rw [hD₂rm p hp,(hD₂chart p hp).2.2.2.2]; exact hpr,
    hbasin,hgood,htan₂,hintD₂ hint,hend,?_⟩
  · intro x hx
    have h := hKsub hx
    exact ⟨h₃.1.trans_le h.1,h.2.trans_lt h₃.2⟩
  · intro x hc hxp
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hsame x hc hxp] with y hy
    exact sub_eq_zero.mpr hy
  · intro r hr
    exact ⟨(hD₂chart r hr).1,(hD₂chart r hr).2.1,(hD₂chart r hr).2.2.1,
      by rw [(hD₂chart r hr).2.2.2.2]; exact (hRn r hr).2,(hD₂chart r hr).2.2.2.1⟩
  · intro r hr
    rw [hD₂rm r hr]
    exact (hrmn r hr).2.1
  · intro r hr hrI
    rw [hD₂rm r hr,(hRout r hr hrI).2]
  · intro x hx t
    exact native_flow_eq_on_ends_of_field_eq F F₂ hend hx t

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetRaising
