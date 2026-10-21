import NativeLoweredGoodPairFromAllPairs
import NativeTranslationIntervalShift

/-! Quantitative scalar and model-radius choices for actual q lowering.
The actual whole-ball cutoff, not a desired strip certificate, is the input.
The explicit radii retain the bounds needed by the next two-point move. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.QuantitativeLowering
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
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
private theorem model_level_bound
    {D : GradientLikeStrip fiveModel g a b crit} {r : CappedCylinder (U:Set P)} {hr : r∈crit}
    {ρ : ℝ} (hρR : ρ≤(D.chart r hr).R) {y : Fin 5→ℝ} (hy : morseNorm 5 y≤ρ) :
    g ((D.chart r hr).χ y)∈Icc (g r-ρ^2/2) (g r+ρ^2/2) := by
  rw [(D.chart r hr).hnorm y (hy.trans hρR),morseNormalForm_split]
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have hysq := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith [sq_nonneg ‖negPart (D.chart r hr).hk y‖,
    sq_nonneg ‖posPart (D.chart r hr).hk y‖]

omit [T2Space P] in
/-- The actual quantitative radius choice uses whole interval translation
at q and the actual whole cutoff balls, retaining Rn=rmn=ρ/2 in the band. -/
theorem exists_native_quantitative_lowering_radii
    {D : GradientLikeStrip fiveModel g a b crit}
    {a₂ b₂ a₃ b₃ ε r' y₂ : ℝ} (hε : 0<ε) (hr'ε : r'^2<ε)
    (hrm : ∀ r hr, 8*ε<D.rm r hr^2)
    (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (hy₂ : a₃+ε<y₂ ∧ y₂<g q) (hq₃ : g q+ε<b₃)
    {μ : CappedCylinder (U:Set P)→ℝ} {ρ : ∀ r∈crit, ℝ}
    (hρ : ∀ r hr, (D.chart r hr).r₀<ρ r hr ∧ ρ r hr≤r' ∧ ρ r hr^2≤2*ε)
    (hμ0 : ∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0)
    (hμ1 : ∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1) :
    ∃ (σ : ℝ→ℝ) (Rn rmn : ∀ r∈crit, ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
      MapsTo σ (Ioo a₂ b₂) (Ioo a₂ b₂) ∧ σ (g q)=y₂ ∧
      (∀ᶠ t in 𝓝 (g q), σ t=t+(y₂-g q)) ∧
      (∀ r hr, 0<Rn r hr ∧ Rn r hr≤(D.chart r hr).R) ∧
      (∀ r hr, 0<rmn r hr ∧ rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr) ∧
      (∀ r hr, g r∈Ioo a₂ b₂ → Rn r hr=ρ r hr/2 ∧ rmn r hr=ρ r hr/2) ∧
      (∀ r hr, g r∉Ioo a₂ b₂ → Rn r hr=(D.chart r hr).R ∧ rmn r hr=D.rm r hr) ∧
      (∀ r hr y, morseNorm 5 y≤Rn r hr →
        μ ((D.chart r hr).χ y)*(σ (g ((D.chart r hr).χ y))-g ((D.chart r hr).χ y))=
          μ r*(σ (g r)-g r) ∧
        μ ((D.chart r hr).χ y)*(deriv σ (g ((D.chart r hr).χ y))-1)=0) := by
  obtain ⟨σ,hσ,hσ',_,hσid,hσmaps₃,hσtr⟩ :=
    MonotoneShift.exists_translationShift (c₀:=a₃) (c₁:=b₃) (lo:=g q-ε) (hi:=g q+ε)
      (d:=y₂-g q) (lt_min (by linarith [hy₂.1,hy₂.2]) (by linarith [hy₂.1]))
      (max_lt hq₃ (by linarith [hy₂.2,hq₃])) (by linarith)
  have hσmaps : MapsTo σ (Ioo a₂ b₂) (Ioo a₂ b₂) := by
    intro t ht
    by_cases ht' : t∈Ioo a₃ b₃
    · exact ⟨h₃.1.trans (hσmaps₃ ht').1,(hσmaps₃ ht').2.trans h₃.2⟩
    · rw [hσid t ht']; exact ht
  have hσtrans : ∀ᶠ t in 𝓝 (g q), σ t=t+(y₂-g q) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show g q∈Ioo (g q-ε) (g q+ε) by constructor <;> linarith)] with t ht
    exact hσtr t (Ioo_subset_Icc_self ht)
  have hσq : σ (g q)=y₂ := by rw [hσtrans.self_of_nhds]; ring
  have hρpos : ∀ r hr, 0<ρ r hr := fun r hr => (D.chart r hr).hr₀.trans (hρ r hr).1
  have hρrm : ∀ r hr, ρ r hr<D.rm r hr := by
    intro r hr
    exact (hρ r hr).2.1.trans_lt (lt_of_pow_lt_pow_left₀ 2 (D.rm_pos r hr).le
      (hr'ε.trans (by linarith [hrm r hr])))
  let Rn : ∀ r∈crit, ℝ := fun r hr => if g r∈Ioo a₂ b₂ then ρ r hr/2 else (D.chart r hr).R
  let rmn : ∀ r∈crit, ℝ := fun r hr => if g r∈Ioo a₂ b₂ then ρ r hr/2 else D.rm r hr
  have hRn : ∀ r hr, 0<Rn r hr ∧ Rn r hr≤(D.chart r hr).R := by
    intro r hr
    by_cases hrI : g r∈Ioo a₂ b₂
    · simp only [Rn,ite_eq_left hrI]
      exact ⟨div_pos (hρpos r hr) (by norm_num),by linarith [hρpos r hr,hρrm r hr,(D.hrm r hr).2]⟩
    · simp only [Rn,ite_eq_right hrI]
      exact ⟨(D.chart r hr).R_pos,le_rfl⟩
  have hrmn : ∀ r hr, 0<rmn r hr ∧ rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr := by
    intro r hr
    by_cases hrI : g r∈Ioo a₂ b₂
    · simp only [rmn,Rn,ite_eq_left hrI]
      exact ⟨div_pos (hρpos r hr) (by norm_num),by linarith [hρpos r hr,hρrm r hr],le_rfl⟩
    · simp only [rmn,Rn,ite_eq_right hrI]
      exact ⟨D.rm_pos r hr,le_rfl,(D.hrm r hr).2⟩
  refine ⟨σ,Rn,rmn,hσ,hσ',hσid,hσmaps,hσq,hσtrans,hRn,hrmn,
    (fun r hr h => by constructor <;> dsimp only [Rn,rmn] <;> rw [ite_eq_left h]),
    (fun r hr h => by constructor <;> dsimp only [Rn,rmn] <;> rw [ite_eq_right h]),?_⟩
  intro r hr y hy
  by_cases hrI : g r∈Ioo a₂ b₂
  · have hyρ : morseNorm 5 y<ρ r hr := by
      simp only [Rn,ite_eq_left hrI] at hy
      linarith [hρpos r hr]
    have hyr : (D.chart r hr).χ y∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr} := ⟨y,hyρ,rfl⟩
    have hrr : r∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr} :=
      (D.chart r hr).p_mem_image_lt (hρpos r hr)
    by_cases hrq : r=q
    · subst r
      have hlev := model_level_bound (hRn q hr).2 hy
      have hRnq : Rn q hr=ρ q hr/2 := by simp only [Rn,ite_eq_left hrI]
      rw [hRnq] at hlev
      have hlev' : g ((D.chart q hr).χ y)∈Ioo (g q-ε) (g q+ε) := by
        constructor <;> nlinarith [hlev.1,hlev.2,(hρ q hr).2.2]
      have hev : ∀ᶠ t in 𝓝 (g ((D.chart q hr).χ y)), σ t=t+(y₂-g q) := by
        filter_upwards [isOpen_Ioo.mem_nhds hlev'] with t ht
        exact hσtr t (Ioo_subset_Icc_self ht)
      have hd := (eventually_deriv_eq_one_of_translation hev).self_of_nhds
      rw [hμ1 _ hyr,hμ1 _ hrr,hσtr _ (Ioo_subset_Icc_self hlev'),hσtrans.self_of_nhds,hd]
      constructor <;> ring
    · rw [hμ0 r hr hrq hrI _ hyr,hμ0 r hr hrq hrI _ hrr]
      simp
  · have hyR : morseNorm 5 y≤(D.chart r hr).R := by simpa only [Rn,ite_eq_right hrI] using hy
    have hlev := model_level_bound (D:=D) (r:=r) (hr:=hr) le_rfl hyR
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
    have hsr := hσid (g r) (fun h => hrI ⟨h₃.1.trans h.1,h.2.trans h₃.2⟩)
    simp [hev.self_of_nhds,hsr,hd]

/-- A positive smaller arm scale with the quantitative room used by the
subsequent p raising and final restricted strip. -/
theorem exists_native_lowering_scale {ε rp rq : ℝ}
    (hε : 0<ε) (hp : 0<rp) (hq : 0<rq) :
    ∃ ε' : ℝ, 0<ε' ∧ ε'≤ε ∧
      128*(6:ℝ)^2*ε'<rp^2 ∧ 32*(6:ℝ)^2*ε'<rq^2 := by
  let ε' : ℝ := min ε (min (rp^2/(256*36)) (rq^2/(64*36)))
  have hpos : 0<ε' := lt_min hε (lt_min (by positivity) (by positivity))
  have hp' : ε'≤rp^2/(256*36) := (min_le_right _ _).trans (min_le_left _ _)
  have hq' : ε'≤rq^2/(64*36) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε',hpos,min_le_left _ _,?_,?_⟩ <;> norm_num at * <;>
    nlinarith [sq_pos_of_pos hp,sq_pos_of_pos hq]

/-- Actual finite shrinking makes every new critical core small relative to
the prescribed model radii and to the already chosen arm scale.  Its support
is controlled by the old closed half balls, including when crit is empty. -/
theorem exists_native_quantitative_shrink
    (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    {ε' : ℝ} (hε' : 0<ε') {Rn rmn : ∀ r∈crit, ℝ}
    (hRn : ∀ r hr, 0<Rn r hr ∧ Rn r hr≤(D.chart r hr).R)
    (hrmn : ∀ r hr, 0<rmn r hr ∧ rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr) :
    ∃ (E : GradientLikeStrip fiveModel g a b crit) (_FE : RelativeGradientFlow E),
      (∀ r hr, (E.chart r hr).χ=(D.chart r hr).χ ∧
        (E.chart r hr).k=(D.chart r hr).k ∧ (E.chart r hr).R=(D.chart r hr).R ∧
        (E.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, E.rm r hr=D.rm r hr) ∧
      (∀ x, (∀ r hr, x∉(D.chart r hr).χ ''
        {y | morseNorm 5 y≤(D.chart r hr).r₀/2}) → E.V x=D.V x) ∧
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField E.V x=toNativeField D.V x) ∧
      (∀ r hr, 48*(E.chart r hr).r₀<Rn r hr) ∧
      (∀ r hr, 96*(E.chart r hr).r₀<rmn r hr) ∧
      (∀ r hr, (E.chart r hr).r₀^2/2<ε') := by
  have key : ∀ S : Finset {r : CappedCylinder (U:Set P) // r∈crit},
      ∃ δ : ℝ, 0<δ ∧ ∀ r∈S, δ≤min (Rn r.1 r.2/64) (rmn r.1 r.2/256) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,fun r hr => (Finset.notMem_empty r hr).elim⟩
    | insert r S hrS ih =>
      obtain ⟨δ,hδ,hδle⟩ := ih
      have hd : 0<min (Rn r.1 r.2/64) (rmn r.1 r.2/256) :=
        lt_min (by have := (hRn r.1 r.2).1; positivity)
          (by have := (hrmn r.1 r.2).1; positivity)
      refine ⟨min δ (min (Rn r.1 r.2/64) (rmn r.1 r.2/256)),lt_min hδ hd,?_⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδle s hs)
  obtain ⟨δ₀,hδ₀,hδ₀le⟩ := key crit.attach
  let δ : ℝ := min δ₀ (min ε' 1)
  have hδ : 0<δ := lt_min hδ₀ (lt_min hε' one_pos)
  have hδ₀' : δ≤δ₀ := min_le_left _ _
  have hδε : δ≤ε' := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδsq : δ^2≤ε' := by nlinarith
  obtain ⟨ρs,E,FE,hρs,_,hρsq,hEchart,hEr0,hEr0sq,hErm,hEV,htanE,_,hend⟩ :=
    NativeFiniteShrinkAll.exists_uniform_shrink_native D hg htan hint (lambda:=δ^2) (by positivity)
  have hρδ : ρs<δ := lt_of_pow_lt_pow_left₀ 2 hδ.le hρsq
  have hδRn : ∀ r hr, δ≤Rn r hr/64 := fun r hr =>
    hδ₀'.trans ((hδ₀le ⟨r,hr⟩ (Finset.mem_attach _ _)).trans (min_le_left _ _))
  have hδrmn : ∀ r hr, δ≤rmn r hr/256 := fun r hr =>
    hδ₀'.trans ((hδ₀le ⟨r,hr⟩ (Finset.mem_attach _ _)).trans (min_le_right _ _))
  refine ⟨E,FE,hEchart,hErm,hEV,htanE,hend,?_,?_,?_⟩
  · intro r hr
    rw [hEr0 r hr]
    linarith [hδRn r hr,(hRn r hr).1]
  · intro r hr
    rw [hEr0 r hr]
    linarith [hδrmn r hr,(hrmn r hr).1]
  · intro r hr
    linarith [hEr0sq r hr]

end Poincare4D.NativeRelativeCriticalSwap.QuantitativeLowering
