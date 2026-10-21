import NativeSingleTargetLoweringFromAllPairs
import NativeFiniteShrinkAll

/-! Actual chart radius selection for the later native rescaled strip.
This scope chooses radii and proves the raw model constness conditions;
it does not duplicate the rescaled-strip kernel or the positive-time-change proof.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open ActualNativeCriticalValueShift CountableMorseSupplier
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A true local scalar translation has derivative one throughout a
neighborhood of the translated value. -/
theorem eventually_deriv_eq_one_of_translation {σ : ℝ→ℝ} {v Δ : ℝ}
    (hσ : ∀ᶠ t in 𝓝 v, σ t=t+Δ) : ∀ᶠ t in 𝓝 v, deriv σ t=1 := by
  obtain ⟨N,hNsub,hNo,hvN⟩ := mem_nhds_iff.mp hσ
  filter_upwards [hNo.mem_nhds hvN] with t ht
  have hev : σ =ᶠ[𝓝 t] (fun s => s+Δ) := by
    filter_upwards [hNo.mem_nhds ht] with s hs
    exact hNsub hs
  rw [hev.deriv_eq]
  simp

omit [T2Space P] in
private theorem exists_model_radius_of_eventually
    {D : GradientLikeStrip fiveModel g a b crit}
    {r : CappedCylinder (U:Set P)} (hr : r∈crit)
    {Q : CappedCylinder (U:Set P)→Prop} (hQ : ∀ᶠ x in 𝓝 r, Q x)
    {ν : ℝ} (hν : 0<ν) :
    ∃ Rn : ℝ, 0<Rn ∧ Rn≤ν ∧ Rn≤(D.chart r hr).R ∧ Rn≤D.rm r hr ∧
      ∀ y, morseNorm 5 y≤Rn → Q ((D.chart r hr).χ y) := by
  set d := D.chart r hr
  have h0b : (0 : Fin 5→ℝ)∈Metric.ball 0 d.R' := by
    simpa only [Metric.mem_ball,dist_self] using d.R_pos.trans d.hRR'
  have hχc : ContinuousAt d.χ 0 :=
    d.χ.continuousOn.continuousAt (d.χ.open_source.mem_nhds (d.hball h0b))
  have hpull : ∀ᶠ y in 𝓝 (0 : Fin 5→ℝ), Q (d.χ y) := by
    have ht : Tendsto d.χ (𝓝 (0 : Fin 5→ℝ)) (𝓝 r) := by
      simpa only [d.hχ0] using hχc.tendsto
    exact ht.eventually hQ
  obtain ⟨η,hη,hηQ⟩ := Metric.mem_nhds_iff.mp hpull
  let Rn : ℝ := min ν (min d.R (min (D.rm r hr) (η/2)))
  have hRn : 0<Rn := lt_min hν (lt_min d.R_pos (lt_min (D.rm_pos r hr) (by positivity)))
  have hRnν : Rn≤ν := min_le_left _ _
  have hRnR : Rn≤d.R := (min_le_right _ _).trans (min_le_left _ _)
  have hRnrm : Rn≤D.rm r hr :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRnη : Rn≤η/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Rn,hRn,hRnν,hRnR,hRnrm,fun y hy => hηQ ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_le_of_lt ((morseNorm_piNorm_le y).trans hy) (by linarith)

omit [T2Space P] in
private theorem chart_level_of_le
    {D : GradientLikeStrip fiveModel g a b crit}
    {r : CappedCylinder (U:Set P)} {hr : r∈crit} {y : Fin 5→ℝ}
    (hy : morseNorm 5 y≤(D.chart r hr).R) :
    g ((D.chart r hr).χ y)∈Icc (g r-(D.chart r hr).R^2/2) (g r+(D.chart r hr).R^2/2) := by
  rw [(D.chart r hr).hnorm y hy,morseNormalForm_split]
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have hysq := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith [sq_nonneg ‖negPart (D.chart r hr).hk y‖,
    sq_nonneg ‖posPart (D.chart r hr).hk y‖]

omit [T2Space P] in
/-- Genuine positive model radii satisfying the exact raw constness inputs of
the rescaled-strip kernel. In-band radii are chosen from actual local cutoff
and scalar-translation germs; outside-band R and rm are retained exactly. -/
theorem exists_native_lowering_model_radii
    {D : GradientLikeStrip fiveModel g a b crit} (hg : Continuous g)
    {a₂ b₂ a₃ b₃ ε : ℝ} (hε : 0<ε) (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {μ : CappedCylinder (U:Set P)→ℝ} {ρ : ∀ r∈crit, ℝ}
    (hρ : ∀ r hr, (D.chart r hr).r₀<ρ r hr)
    (hμ0 : ∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0)
    (hμ1 : ∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1)
    {σ : ℝ→ℝ} {Δ : ℝ} (hσid : ∀ t, t∉Ioo a₃ b₃ → σ t=t)
    (hσq : ∀ᶠ t in 𝓝 (g q), σ t=t+Δ) :
    ∃ (Rn rmn : ∀ r∈crit, ℝ),
      (∀ r hr, 0<Rn r hr ∧ Rn r hr≤(D.chart r hr).R) ∧
      (∀ r hr, 0<rmn r hr ∧ rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr) ∧
      (∀ r hr, g r∈Ioo a₂ b₂ → Rn r hr≤ρ r hr/2) ∧
      (∀ r hr, g r∉Ioo a₂ b₂ → Rn r hr=(D.chart r hr).R ∧ rmn r hr=D.rm r hr) ∧
      ∀ r hr y, morseNorm 5 y≤Rn r hr →
        μ ((D.chart r hr).χ y)*(σ (g ((D.chart r hr).χ y))-g ((D.chart r hr).χ y))=
          μ r*(σ (g r)-g r) ∧
        μ ((D.chart r hr).χ y)*(deriv σ (g ((D.chart r hr).χ y))-1)=0 := by
  classical
  let A : CappedCylinder (U:Set P)→ℝ := fun x => μ x*(σ (g x)-g x)
  let B : CappedCylinder (U:Set P)→ℝ := fun x => μ x*(deriv σ (g x)-1)
  have hμq : ∀ᶠ x in 𝓝 q, μ x=1 := by
    filter_upwards [(D.isOpen_smallBall q hq).mem_nhds (D.p_mem_smallBall q hq)] with x hx
    exact hμ1 x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart q hq).r₀) => hz.trans (hρ q hq)) hx)
  have hloc : ∀ r (hr : r∈crit), g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, A x=A r ∧ B x=0 := by
    intro r hr hrI
    by_cases hrq : r=q
    · subst r
      have hAq : A q=Δ := by
        dsimp [A]; rw [hμq.self_of_nhds,hσq.self_of_nhds]; ring
      have hσg := hg.continuousAt.tendsto.eventually hσq
      have hσdg := hg.continuousAt.tendsto.eventually (eventually_deriv_eq_one_of_translation hσq)
      filter_upwards [hμq,hσg,hσdg] with x hmx hsx hdx
      constructor
      · dsimp [A] at hAq ⊢
        rw [hmx,one_mul,hsx]
        linarith
      · dsimp [B]; rw [hdx,sub_self,mul_zero]
    · have hμr : ∀ᶠ x in 𝓝 r, μ x=0 := by
        filter_upwards [(D.isOpen_smallBall r hr).mem_nhds (D.p_mem_smallBall r hr)] with x hx
        exact hμ0 r hr hrq hrI x (image_mono
          (fun z (hz : morseNorm 5 z<(D.chart r hr).r₀) => hz.trans (hρ r hr)) hx)
      filter_upwards [hμr] with x hmx
      simp [A,B,hmx,hμr.self_of_nhds]
  have key : ∀ r hr, ∃ Rn : ℝ, 0<Rn ∧ Rn≤(D.chart r hr).R ∧
      (g r∈Ioo a₂ b₂ → Rn≤ρ r hr/2 ∧ Rn≤D.rm r hr) ∧
      (g r∉Ioo a₂ b₂ → Rn=(D.chart r hr).R) ∧
      ∀ y, morseNorm 5 y≤Rn → A ((D.chart r hr).χ y)=A r ∧ B ((D.chart r hr).χ y)=0 := by
    intro r hr
    by_cases hrI : g r∈Ioo a₂ b₂
    · have hρpos : 0<ρ r hr := (D.chart r hr).hr₀.trans (hρ r hr)
      obtain ⟨Rn,hRn,hRnρ,hRnR,hRnrm,hRQ⟩ :=
        exists_model_radius_of_eventually hr (hloc r hr hrI) (ν:=ρ r hr/2) (by positivity)
      exact ⟨Rn,hRn,hRnR,fun _ => ⟨hRnρ,hRnrm⟩,fun h => (h hrI).elim,hRQ⟩
    · refine ⟨(D.chart r hr).R,(D.chart r hr).R_pos,le_rfl,
        fun h => (hrI h).elim,fun _ => rfl,fun y hy => ?_⟩
      have hlev := chart_level_of_le (D:=D) hy
      have hyI : g ((D.chart r hr).χ y)∉Ioo a₂ b₂ := by
        intro hxI
        rcases hsep r hr hrI with h | h <;> linarith [hlev.1,hlev.2,hxI.1,hxI.2]
      have hyouter := Rearrange.mem_outer_of_notMem h₃ hyI
      have hsid : σ (g ((D.chart r hr).χ y))=g ((D.chart r hr).χ y) :=
        hσid _ (fun h => hyI ⟨h₃.1.trans h.1,h.2.trans h₃.2⟩)
      have hsrid : σ (g r)=g r := hσid _ (fun h => hrI ⟨h₃.1.trans h.1,h.2.trans h₃.2⟩)
      have hev : σ =ᶠ[𝓝 (g ((D.chart r hr).χ y))] id := by
        filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds hyouter] with t ht
        exact hσid t (by
          rcases ht with ht | ht
          · intro h; exact (not_lt_of_ge h.1.le) ht
          · intro h; exact (not_lt_of_ge h.2.le) ht)
      have hd : deriv σ (g ((D.chart r hr).χ y))=1 := by rw [hev.deriv_eq,deriv_id]
      simp [A,B,hsid,hsrid,hd]
  choose Rn hRn0 hRnR hRnsmall hRnold hconst using key
  let rmn : ∀ r∈crit, ℝ := fun r hr => if g r∈Ioo a₂ b₂ then Rn r hr else D.rm r hr
  refine ⟨Rn,rmn,fun r hr => ⟨hRn0 r hr,hRnR r hr⟩,?_,
    fun r hr hrI => (hRnsmall r hr hrI).1,?_,hconst⟩
  · intro r hr
    by_cases hrI : g r∈Ioo a₂ b₂
    · simp only [rmn,ite_eq_left hrI]
      exact ⟨hRn0 r hr,(hRnsmall r hr hrI).2,le_rfl⟩
    · simp only [rmn,ite_eq_right hrI]
      exact ⟨D.rm_pos r hr,le_rfl,by rw [hRnold r hr hrI]; exact (D.hrm r hr).2⟩
  · intro r hr hrI
    exact ⟨hRnold r hr hrI,by simp only [rmn,ite_eq_right hrI]⟩

omit [T2Space P] in
/-- Cutoff invariance survives the actual finite shrink. The field may change
on the original closed half-balls, where the supplied cutoff is genuinely
locally constant; every outside-band half-ball misses the active band. -/
theorem native_cutoff_invariant_of_shrink
    {D E : GradientLikeStrip fiveModel g a b crit}
    (hV : ∀ x, (∀ r hr, x∉(D.chart r hr).χ ''
      {y | morseNorm 5 y≤(D.chart r hr).r₀/2}) → E.V x=D.V x)
    {a₂ b₂ ε : ℝ} (hε : 0<ε)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {μ : CappedCylinder (U:Set P)→ℝ} {ρ : ∀ r∈crit, ℝ}
    (hρ : ∀ r hr, (D.chart r hr).r₀<ρ r hr ∧ ρ r hr≤(D.chart r hr).R')
    (hμV : ∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμ0 : ∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0)
    (hμ1 : ∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1) :
    (∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (E.V x)=0) ∧
    (∀ r∈crit, g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, μ x=μ r) := by
  have hμconst : ∀ r hr, g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr},
        μ x=if r=q then 1 else 0 := by
    intro r hr hrI x hx
    by_cases hrq : r=q
    · subst r
      simpa using hμ1 x hx
    · simpa [hrq] using hμ0 r hr hrq hrI x hx
  have hloc : ∀ r hr, g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr},
        ∀ᶠ y in 𝓝 x, μ y=μ x := by
    intro r hr hrI x hx
    have hO := (D.chart r hr).isOpen_image_of_lt (hρ r hr).2
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [hμconst r hr hrI y hy,hμconst r hr hrI x hx]
  constructor
  · intro x hx
    by_cases hxK : ∃ (r : CappedCylinder (U:Set P)) (hr : r∈crit),
        x∈(D.chart r hr).χ '' {y | morseNorm 5 y≤(D.chart r hr).r₀/2}
    · obtain ⟨r,hr,y,hy,rfl⟩ := hxK
      by_cases hrI : g r∈Ioo a₂ b₂
      · have hyρ : morseNorm 5 y<ρ r hr := by
          change morseNorm 5 y≤(D.chart r hr).r₀/2 at hy
          linarith [(D.chart r hr).hr₀,(hρ r hr).1]
        have hev : μ =ᶠ[𝓝 ((D.chart r hr).χ y)] fun _ => μ ((D.chart r hr).χ y) :=
          hloc r hr hrI _ ⟨y,hyρ,rfl⟩
        rw [hev.mfderiv_eq,mfderiv_const]
        rfl
      · have hlev := chart_level_of_le (D:=D) (show morseNorm 5 y≤(D.chart r hr).R by
          change morseNorm 5 y≤(D.chart r hr).r₀/2 at hy
          linarith [(D.chart r hr).hr₀,D.r₀_lt_R r hr])
        rcases hsep r hr hrI with h | h <;>
          exfalso <;> exact (by
            change g ((D.chart r hr).χ y)∈Ioo a₂ b₂ at hx
            linarith [hlev.1,hlev.2,hx.1,hx.2])
    · rw [hV x (fun r hr hxhalf => hxK ⟨r,hr,hxhalf⟩)]
      exact hμV x hx
  · intro r hr hrI
    exact hloc r hr hrI r ((D.chart r hr).p_mem_image_lt
      ((D.chart r hr).hr₀.trans (hρ r hr).1))

/-- The finite native shrink produces honest new critical radii below every
chosen model radius, an actual relative flow, and physical-end field equality.
No flow comparison or basin preservation is assumed in this preparation. -/
theorem exists_native_lowering_prepared_shrink
    (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    {Rn rmn : ∀ r∈crit, ℝ}
    (hRn : ∀ r hr, 0<Rn r hr ∧ Rn r hr≤(D.chart r hr).R)
    (hrmn : ∀ r hr, 0<rmn r hr ∧ rmn r hr≤D.rm r hr ∧ rmn r hr≤Rn r hr) :
    ∃ (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E),
      (∀ r hr, (E.chart r hr).χ=(D.chart r hr).χ ∧
        (E.chart r hr).k=(D.chart r hr).k ∧ (E.chart r hr).R=(D.chart r hr).R ∧
        (E.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, 4*(E.chart r hr).r₀<Rn r hr ∧ Rn r hr≤(E.chart r hr).R) ∧
      (∀ r hr, 2*(E.chart r hr).r₀<rmn r hr ∧ rmn r hr≤E.rm r hr ∧ rmn r hr≤Rn r hr) ∧
      (∀ r hr, E.rm r hr=D.rm r hr) ∧
      (∀ x, (∀ r hr, x∉(D.chart r hr).χ ''
        {y | morseNorm 5 y≤(D.chart r hr).r₀/2}) → E.V x=D.V x) ∧
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField E.V x=toNativeField D.V x) := by
  have key : ∀ S : Finset {r : CappedCylinder (U:Set P) // r∈crit},
      ∃ δ : ℝ, 0<δ ∧ ∀ r∈S, δ≤min (Rn r.1 r.2/4) (rmn r.1 r.2/2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,fun r hr => (Finset.notMem_empty r hr).elim⟩
    | insert r S hrS ih =>
      obtain ⟨δ,hδ,hδle⟩ := ih
      have hd : 0<min (Rn r.1 r.2/4) (rmn r.1 r.2/2) :=
        lt_min (by have := (hRn r.1 r.2).1; positivity)
          (by have := (hrmn r.1 r.2).1; positivity)
      refine ⟨min δ (min (Rn r.1 r.2/4) (rmn r.1 r.2/2)),lt_min hδ hd,?_⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδle s hs)
  obtain ⟨δ,hδ,hδle⟩ := key crit.attach
  obtain ⟨ρs,E,FE,hρs,_,hρsq,hEchart,hEr0,_,hErm,hEV,htanE,_,hend⟩ :=
    NativeFiniteShrinkAll.exists_uniform_shrink_native D hg htan hint (lambda:=δ^2) (by positivity)
  have hρδ : ρs<δ := lt_of_pow_lt_pow_left₀ 2 hδ.le hρsq
  have hδRn : ∀ r hr, δ≤Rn r hr/4 := fun r hr =>
    (hδle ⟨r,hr⟩ (Finset.mem_attach _ _)).trans (min_le_left _ _)
  have hδrmn : ∀ r hr, δ≤rmn r hr/2 := fun r hr =>
    (hδle ⟨r,hr⟩ (Finset.mem_attach _ _)).trans (min_le_right _ _)
  refine ⟨E,FE,hEchart,?_,?_,hErm,hEV,htanE,hend⟩
  · intro r hr
    rw [hEr0 r hr,(hEchart r hr).2.2.1]
    exact ⟨by linarith [hδRn r hr,(hRn r hr).1],(hRn r hr).2⟩
  · intro r hr
    rw [hEr0 r hr,hErm r hr]
    exact ⟨by linarith [hδrmn r hr,(hrmn r hr).1],(hrmn r hr).2⟩

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
