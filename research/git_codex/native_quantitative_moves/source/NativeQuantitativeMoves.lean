import NativeQuantitativeLowering
import NativeSingleTargetRaisingFromBasin
import NativeMoveValueBands

/-! Actual q lowering followed by p raising on the original native W.
This produces quantitative inputs for the separately owned final restriction. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.QuantitativeMoves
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
/-- The actual two moves, preserving original Morse data and native goodPair,
produce the quantitative height layers and model radii for final restriction.
The positive G, old actual strip/flow, finite value gap, old good pair and
all-pairs geometry are honest inputs. -/
theorem exists_native_quantitative_moves
    [_instT2 : T2Space P]
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (crit:Set (CappedCylinder (U:Set P))))
    (hidx : ∀ r hr s hs, (D.chart r hr).k<(D.chart s hs).k → g r<g s)
    {G ε r' : ℝ} (hG : 0<G) (hε : 0<ε) (hr'ε : r'^2<ε)
    (hRG : ∀ r hr, (D.chart r hr).R^2≤G)
    (hgap : ∀ r∈crit, ∀ s∈crit, g r<g s → g r+16*G<g s)
    (hab : ∀ r∈crit, a+16*G<g r ∧ g r+16*G<b)
    (hrad : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 24*ε<D.rm r hr^2 ∧ (D.chart r hr).r₀<r')
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'})
    {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit)
    (hgood : F.nativeGoodPairAt ε p q hp hq) :
    ∃ (g₂ : CappedCylinder (U:Set P)→ℝ) (Dorig : OriginalMorseData U g₂ f₀ f₁)
      (K : Set (CappedCylinder (U:Set P)))
      (Dfinal : GradientLikeStrip fiveModel g₂ a b crit) (Ffinal : RelativeGradientFlow Dfinal)
      (ε' v₀ : ℝ),
      (∃ μq σq μp σp, g₂=Rearrange.rearranged (Rearrange.rearranged g μq σq) μp σp) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn g₂ g Kᶜ ∧ ModifiedWithin g a b g₂ ∧
      (∀ x, IsCriticalPointAt nativeModel g₂ x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → morseIndex nativeModel g₂ x=morseIndex nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠p → x≠q → g₂ x=g x) ∧
      Dorig.neighborhood=D₀.neighborhood ∧
      Dorig.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      Dorig.top_neighborhood=D₀.top_neighborhood\K ∧
      a+16*G<v₀ ∧ v₀+16*G<b ∧ g₂ p=v₀+4*G ∧ g₂ q=v₀+8*G ∧
      (∀ r hr, (Dfinal.chart r hr).k=0 → r≠p → g₂ r≤v₀) ∧
      (∀ r hr, 1≤(Dfinal.chart r hr).k → r≠q → v₀+16*G<g₂ r) ∧
      (∀ r hr, (Dfinal.chart r hr).χ=(D.chart r hr).χ ∧
        (Dfinal.chart r hr).k=(D.chart r hr).k ∧
        (Dfinal.chart r hr).r₀^2/2<ε' ∧ (Dfinal.chart r hr).R^2≤G ∧
        (Dfinal.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, r=p ∨ r=q → 48*(Dfinal.chart r hr).r₀<(Dfinal.chart r hr).R ∧
        1152*ε'<(Dfinal.chart r hr).R^2 ∧ (Dfinal.chart r hr).R/2≤Dfinal.rm r hr) ∧
      0<ε' ∧ ε'≤ε ∧ 24*ε<G ∧ Ffinal.nativeGoodPairAt ε' p q hp hq ∧
      (∀ x, x∈crit ↔ g₂ x∈Ioo a b ∧ IsCriticalPointAt nativeModel g₂ x) ∧
      NativeFlow.TangentToEnds U (toNativeField Dfinal.V) ∧
      (∀ r hr x, x∈(Dfinal.chart r hr).χ '' Metric.ball 0 (Dfinal.chart r hr).R' →
        nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField Dfinal.V x=toNativeField D.V x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        ∀ t, Ffinal.flow t x=F.flow t x) := by
  have hkp := hgood.1
  have hkq := hgood.2.1
  have hpq : p≠q := by intro h; subst q; omega
  have hεG : 24*ε<G := (hrad p hp).2.1.trans_le
    ((pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2).trans (hRG p hp))
  obtain ⟨v₀,u₁,w₂,hv₀,hav₀,hv₀u,hu₁,hv₀u₁,hu₁q,hw₂a,hw₂b,hw₂b'⟩ :=
    MoveValueBands.exists_native_value_levels D hidx hG hgap hab hp hq hkp hkq
  obtain ⟨ha₂,hb₂,h₃,hidx1,hsep,hqI,hy₂,hq₃,hc,hcr⟩ :=
    MoveValueBands.native_lowering_band D hG hε hεG hRG hav₀ hw₂b' hv₀ hv₀u hw₂a hw₂b hq hkq
  obtain ⟨μq,σq,Dqorig,Kq,Dq,Fq,ε',hσq,hσq',hσqid,hKqdef,hKq,hKqsub,hKqi,heqq,hmodq,
      hcritq,hidxq,hvalq,hvalqother,houtq,hNq,hBq,hTq,hDqc,hDqrm,hDqout,hDqRq,hDqr0,
      hε',hε'ε,hε'p,hε'q,hgoodq,hcritqwin,hidxorderq,htanq,hintq,hendq,hflowq⟩ :=
    QuantitativeLowering.exists_native_quantitative_lowering_of_allPairs D₀ F hcrit htan hint hinj
      hε hr'ε hrad horbit hq hp hgood hidx ha₂ hb₂ h₃ hidx1 hsep hqI hy₂ hq₃ hc hcr
  let g₁ := Rearrange.rearranged g μq σq
  have hDqk : ∀ r hr, (Dq.chart r hr).k=(D.chart r hr).k := fun r hr => (hDqc r hr).2.1
  have hDqRG : ∀ r hr, (Dq.chart r hr).R^2≤G := fun r hr =>
    (pow_le_pow_left₀ (Dq.chart r hr).R_pos.le (hDqc r hr).2.2.1 2).trans (hRG r hr)
  have hneq : ∀ r hr, (D.chart r hr).k=0 → r≠q := by
    intro r hr hk h
    subst r
    omega
  have hg₁lo : ∀ r hr, (Dq.chart r hr).k=0 → a+16*G<g₁ r ∧ g₁ r≤v₀ := by
    intro r hr hk
    have hk0 : (D.chart r hr).k=0 := (hDqk r hr).symm.trans hk
    rw [show g₁ r=g r from hvalqother r ((hcrit r).mp hr).2 (hneq r hr hk0)]
    exact ⟨(hab r hr).1,hv₀ r hr hk0⟩
  have hg₁hi : ∀ r hr, 1≤(Dq.chart r hr).k → v₀+8*G≤g₁ r := by
    intro r hr hk
    by_cases hrq : r=q
    · subst r
      exact hvalq.ge
    · rw [show g₁ r=g r from hvalqother r ((hcrit r).mp hr).2 hrq]
      have hk1 : 1≤(D.chart r hr).k := by simpa only [hDqk r hr] using hk
      linarith [hv₀u r hr hk1]
  have hv₀b : v₀+16*G<b := by linarith [hv₀u q hq (by omega),(hab q hq).2]
  obtain ⟨ha₁,hb₁,h₃p,hidx0,hsepp,hpI,hy₁,hplat⟩ :=
    MoveValueBands.native_post_lowering_zero_band Dq hG hv₀b hDqRG hg₁lo hg₁hi hp
      ((hDqk p hp).trans hkp)
  obtain ⟨μp,σp,Dporig,Kp,Dfinal,Ffinal,hσp,hσp',hσpid,hKpdef,hKp,hKpsub,hKpi,heqp,hmodp,
      hcritp,hidxp,hvalp,hvalpother,houtp,hNp,hBp,hTp,hDfc,hDfrm,hDfrmO,hprmhalf,hprmR,
      hbasin,hgoodtransport,htanf,hintf,hendp,hflowp⟩ :=
    SingleTargetRaising.exists_native_single_target_raising Dqorig Fq hcritqwin htanq hintq
      ha₁ hb₁ h₃p hsepp hp ((hDqk p hp).trans hkp) hpI hy₁ hplat
      (fun r hr => by linarith [(hDqr0 r hr).2.1,(Dq.chart r hr).hr₀]) hidx0
  let g₂ := Rearrange.rearranged g₁ μp σp
  let K := Kq∪Kp
  have hmodq' : ModifiedWithin g a b g₁ := hmodq.mono ha₂ hb₂
  have hmodp' : ModifiedWithin g₁ a b g₂ := hmodp.mono ha₁ hb₁
  have hmod : ModifiedWithin g a b g₂ := hmodq'.trans hmodp'
  have hcritical : ∀ x, IsCriticalPointAt nativeModel g₂ x ↔ IsCriticalPointAt nativeModel g x :=
    fun x => (hcritp x).trans (hcritq x)
  have hindices : ∀ x, IsCriticalPointAt nativeModel g x → morseIndex nativeModel g₂ x=morseIndex nativeModel g x := by
    intro x hx
    exact (hidxp x ((hcritq x).2 hx)).trans (hidxq x hx)
  have hother : ∀ x, IsCriticalPointAt nativeModel g x → x≠p → x≠q → g₂ x=g x := by
    intro x hx hxp hxq
    exact (hvalpother x ((hcritq x).2 hx) hxp).trans (hvalqother x hx hxq)
  have hDfk : ∀ r hr, (Dfinal.chart r hr).k=(D.chart r hr).k :=
    fun r hr => (hDfc r hr).2.1.trans (hDqk r hr)
  have hpO : g p∉Ioo (v₀+G) (w₂-G) := by
    intro h
    have hk1 := hidx1 p hp h
    omega
  have hrmp : Dq.rm p hp=D.rm p hp := (hDqout p hp hpO).2
  have hqO : g₁ q∉Ioo (a+G) (v₀+6*G) := by
    rw [show g₁ q=v₀+8*G from hvalq]
    intro h
    linarith [h.2]
  have hrmq : Dfinal.rm q hq=Dq.rm q hq := hDfrmO q hq hqO
  have hRmp : Dq.rm p hp/2≤(Dfinal.chart p hp).R := by
    rw [←hprmR]
    exact hprmhalf
  have hRmq : Dq.rm q hq≤(Dfinal.chart q hq).R := by
    rw [←hrmq]
    exact (Dfinal.hrm q hq).2
  have hvalfq : g₂ q=v₀+8*G := (hvalpother q ((hcritq q).2 ((hcrit q).mp hq).2) hpq.symm).trans hvalq
  have hnewcrit := native_criticalSet_iff_of_modifiedWithin hcrit hmod hcritical
  refine ⟨g₂,Dporig,K,Dfinal,Ffinal,ε',v₀,⟨μq,σq,μp,σp,rfl⟩,hKq.union hKp,?_,?_,?_,hmod,
    hcritical,hindices,hother,?_,?_,?_,hav₀,hv₀b,hvalp,hvalfq,?_,?_,?_,?_,
    hε',hε'ε,hεG,hgoodtransport q hq ε' hgoodq,hnewcrit,htanf,hintf,?_,?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨ha₂.trans_lt (hKqsub hx).1,(hKqsub hx).2.trans_le hb₂⟩
    · have hx1 : g₁ x∈Ioo a b := ⟨ha₁.trans_lt (hKpsub hx).1,(hKpsub hx).2.trans_le hb₁⟩
      exact (Set.ext_iff.1 hmodq'.preimage_Ioo x).mp hx1
  · intro x hx
    rcases hx with hx | hx
    · exact hKqi x hx
    · exact hKpi x hx
  · intro x hx
    have hn : x∉Kq ∧ x∉Kp := ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
    exact (heqp hn.2).trans (heqq hn.1)
  · exact hNp.trans hNq
  · rw [hBp,hBq,Set.sdiff_sdiff]
  · rw [hTp,hTq,Set.sdiff_sdiff]
  · intro r hr hk hrp
    have hk0 : (D.chart r hr).k=0 := (hDfk r hr).symm.trans hk
    rw [hother r ((hcrit r).mp hr).2 hrp (hneq r hr hk0)]
    exact hv₀ r hr hk0
  · intro r hr hk hrq
    have hk1 : 1≤(D.chart r hr).k := by simpa only [hDfk r hr] using hk
    have hrp : r≠p := by intro h; subst r; omega
    rw [hother r ((hcrit r).mp hr).2 hrp hrq]
    exact hv₀u r hr hk1
  · intro r hr
    refine ⟨(hDfc r hr).1.trans (hDqc r hr).1,hDfk r hr,?_,?_,
      (hDfc r hr).2.2.2.2.trans (hDqc r hr).2.2.2⟩
    · rw [(hDfc r hr).2.2.1]
      exact (hDqr0 r hr).1
    · exact (pow_le_pow_left₀ (Dfinal.chart r hr).R_pos.le (hDfc r hr).2.2.2.1 2).trans (hDqRG r hr)
  · intro r hr hrpq
    rcases hrpq with rfl | rfl
    · refine ⟨?_,?_,?_⟩
      · rw [(hDfc r hr).2.2.1]
        linarith [(hDqr0 r hr).2.1]
      · have hhalf : (Dq.rm r hr/2)^2≤(Dfinal.chart r hr).R^2 :=
          pow_le_pow_left₀ (by have := Dq.rm_pos r hr; positivity) hRmp 2
        rw [hrmp] at hhalf
        norm_num at hε'p
        nlinarith
      · rw [hprmR]
        linarith [(Dfinal.chart r hr).R_pos]
    · refine ⟨?_,?_,?_⟩
      · rw [(hDfc r hr).2.2.1]
        linarith [(hDqr0 r hr).2.1,(Dq.chart r hr).hr₀]
      · have hsq := pow_le_pow_left₀ (Dq.rm_pos r hr).le hRmq 2
        norm_num at hε'q
        linarith
      · have hRR : (Dfinal.chart r hr).R≤Dfinal.rm r hr := by
          rw [hrmq,←hDqRq]
          exact (hDfc r hr).2.2.2.1
        linarith [(Dfinal.chart r hr).R_pos]
  · intro x hx
    exact (hendp x hx).trans (hendq x hx)
  · intro x hx t
    exact (hflowp x hx t).trans (hflowq x hx t)

end Poincare4D.NativeRelativeCriticalSwap.QuantitativeMoves
