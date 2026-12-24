import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscBottomBridge5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2UpperGrounded5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A controlled actual bottom-collar path from sufficiently low height
on each compact radial region. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Uniformly for all points in a compact radial region, a sufficiently
low sublevel can be joined straight down the genuine boundary collar,
without changing the smooth radial control or exceeding a prescribed
height threshold. -/
theorem w2_exists_trade_bottom_collar_paths_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (R c : ℝ) (hc : -(1/2:ℝ) < c) :
    ∃ a : ℝ, -(1/2:ℝ) < a ∧ a < c ∧
      ∀ w : CappedCylinder U, S.r_sm w ≤ R → S.F_self w ≤ a →
        ∃ γ : Path w (cappedBottom U w.1.1),
          ∀ t, S.r_sm (γ t) = S.r_sm w ∧ S.F_self (γ t) < c := by
  let K := S.r_sm ⁻¹' Set.Iic R
  have hK : IsCompact K := S.toBoundedSpread.sublevel_compact R
  let botK : Set (CappedCylinder U) := K ∩ {w | w.1.2 = 0}
  have hbotK : IsCompact botK := hK.inter_right
    (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  let Bbot : Set P := (fun w : CappedCylinder U => w.1.1) '' botK
  have hBbot : IsCompact Bbot := hbotK.image (continuous_fst.comp continuous_subtype_val)
  let V : Set (P × unitInterval) := Subtype.val '' (C.V₀ ∩ {w | S.F_self w < c})
  have hV : IsOpen V := (isOpen_cappedCylinder hU).isOpenMap_subtype_val _
    (C.hV₀_open.inter (isOpen_lt S.F_self_continuous continuous_const))
  have hprod : Bbot ×ˢ ({0} : Set unitInterval) ⊆ V := by
    intro q hq
    obtain ⟨w,hw,heq⟩ := hq.1
    have he : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl hw.2)
    refine ⟨w,⟨C.hM₀_V₀ ⟨w.1.1,he.symm⟩,?_⟩,Prod.ext heq ?_⟩
    · change S.F_self w < c
      rw [he,S.F_self_bot]
      exact hc
    · exact hw.2.trans (Set.mem_singleton_iff.mp hq.2).symm
  obtain ⟨O,J,hO,hJ,hBO,h0J,hOJ⟩ := generalized_tube_lemma hBbot isCompact_singleton hV hprod
  obtain ⟨η,hη,hηJ⟩ := Metric.isOpen_iff.mp hJ 0 (h0J (mem_singleton 0))
  let t₀ : ℝ := min (η/2) (1/2)
  have ht₀ : 0 < t₀ := lt_min (half_pos hη) (by norm_num)
  have htη : t₀ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have ht₁ : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hJstrip (t : unitInterval) (ht : (t:ℝ) ≤ t₀) : t ∈ J := by
    apply hηJ
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |(t:ℝ)-0| < η
    rw [sub_zero,abs_of_nonneg t.2.1]
    exact ht.trans_lt htη
  let O' : Set (CappedCylinder U) :=
    {w | w.1.1 ∈ O ∧ (w.1.2:ℝ) < t₀}
  have hO' : IsOpen O' := (hO.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const)
  have hBotO (w : CappedCylinder U) (hw : w ∈ K) (ht : w.1.2 = 0) : w ∈ O' :=
    ⟨hBO ⟨w,⟨hw,ht⟩,rfl⟩, by rw [show (w.1.2:ℝ)=0 by exact congrArg Subtype.val ht]; exact ht₀⟩
  let Bad := K \ O'
  have hBad : IsCompact Bad := hK.diff hO'
  have hBad_gt (w : CappedCylinder U) (hw : w ∈ Bad) : -(1/2:ℝ) < S.F_self w := by
    have ht : w.1.2 ≠ 0 := fun h => hw.2 (hBotO w hw.1 h)
    by_cases ht1 : w.1.2 = 1
    · have hxU : w.1.1 ∈ U := by
        rcases w.2 with h | h
        · rw [ht1] at h; norm_num at h
        · exact h
      have he : w = cappedTop U ⟨w.1.1,hxU⟩ := Subtype.ext (Prod.ext rfl ht1)
      rw [he,S.F_self_top]; norm_num
    · have h0 : 0 < (w.1.2:ℝ) := lt_of_le_of_ne w.1.2.2.1 (fun h => ht (Subtype.ext h.symm))
      have h1 : (w.1.2:ℝ) < 1 := lt_of_le_of_ne w.1.2.2.2 (fun h => ht1 (Subtype.ext h))
      exact (S.F_self_int_bounds ⟨w,⟨h0,h1⟩⟩).1
  have hηF : ∃ d : ℝ, -(1/2:ℝ) < d ∧ ∀ w ∈ Bad, d ≤ S.F_self w := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨w,hw,hmin⟩ := hBad.exists_isMinOn hn S.F_self_continuous.continuousOn
      exact ⟨S.F_self w,hBad_gt w hw,fun _ hx => hmin hx⟩
    · exact ⟨0,by norm_num,fun w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨d,hd,hdBad⟩ := hηF
  obtain ⟨a,ha,had⟩ := exists_between (lt_min hd hc)
  have hac : a < c := had.trans_le (min_le_right _ _)
  refine ⟨a,ha,hac,?_⟩
  intro w hw hFw
  have hwO : w ∈ O' := by
    by_contra hn
    exact (not_le_of_gt ((had.trans_le (min_le_left _ _)).trans_le (hdBad w ⟨hw,hn⟩))) hFw
  let T : unitInterval → unitInterval := fun s =>
    ⟨(1-(s:ℝ))*(w.1.2:ℝ), mul_nonneg (sub_nonneg.mpr s.2.2) w.1.2.2.1,
      by nlinarith [mul_nonneg s.2.1 w.1.2.2.1,w.1.2.2.2]⟩
  have hTcont : Continuous T := ((continuous_const.sub continuous_subtype_val).mul continuous_const).subtype_mk _
  have hT (s : unitInterval) : (T s:ℝ) ≤ (w.1.2:ℝ) := by
    change (1-(s:ℝ))*(w.1.2:ℝ) ≤ (w.1.2:ℝ)
    nlinarith [mul_nonneg s.2.1 w.1.2.2.1]
  let γ : Path w (cappedBottom U w.1.1) := {
    toFun := fun s => ⟨(w.1.1,T s),Or.inl ((hT s).trans_lt (hwO.2.trans ht₁))⟩
    continuous_toFun := (continuous_const.prodMk hTcont).subtype_mk _
    source' := Subtype.ext (Prod.ext rfl (Subtype.ext (by norm_num [T])))
    target' := Subtype.ext (Prod.ext rfl (Subtype.ext (by norm_num [T,cappedBottom]))) }
  have hγV (s : unitInterval) : γ s ∈ C.V₀ ∩ {w | S.F_self w < c} := by
    have hm : (γ s).1 ∈ O ×ˢ J := ⟨hwO.1,hJstrip (T s) ((hT s).trans hwO.2.le)⟩
    obtain ⟨w',hw',heq⟩ := hOJ hm
    exact (Subtype.ext heq : w' = γ s) ▸ hw'
  refine ⟨γ,fun s => ⟨?_,(hγV s).2⟩⟩
  have hγrad := C.hr_bot_indep (γ s) (hγV s).1
  have hwrad := C.hr_bot_indep w (by simpa only [γ.source] using (hγV 0).1)
  rw [hγrad,hwrad]
  rfl

#print axioms w2_exists_trade_bottom_collar_paths_5d
end Poincare4DModern.Outer
