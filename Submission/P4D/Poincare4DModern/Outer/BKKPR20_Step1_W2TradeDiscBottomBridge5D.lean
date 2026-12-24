import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ControlledJoiningPaths5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled connecting paths in the lower sublevel, preserving the
strictly interior endpoints of the two actual descending branches. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

section Interior
variable {P : Type} [MetricSpace P] {U : Set P}

/-- Every capped-cylinder connecting path with interior endpoints and
lying in an open set can be pushed into the interior, fixing both endpoints
and remaining in the open set. -/
theorem w2_exists_interior_path_of_capped_path
    {O : Set (CappedCylinder U)} (hO : IsOpen O)
    {p q : CappedInterior U} (γ : Path p.1 q.1) (hγ : ∀ t, γ t ∈ O) :
    ∃ α : Path p q, ∀ t, (α t).1 ∈ O := by
  let A : Set (unitInterval × unitInterval) :=
    {z | w2PushOffBoundary (z.1, γ z.2) ∈ O}
  have hA : IsOpen A := hO.preimage (continuous_w2PushOffBoundary.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
  have hslice : ({0} : Set unitInterval) ×ˢ Set.univ ⊆ A := by
    rintro ⟨s,t⟩ ⟨hs, _⟩
    have hs' : s = 0 := hs
    subst s
    exact by simpa [A] using hγ t
  obtain ⟨E, _, hE, _, hE₀, hU, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hA hslice
  have h0 : (0 : unitInterval) ∈ E := hE₀ rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hE _ h0
  let d := min (ε / 2) (1 / 2 : ℝ)
  have hd₀ : 0 < d := lt_min (half_pos hε) (by norm_num)
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let s : unitInterval := ⟨d, hd₀.le, hd₁⟩
  have hsmall (v : unitInterval) (hv : (v : ℝ) ≤ d) : v ∈ E := by
    apply hball
    change |(v : ℝ) - 0| < ε
    rw [sub_zero, abs_of_nonneg v.2.1]
    exact hv.trans_lt hdε
  have hs : s ∈ E := hsmall s le_rfl
  have hpair (v t : unitInterval) (hv : v ∈ E) :
      (v, t) ∈ A := hprod ⟨hv, hU (Set.mem_univ t)⟩
  let p' : CappedInterior U :=
    ⟨w2PushOffBoundary (s,p.1), w2PushOffBoundary_mem_interior s _ (Or.inr p.2)⟩
  let q' : CappedInterior U :=
    ⟨w2PushOffBoundary (s,q.1), w2PushOffBoundary_mem_interior s _ (Or.inr q.2)⟩
  let st : unitInterval → unitInterval := fun t =>
    ⟨d * (t : ℝ), mul_nonneg hd₀.le t.2.1,
      by nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr t.2.2)]⟩
  have hst : Continuous st := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hst_mem (t : unitInterval) : st t ∈ E :=
    hsmall _ (by change d * (t : ℝ) ≤ d; nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr t.2.2)])
  have hst₀ : st 0 = 0 := Subtype.ext (by simp [st])
  have hst₁ : st 1 = s := Subtype.ext (by simp [st,s])
  let A₀ : Path p p' := {
    toFun := fun t => ⟨w2PushOffBoundary (st t, p.1),
      w2PushOffBoundary_mem_interior _ _ (Or.inr p.2)⟩
    continuous_toFun := (continuous_w2PushOffBoundary.comp (hst.prodMk continuous_const)).subtype_mk _
    source' := Subtype.ext (by change w2PushOffBoundary (st 0, p.1) = p.1; rw [hst₀, w2PushOffBoundary_zero])
    target' := Subtype.ext (by rw [hst₁]) }
  let A₁ : Path p' q' := {
    toFun := fun t => ⟨w2PushOffBoundary (s, γ t),
      w2PushOffBoundary_mem_interior s _ (Or.inl hd₀)⟩
    continuous_toFun := (continuous_w2PushOffBoundary.comp (continuous_const.prodMk γ.continuous)).subtype_mk _
    source' := Subtype.ext (by rw [γ.source])
    target' := Subtype.ext (by rw [γ.target]) }
  let A₂ : Path q q' := {
    toFun := fun t => ⟨w2PushOffBoundary (st t, q.1),
      w2PushOffBoundary_mem_interior _ _ (Or.inr q.2)⟩
    continuous_toFun := (continuous_w2PushOffBoundary.comp (hst.prodMk continuous_const)).subtype_mk _
    source' := Subtype.ext (by change w2PushOffBoundary (st 0, q.1) = q.1; rw [hst₀, w2PushOffBoundary_zero])
    target' := Subtype.ext (by rw [hst₁]) }
  have hA₀ (t : unitInterval) : (A₀ t).1 ∈ O := by
    have h := hpair (st t) 0 (hst_mem t)
    change w2PushOffBoundary (st t, γ 0) ∈ O at h
    rw [γ.source] at h
    exact h
  have hA₁ (t : unitInterval) : (A₁ t).1 ∈ O := hpair s t hs
  have hA₂ (t : unitInterval) : (A₂ t).1 ∈ O := by
    have h := hpair (st t) 1 (hst_mem t)
    change w2PushOffBoundary (st t, γ 1) ∈ O at h
    rw [γ.target] at h
    exact h
  refine ⟨(A₀.trans A₁).trans A₂.symm,fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]; split_ifs
    · exact hA₀ _
    · exact hA₁ _
  · exact hA₂ _

end Interior

section Trade
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Given actual bottom paths from two interior points, and any bounded
upper connecting path between these points, the end-path control yields
a lower connecting path via the bottom, strictly in the interior. The
height bound is entirely below the prescribed critical height. -/
theorem w2_exists_trade_lower_bridge_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (p q : CappedInterior U) (x y : P)
    (μ : Path p.1 (cappedBottom U x)) (ν : Path q.1 (cappedBottom U y))
    (β : Path p.1 q.1) (r₀ R c : ℝ) (hc : -(1/2:ℝ) < c)
    (hμ : ∀ t, |S.r_sm (μ t)-r₀| ≤ R ∧ S.F_self (μ t) < c)
    (hν : ∀ t, |S.r_sm (ν t)-r₀| ≤ R ∧ S.F_self (ν t) < c)
    (hβ : ∀ t, |S.r_sm (β t)-r₀| ≤ R) :
    ∃ α : Path p q, ∀ t, |S.r_sm (α t).1-r₀| < R+2 ∧ S.F_self (α t).1 < c := by
  let γ := (μ.symm.trans β).trans ν
  have hγ (t : unitInterval) : |S.r_sm (γ t)-r₀| ≤ R := by
    change |S.r_sm (((μ.symm.trans β).trans ν) t)-r₀| ≤ R
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]; split_ifs
      · exact (hμ _).1
      · exact hβ _
    · exact (hν _).1
  obtain ⟨βbot,hβbot⟩ := hEnd.hBot x y (r₀-R) (r₀+R) γ (fun t => by
    change r₀-R ≤ S.r_sm (γ t) ∧ S.r_sm (γ t) ≤ r₀+R
    have hh := abs_le.mp (hγ t)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩)
  let βbot' : Path (cappedBottom U x) (cappedBottom U y) :=
    βbot.map (cappedBottom U).continuous
  let α₀ := (μ.trans βbot').trans ν.symm
  let O : Set (CappedCylinder U) := {z | |S.r_sm z-r₀| < R+2 ∧ S.F_self z < c}
  have hO : IsOpen O := (isOpen_lt (S.r_sm_continuous.sub continuous_const).abs continuous_const).inter
    (isOpen_lt S.F_self_continuous continuous_const)
  have hbotPath (t : unitInterval) : βbot' t ∈ O := by
    change |S.r_sm (cappedBottom U (βbot t))-r₀| < R+2 ∧ S.F_self (cappedBottom U (βbot t)) < c
    have hβ := hβbot t
    change r₀-R-1 ≤ S.r_sm (cappedBottom U (βbot t)) ∧
      S.r_sm (cappedBottom U (βbot t)) ≤ r₀+R+1 at hβ
    refine ⟨abs_lt.mpr ⟨by linarith [hβ.1],by linarith [hβ.2]⟩,?_⟩
    rw [S.F_self_bot]; exact hc
  apply w2_exists_interior_path_of_capped_path hO α₀
  intro t
  change ((μ.trans βbot').trans ν.symm) t ∈ O
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]; split_ifs
    · exact ⟨(hμ _).1.trans_lt (by linarith), (hμ _).2⟩
    · exact hbotPath _
  · exact ⟨(hν _).1.trans_lt (by linarith),(hν _).2⟩

end Trade

#print axioms w2_exists_interior_path_of_capped_path
#print axioms w2_exists_trade_lower_bridge_5d
end Poincare4DModern.Outer
