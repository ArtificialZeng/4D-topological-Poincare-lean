import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled joining paths from the actual proper end homotopies. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

section PushOffBoundary

variable {P : Type} [MetricSpace P] {U : Set P}

/-- Vertical compression of the capped cylinder. At zero it is the identity;
at positive time the image lies in the genuine open interior. -/
def w2PushOffBoundary (z : unitInterval × CappedCylinder U) : CappedCylinder U :=
  let s := (z.1 : ℝ)
  let t := (z.2.1.2 : ℝ)
  let u := (1 - s) * t + s / 2
  have hs₀ : 0 ≤ s := z.1.2.1
  have hs₁ : s ≤ 1 := z.1.2.2
  have ht₀ : 0 ≤ t := z.2.1.2.2.1
  have ht₁ : t ≤ 1 := z.2.1.2.2.2
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := by
    dsimp [u]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr ht₁)]
  ⟨(z.2.1.1, ⟨u, hu₀, hu₁⟩), by
    by_cases h : s = 0
    · have he : u = t := by simp [u, h]
      exact z.2.2.imp (fun ht => by change u < 1; rw [he]; exact ht) id
    · left
      change u < 1
      dsimp [u]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr ht₁),
        lt_of_le_of_ne hs₀ (Ne.symm h)]⟩

theorem continuous_w2PushOffBoundary :
    Continuous (w2PushOffBoundary (U := U)) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  · apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).div_const 2)

@[simp] theorem w2PushOffBoundary_zero (w : CappedCylinder U) :
    w2PushOffBoundary (0, w) = w := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (0 : ℝ)) * (w.1.2 : ℝ) + 0 / 2 = _
    ring

theorem w2PushOffBoundary_mem_interior (s : unitInterval) (w : CappedCylinder U)
    (h : 0 < (s : ℝ) ∨ w ∈ CappedInterior U) :
    w2PushOffBoundary (s, w) ∈ CappedInterior U := by
  change 0 < (1 - (s : ℝ)) * (w.1.2 : ℝ) + (s : ℝ) / 2 ∧
    (1 - (s : ℝ)) * (w.1.2 : ℝ) + (s : ℝ) / 2 < 1
  have hs₀ := s.2.1
  have hs₁ := s.2.2
  have hw₀ := w.1.2.2.1
  have hw₁ := w.1.2.2.2
  by_cases hzero : (s : ℝ) = 0
  · obtain hw := h.resolve_left (by rw [hzero]; exact lt_irrefl _)
    change 0 < (w.1.2 : ℝ) ∧ (w.1.2 : ℝ) < 1 at hw
    simpa [hzero] using hw
  · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne hs₀ (Ne.symm hzero)
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hw₀],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hw₁)]⟩

/-- If an interior point can be joined in an open set to an end point,
it can be joined to an interior point of any given open neighborhood of that
end point, without leaving the open set or touching either boundary. -/
theorem w2_exists_interior_join
    {O V : Set (CappedCylinder U)} (hO : IsOpen O) (hV : IsOpen V)
    {p : CappedInterior U} {b : CappedCylinder U} (hb : b ∈ V)
    (γ : Path p.1 b) (hγ : ∀ t, γ t ∈ O) :
    ∃ (q : CappedInterior U) (α : Path p q), q.1 ∈ V ∧ ∀ t, (α t).1 ∈ O := by
  let A : Set (unitInterval × unitInterval) :=
    {z | w2PushOffBoundary (z.1, γ z.2) ∈ O ∧ w2PushOffBoundary (z.1, b) ∈ V}
  have hA : IsOpen A :=
    (hO.preimage (continuous_w2PushOffBoundary.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))).inter
      (hV.preimage (continuous_w2PushOffBoundary.comp (continuous_fst.prodMk continuous_const)))
  have hslice : ({0} : Set unitInterval) ×ˢ Set.univ ⊆ A := by
    rintro ⟨s,t⟩ ⟨hs, _⟩
    have hs' : s = 0 := hs
    subst s
    exact ⟨by simpa using hγ t, by simpa using hb⟩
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
  let q : CappedInterior U :=
    ⟨w2PushOffBoundary (s,b), w2PushOffBoundary_mem_interior s b (Or.inl hd₀)⟩
  let p' : CappedInterior U :=
    ⟨w2PushOffBoundary (s,p.1), w2PushOffBoundary_mem_interior s _ (Or.inr p.2)⟩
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
  let A₁ : Path p' q := {
    toFun := fun t => ⟨w2PushOffBoundary (s, γ t),
      w2PushOffBoundary_mem_interior s _ (Or.inl hd₀)⟩
    continuous_toFun := (continuous_w2PushOffBoundary.comp (continuous_const.prodMk γ.continuous)).subtype_mk _
    source' := Subtype.ext (by rw [γ.source])
    target' := Subtype.ext (by rw [γ.target]) }
  refine ⟨q, A₀.trans A₁, (hpair s 1 hs).2, fun t => ?_⟩
  have hA₀ (t : unitInterval) : (A₀ t).1 ∈ O := by
    have h := (hpair (st t) 0 (hst_mem t)).1
    change w2PushOffBoundary (st t, γ 0) ∈ O at h
    rw [γ.source] at h
    exact h
  have hA₁ (t : unitInterval) : (A₁ t).1 ∈ O := (hpair s t hs).1
  rw [Path.trans_apply]
  split_ifs
  · exact hA₀ _
  · exact hA₁ _

end PushOffBoundary

section ProperEndJoiningPaths

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

private abbrev Euc5 := Euc 5

/-- The actual bottom deformation track of a capped point has smooth-radius
spread less than 3/8. This is a bound on the prescribed map, not a new map. -/
theorem w2_bottom_track_radius_bound
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm (D.R₀ (t,w)) - S.r_sm w| < 3 / 8 := by
  have h := S.Wctrl.track_H₀ w (unitInterval.symm t) 0
  change dist (S.Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm t), w)))
    (S.Wctrl.r (D.R₀ (unitInterval.symm 0,w))) < δ (S.Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm t),w))) at h
  rw [unitInterval.symm_symm, unitInterval.symm_zero, D.R₀.apply_one] at h
  change dist (S.Wctrl.r (D.R₀ (t,w))) (S.Wctrl.r w) <
    δ (S.Wctrl.r (D.R₀ (t,w))) at h
  rw [Subtype.dist_eq, Real.dist_eq] at h
  have h' := h.trans_le (hδ _)
  have h1 := S.r_sm_close (D.R₀ (t,w))
  have h2 := S.r_sm_close w
  rw [abs_lt] at h1 h2 h' ⊢
  exact ⟨by linarith, by linarith⟩

/-- The dual top track has the identical radius bound. -/
theorem w2_top_track_radius_bound
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm (D.R₁ (t,w)) - S.r_sm w| < 3 / 8 := by
  have h := S.Wctrl.track_H₁ w (unitInterval.symm t) 0
  change dist (S.Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm t), w)))
    (S.Wctrl.r (D.R₁ (unitInterval.symm 0,w))) < δ (S.Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm t),w))) at h
  rw [unitInterval.symm_symm, unitInterval.symm_zero, D.R₁.apply_one] at h
  change dist (S.Wctrl.r (D.R₁ (t,w))) (S.Wctrl.r w) <
    δ (S.Wctrl.r (D.R₁ (t,w))) at h
  rw [Subtype.dist_eq, Real.dist_eq] at h
  have h' := h.trans_le (hδ _)
  have h1 := S.r_sm_close (D.R₁ (t,w))
  have h2 := S.r_sm_close w
  rw [abs_lt] at h1 h2 h' ⊢
  exact ⟨by linarith, by linarith⟩

/-- Every interior point has a controlled joining path entirely in the interior
to a point below the possible index-zero critical-value band. -/
theorem w2_exists_controlled_join_below_zero
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (p : CappedInterior U) :
    ∃ (q : CappedInterior U) (γ : Path p q),
      S.F_self q.1 < -(1 / 4 : ℝ) ∧
      ∀ t, |S.r_sm (γ t).1 - S.r_sm p.1| < 1 / 2 := by
  let O : Set (CappedCylinder U) := {w | |S.r_sm w - S.r_sm p.1| < 1 / 2}
  let V : Set (CappedCylinder U) := {w | S.F_self w < -(1 / 4 : ℝ)}
  have ho : IsOpen O := isOpen_lt (S.r_sm_continuous.sub continuous_const).abs continuous_const
  have hv : IsOpen V := isOpen_lt S.F_self_continuous continuous_const
  let b := cappedBottom U (D.r₀ p.1)
  have hb : b ∈ V := by change S.F_self b < _; rw [S.F_self_bot]; norm_num
  let γ : Path p.1 b := {
    toFun := fun t => D.R₀ (unitInterval.symm t,p.1)
    continuous_toFun := D.R₀.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
    source' := by rw [unitInterval.symm_zero,D.R₀.apply_one]; rfl
    target' := by rw [unitInterval.symm_one,D.R₀.apply_zero]; rfl }
  exact w2_exists_interior_join ho hv hb γ (fun t => (w2_bottom_track_radius_bound S hδ p.1 _).trans (by norm_num))

/-- Every interior point has a controlled joining path entirely in the interior
to a point above the possible index-five critical-value band. -/
theorem w2_exists_controlled_join_above_five
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (p : CappedInterior U) :
    ∃ (q : CappedInterior U) (γ : Path p q),
      21 / 4 < S.F_self q.1 ∧
      ∀ t, |S.r_sm (γ t).1 - S.r_sm p.1| < 1 / 2 := by
  let O : Set (CappedCylinder U) := {w | |S.r_sm w - S.r_sm p.1| < 1 / 2}
  let V : Set (CappedCylinder U) := {w | 21 / 4 < S.F_self w}
  have ho : IsOpen O := isOpen_lt (S.r_sm_continuous.sub continuous_const).abs continuous_const
  have hv : IsOpen V := isOpen_lt continuous_const S.F_self_continuous
  let b := cappedTop U (D.r₁ p.1)
  have hb : b ∈ V := by change _ < S.F_self b; rw [S.F_self_top]; norm_num
  let γ : Path p.1 b := {
    toFun := fun t => D.R₁ (unitInterval.symm t,p.1)
    continuous_toFun := D.R₁.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
    source' := by rw [unitInterval.symm_zero,D.R₁.apply_one]; rfl
    target' := by rw [unitInterval.symm_one,D.R₁.apply_zero]; rfl }
  exact w2_exists_interior_join ho hv hb γ (fun t => (w2_top_track_radius_bound S hδ p.1 _).trans (by norm_num))

/-- Uniform radial neighborhoods of all critical points form a locally finite
family in the entire capped cylinder, including at its ends. -/
theorem w2_critical_radial_neighborhoods_locallyFinite
    (S : BoundedSpreadMorseStructure5D hU D eU δ) :
    LocallyFinite (fun p : {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w} =>
      {w : CappedCylinder U | |S.r_sm w - S.r_sm p.1.1| < 1 / 2}) := by
  intro w
  let V : Set (CappedCylinder U) := {z | S.r_sm z < S.r_sm w + 1}
  have hV : IsOpen V := isOpen_lt S.r_sm_continuous continuous_const
  refine ⟨V, hV.mem_nhds (by change S.r_sm w < S.r_sm w + 1; linarith), ?_⟩
  have hfin := S.crit_in_sublevel_finite (S.r_sm w + 3 / 2)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro p ⟨z,hz,hzV⟩
  change IsCriticalPt 5 (S.F_self ∘ Subtype.val) p.1 ∧ S.r_sm p.1.1 ≤ S.r_sm w + 3 / 2
  refine ⟨p.2, ?_⟩
  change |S.r_sm z - S.r_sm p.1.1| < 1 / 2 at hz
  change S.r_sm z < S.r_sm w + 1 at hzV
  linarith [(abs_lt.mp hz).1]

#print axioms w2_exists_interior_join
#print axioms w2_bottom_track_radius_bound
#print axioms w2_top_track_radius_bound
#print axioms w2_exists_controlled_join_below_zero
#print axioms w2_exists_controlled_join_above_five
#print axioms w2_critical_radial_neighborhoods_locallyFinite

end ProperEndJoiningPaths
end Poincare4DModern.Outer
