import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2GroundedChambers5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! One-way thick-wall trapping implies that a connector whose critical
endpoints are in the same primary slab never meets any thick wall.
In an ascending slab the forward trajectory cannot leave the slab;
dually in a descending slab the backward trajectory cannot leave it.
These are pointwise flow facts, stronger than a spread estimate. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

open private w2_weak_upper_barrier_Icc from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D

section Scalar

/-- A negative derivative on a band prevents left-to-right crossing of
its central threshold, on any closed time segment. -/
theorem w2_wall_scalar_stay_lt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
    (ha : g a < L) : ∀ t ∈ Set.Icc a b, g t < L := by
  let f : ℝ → ℝ := fun t => g (a+t)
  have hf : ContinuousOn f (Set.Icc 0 (b-a)) := hg.comp
    (continuous_const.add continuous_id).continuousOn (by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hfd : ∀ t ∈ Set.Ioo 0 (b-a), |f t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt f d t := by
    intro t ht hwall
    obtain ⟨d,hd,hgd⟩ := hneg (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ hwall
    have hh := hgd.comp t ((hasDerivAt_id t).const_add a)
    rw [mul_one] at hh
    exact ⟨d,hd,hh⟩
  have hfa : f 0 < L := by simpa [f] using ha
  intro t ht
  have hh := w2_weak_upper_barrier_Icc (sub_nonneg.mpr hab) hη hf hfd hfa (t-a)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa [f] using hh

/-- A positive derivative on the band prevents right-to-left crossing. -/
theorem w2_wall_scalar_stay_gt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t)
    (ha : L < g a) : ∀ t ∈ Set.Icc a b, L < g t := by
  have hp : ∀ t ∈ Set.Ioo a b, |(-g t) - (-L)| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun u => -g u) d t := by
    intro t ht hw
    have hw' : |g t-L| ≤ η := by
      rw [show -g t-(-L) = -(g t-L) by ring,abs_neg] at hw
      exact hw
    obtain ⟨d,hd,hgd⟩ := hpos t ht hw'
    exact ⟨-d,neg_nonpos.mpr hd,hgd.neg⟩
  exact fun t ht => neg_lt_neg_iff.mp (w2_wall_scalar_stay_lt hab hη hg.neg hp (neg_lt_neg ha) t ht)

/-- Reversing the time segment reverses the crossing obstruction. -/
theorem w2_wall_scalar_backward_lt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t)
    (hb : g b < L) : ∀ t ∈ Set.Icc a b, g t < L := by
  let f : ℝ → ℝ := fun t => g (a+b-t)
  have hf : ContinuousOn f (Set.Icc a b) := hg.comp
    (continuous_const.sub continuous_id).continuousOn (by intro t ht; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have hfd : ∀ t ∈ Set.Ioo a b, |f t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt f d t := by
    intro t ht hwall
    obtain ⟨d,hd,hgd⟩ := hpos (a+b-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ hwall
    have hh := hgd.comp t ((hasDerivAt_id t).const_sub (a+b))
    rw [mul_neg_one] at hh
    exact ⟨-d,neg_nonpos.mpr hd,hh⟩
  have hfa : f a < L := by simpa [f] using hb
  intro t ht
  have hh := w2_wall_scalar_stay_lt hab hη hf hfd hfa (a+b-t)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he : a+b-(a+b-t)=t := by ring
  simpa only [f,he] using hh

/-- Backward crossing criterion on the opposite side. -/
theorem w2_wall_scalar_backward_gt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
    (hb : L < g b) : ∀ t ∈ Set.Icc a b, L < g t := by
  have hp : ∀ t ∈ Set.Ioo a b, |(-g t) - (-L)| ≤ η → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun u => -g u) d t := by
    intro t ht hw
    have hw' : |g t-L| ≤ η := by
      rw [show -g t-(-L) = -(g t-L) by ring,abs_neg] at hw
      exact hw
    obtain ⟨d,hd,hgd⟩ := hneg t ht hw'
    exact ⟨-d,neg_nonneg.mpr hd,hgd.neg⟩
  exact fun t ht => neg_lt_neg_iff.mp (w2_wall_scalar_backward_lt hab hη hg.neg hp (neg_lt_neg hb) t ht)

/-- If endpoints lie strictly outside the left edge of a thick wall,
the whole segment avoids even that edge, not just the central cut.
The extremum argument uses the strict sign at the edge itself. -/
theorem w2_wall_scalar_left_avoids_band {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hsign : (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t) ∨
      (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t))
    (ha : g a < L-η) (hb : g b < L-η) : ∀ t ∈ Set.Icc a b, g t < L-η := by
  have hcenter : ∀ t ∈ Set.Icc a b, g t < L := by
    rcases hsign with hpos | hneg
    · exact w2_wall_scalar_backward_lt hab hη hg (fun t ht hw => by
        obtain ⟨d,hd,hgd⟩ := hpos t ht hw; exact ⟨d,hd.le,hgd⟩) (by linarith)
    · exact w2_wall_scalar_stay_lt hab hη hg (fun t ht hw => by
        obtain ⟨d,hd,hgd⟩ := hneg t ht hw; exact ⟨d,hd.le,hgd⟩) (by linarith)
  intro t ht
  by_contra! hbad
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_isMaxOn ⟨t,ht⟩ hg
  have hs_hi : L-η ≤ g s := hbad.trans (hmax ht)
  have hsa : a < s := lt_of_le_of_ne hs.1 (fun he => by rw [← he] at hs_hi; linarith)
  have hsb : s < b := lt_of_le_of_ne hs.2 (fun he => by rw [he] at hs_hi; linarith)
  have hw : |g s-L| ≤ η := abs_le.mpr ⟨by linarith,by linarith [hcenter s hs]⟩
  have hloc := hmax.isLocalMax (Icc_mem_nhds hsa hsb)
  rcases hsign with hpos | hneg
  · obtain ⟨d,hd,hgd⟩ := hpos s ⟨hsa,hsb⟩ hw
    linarith [hloc.hasDerivAt_eq_zero hgd]
  · obtain ⟨d,hd,hgd⟩ := hneg s ⟨hsa,hsb⟩ hw
    linarith [hloc.hasDerivAt_eq_zero hgd]

/-- Right-side version of the strict thick-wall avoidance theorem. -/
theorem w2_wall_scalar_right_avoids_band {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hsign : (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t) ∨
      (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t))
    (ha : L+η < g a) (hb : L+η < g b) : ∀ t ∈ Set.Icc a b, L+η < g t := by
  have hs : (∀ t ∈ Set.Ioo a b, |(-g t)-(-L)| ≤ η → ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => -g u) d t) ∨
      (∀ t ∈ Set.Ioo a b, |(-g t)-(-L)| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun u => -g u) d t) := by
    rcases hsign with hpos | hneg
    · right
      intro t ht hw
      obtain ⟨d,hd,hgd⟩  := hpos t ht (by
        rw [show -g t-(-L) = -(g t-L) by ring,abs_neg] at hw
        exact hw)
      exact ⟨-d,neg_lt_zero.mpr hd,hgd.neg⟩
    · left
      intro t ht hw
      obtain ⟨d,hd,hgd⟩  := hneg t ht (by
        rw [show -g t-(-L) = -(g t-L) by ring,abs_neg] at hw
        exact hw)
      exact ⟨-d,neg_pos.mpr hd,hgd.neg⟩
  intro t ht
  have hh := w2_wall_scalar_left_avoids_band hab hη hg.neg hs (by linarith : -g a < -L-η)
    (by linarith : -g b < -L-η) t ht
  change -g t < -L-η at hh
  linarith

end Scalar

section Geometry
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- Radius derivative signs along positive-collinear segments, retaining
strictness on the entire wall band. -/
theorem w2_radius_segment_wall_sign
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {a b : ℝ} {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (j : ℕ) :
    let g : ℝ → ℝ := fun t => S.r_sm (γ t).1
    (Even j → ∀ t ∈ Set.Ioo a b, |g t-S.slabCut j| ≤ S.δ_wall j →
        ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t) ∧
    (Odd j → ∀ t ∈ Set.Ioo a b, |g t-S.slabCut j| ≤ S.δ_wall j →
        ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t) := by
  intro g
  constructor
  · rintro ⟨k,hk⟩ t ht hw
    subst j
    obtain ⟨c,hc,hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ S.r_sm_smooth_int ht
    have hpos := hY.1 k (γ t) (by simpa [two_mul] using hw)
    exact ⟨_,mul_pos hc hpos,hd⟩
  · rintro ⟨k,rfl⟩ t ht hw
    obtain ⟨c,hc,hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ S.r_sm_smooth_int ht
    have hneg := hY.2 k (γ t) hw
    exact ⟨_,mul_neg_of_pos_of_neg hc hneg,hd⟩

/-- A forward positive-collinear segment starting in an odd primary
slab stays in that slab. -/
theorem w2_odd_primary_forward_trap
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Odd n) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (ha : γ a ∈ slabO1 S.r_sm S.slabCut n) :
    ∀ t ∈ Set.Icc a b, γ t ∈ slabO1 S.r_sm S.slabCut n := by
  let g : ℝ → ℝ := fun t => S.r_sm (γ t).1
  have hg : ContinuousOn g (Set.Icc a b) := S.r_sm_smooth_int.continuous.comp_continuousOn hγ.1
  rcases hn with ⟨k,rfl⟩
  have ha' : S.slabCut (2*k) < g a ∧ g a < S.slabCut (2*k+1) := ha
  have hlo := w2_wall_scalar_stay_gt hab (S.δ_wall_bounds (2*k)).1 hg (fun t ht hw => by
    obtain ⟨d,hd,hgd⟩ := (w2_radius_segment_wall_sign S Y hY hγ (2*k)).1 ⟨k,by omega⟩ t ht hw
    exact ⟨d,hd.le,hgd⟩) ha'.1
  have hhi := w2_wall_scalar_stay_lt hab (S.δ_wall_bounds (2*k+1)).1 hg (fun t ht hw => by
    obtain ⟨d,hd,hgd⟩ := (w2_radius_segment_wall_sign S Y hY hγ (2*k+1)).2 ⟨k,rfl⟩ t ht hw
    exact ⟨d,hd.le,hgd⟩) ha'.2
  exact fun t ht => ⟨hlo t ht,hhi t ht⟩

/-- Dually, a backward segment starting in an even primary slab stays
in that slab. -/
theorem w2_even_primary_backward_trap
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Even n) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (hb : γ b ∈ slabO1 S.r_sm S.slabCut n) :
    ∀ t ∈ Set.Icc a b, γ t ∈ slabO1 S.r_sm S.slabCut n := by
  let g : ℝ → ℝ := fun t => S.r_sm (γ t).1
  have hg : ContinuousOn g (Set.Icc a b) := S.r_sm_smooth_int.continuous.comp_continuousOn hγ.1
  have hb' : g b < S.slabCut n := slabO1_r_lt n hb
  have hhi := w2_wall_scalar_backward_lt hab (S.δ_wall_bounds n).1 hg (fun t ht hw => by
    obtain ⟨d,hd,hgd⟩ := (w2_radius_segment_wall_sign S Y hY hγ n).1 hn t ht hw
    exact ⟨d,hd.le,hgd⟩) hb'
  cases n with
  | zero => exact hhi
  | succ m =>
    have hm : Odd m := by rcases hn with ⟨k,hk⟩; exact ⟨k-1,by omega⟩
    have hlo := w2_wall_scalar_backward_gt hab (S.δ_wall_bounds m).1 hg (fun t ht hw => by
      obtain ⟨d,hd,hgd⟩ := (w2_radius_segment_wall_sign S Y hY hγ m).2 hm t ht hw
      exact ⟨d,hd.le,hgd⟩) hb.1
    exact fun t ht => ⟨hlo t ht,hhi t ht⟩

/-- A past limit in an odd slab forces every subsequent point of the
positive trajectory to remain in that same primary slab. In particular
a point in the stable axis of a saddle in another slab is impossible. -/
theorem w2_odd_primary_of_backward_limit
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Odd n) {p : CappedInterior U} (hp : p ∈ slabO1 S.r_sm S.slabCut n)
    (γ : ℝ → CappedInterior U) (T : ℝ)
    (hγ : ∀ a ≤ T, IsPosCollinearCurve Y γ a T)
    (hlim : Tendsto γ atBot (𝓝 p)) : γ T ∈ slabO1 S.r_sm S.slabCut n := by
  have ho := isOpen_openWallWindow S.r_sm_continuous S.slabCut (slabLo1 n) n
  obtain ⟨a,ha⟩ := eventually_atBot.mp (hlim.eventually (ho.mem_nhds hp))
  let u := min a T
  have hu := min_le_right a T
  exact w2_odd_primary_forward_trap S Y hY hn hu (hγ u hu) (ha u (min_le_left a T)) T ⟨hu,le_rfl⟩

/-- The dual future-limit criterion in even slabs. -/
theorem w2_even_primary_of_forward_limit
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Even n) {q : CappedInterior U} (hq : q ∈ slabO1 S.r_sm S.slabCut n)
    (γ : ℝ → CappedInterior U) (T : ℝ)
    (hγ : ∀ b ≥ T, IsPosCollinearCurve Y γ T b)
    (hlim : Tendsto γ atTop (𝓝 q)) : γ T ∈ slabO1 S.r_sm S.slabCut n := by
  have ho := isOpen_openWallWindow S.r_sm_continuous S.slabCut (slabLo1 n) n
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hlim.eventually (ho.mem_nhds hq))
  let u := max b T
  have hu := le_max_right b T
  exact w2_even_primary_backward_trap S Y hY hn hu (hγ u hu) (hb u (le_max_left b T)) T ⟨le_rfl,hu⟩

/-- Points in the same primary slab lie on the same side of every cut. -/
theorem w2_primary_same_side
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {m : ℕ} {p q : CappedInterior U}
    (hp : p ∈ slabO1 S.r_sm S.slabCut m) (hq : q ∈ slabO1 S.r_sm S.slabCut m)
    (j : ℕ) : (S.r_sm p.1 < S.slabCut j ∧ S.r_sm q.1 < S.slabCut j) ∨
      (S.slabCut j < S.r_sm p.1 ∧ S.slabCut j < S.r_sm q.1) := by
  by_cases hm : m ≤ j
  · exact Or.inl ⟨(slabO1_r_lt m hp).trans_le (S.slabCut_strictMono.monotone hm),
      (slabO1_r_lt m hq).trans_le (S.slabCut_strictMono.monotone hm)⟩
  · cases m with
    | zero => omega
    | succ k =>
      have hj : j ≤ k := by omega
      exact Or.inr ⟨(S.slabCut_strictMono.monotone hj).trans_lt hp.1,
        (S.slabCut_strictMono.monotone hj).trans_lt hq.1⟩

/-- Actual connectors with both endpoints in the same main slab and
away from the thick walls avoid every thick wall for their full length.
This is support geometry usable for the vector-field part of cancellation. -/
theorem w2_same_primary_segment_avoids_walls
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (ha : γ a ∈ slabO1 S.r_sm S.slabCut m) (hb : γ b ∈ slabO1 S.r_sm S.slabCut m)
    (haW : ∀ j, S.δ_wall j < |S.r_sm (γ a).1-S.slabCut j|)
    (hbW : ∀ j, S.δ_wall j < |S.r_sm (γ b).1-S.slabCut j|) :
    ∀ t ∈ Set.Icc a b, ∀ j, S.δ_wall j < |S.r_sm (γ t).1-S.slabCut j| := by
  let g : ℝ → ℝ := fun t => S.r_sm (γ t).1
  have hg : ContinuousOn g (Set.Icc a b) := S.r_sm_smooth_int.continuous.comp_continuousOn hγ.1
  intro t ht j
  have hs := w2_radius_segment_wall_sign S Y hY hγ j
  have hs' : (∀ u ∈ Set.Ioo a b, |g u-S.slabCut j| ≤ S.δ_wall j → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d u) ∨
      (∀ u ∈ Set.Ioo a b, |g u-S.slabCut j| ≤ S.δ_wall j → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d u) :=
    (Nat.even_or_odd j).imp hs.1 hs.2
  have hη := (S.δ_wall_bounds j).1
  rcases w2_primary_same_side S ha hb j with ⟨hal,hbl⟩ | ⟨har,hbr⟩
  · have h_a := haW j
    have h_b := hbW j
    rw [abs_of_neg (sub_neg.mpr hal)] at h_a
    rw [abs_of_neg (sub_neg.mpr hbl)] at h_b
    have h := w2_wall_scalar_left_avoids_band hab hη hg hs'
      (by change g a < _; linarith) (by change g b < _; linarith) t ht
    change _ < |g t-S.slabCut j|
    rw [abs_of_neg (by linarith : g t-S.slabCut j < 0)]
    linarith
  · have h_a := haW j
    have h_b := hbW j
    rw [abs_of_pos (sub_pos.mpr har)] at h_a
    rw [abs_of_pos (sub_pos.mpr hbr)] at h_b
    have h := w2_wall_scalar_right_avoids_band hab hη hg hs'
      (by change _ < g a; linarith) (by change _ < g b; linarith) t ht
    change _ < |g t-S.slabCut j|
    rw [abs_of_pos (by linarith : 0 < g t-S.slabCut j)]
    linarith

/-- Open wall-free neighborhood of the complete compact connecting
segment, contained in its primary slab. This supplies a genuine open
region for the flow-box and vector-field support construction. -/
theorem w2_same_primary_segment_exists_wall_free_open
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (ha : γ a ∈ slabO1 S.r_sm S.slabCut m) (hb : γ b ∈ slabO1 S.r_sm S.slabCut m)
    (haW : ∀ j, S.δ_wall j < |S.r_sm (γ a).1-S.slabCut j|)
    (hbW : ∀ j, S.δ_wall j < |S.r_sm (γ b).1-S.slabCut j|) :
    ∃ V : Set (CappedInterior U), IsOpen V ∧ V ⊆ slabO1 S.r_sm S.slabCut m ∧
      (∀ t ∈ Set.Icc a b, γ t ∈ V) ∧
      ∀ x ∈ V, ∀ j, S.δ_wall j < |S.r_sm x.1-S.slabCut j| := by
  let V : Set (CappedInterior U) := slabO1 S.r_sm S.slabCut m ∩
    ⋂ j : Fin (m+1), {x | S.δ_wall j.1 < |S.r_sm x.1-S.slabCut j.1|}
  have hV : IsOpen V := (isOpen_openWallWindow S.r_sm_continuous S.slabCut _ _).inter
    (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs))
  have hslab (t : ℝ) (ht : t ∈ Set.Icc a b) : γ t ∈ slabO1 S.r_sm S.slabCut m := by
    rcases Nat.even_or_odd m with hm | hm
    · exact w2_even_primary_backward_trap S Y hY hm hab hγ hb t ht
    · exact w2_odd_primary_forward_trap S Y hY hm hab hγ ha t ht
  have hW := w2_same_primary_segment_avoids_walls S Y hY hab hγ ha hb haW hbW
  refine ⟨V,hV,Set.inter_subset_left,fun t ht =>
    ⟨hslab t ht,Set.mem_iInter.mpr fun j => hW t ht j.1⟩,?_⟩
  intro x hx j
  by_cases hj : j < m+1
  · exact Set.mem_iInter.mp hx.2 ⟨j,hj⟩
  · have hr := slabO1_r_lt m hx.1
    have hs : S.slabCut m + 1/4 ≤ S.slabCut j :=
      (S.slabCut_step m).trans (S.slabCut_strictMono.monotone (by omega))
    rw [abs_of_neg (by linarith : S.r_sm x.1-S.slabCut j < 0)]
    linarith [(S.δ_wall_bounds j).2]

end Geometry

#print axioms w2_odd_primary_forward_trap
#print axioms w2_even_primary_backward_trap
#print axioms w2_odd_primary_of_backward_limit
#print axioms w2_even_primary_of_forward_limit
#print axioms w2_same_primary_segment_avoids_walls
#print axioms w2_same_primary_segment_exists_wall_free_open

end Poincare4DModern.Outer
