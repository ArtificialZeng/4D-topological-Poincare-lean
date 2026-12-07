-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05A_InteriorAssembly.lean (sha256 7042fc71463aa81989375b237a89cf77ed63547200ad0189873c4e1cc7d5bc14), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D

/-!
# Swarm trade: assembly of a collar-preserving interior edit

The following packaging lemma converts a pure, exactly leveled interior
Morse pair into the required capped-cylinder data, without changing the
proper control witness or its smooth radius. Its hypotheses are on the
actual interior pair, not a new acceptance obligation.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- Extend an actual interior trade across the untouched vertical collars.
The index certificate takes the form of genuine Morse charts at the
surviving critical points. -/
theorem w2_swarm_assemble_interior_trade_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S) (hVert : W2CollarVertical5D C)
    (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U))
    (R : ℝ) (hR : 0 ≤ R)
    (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsMorse 5 f)
    (hfb : ∀ x, -(1 / 2 : ℝ) < f x ∧ f x < 11 / 2)
    (hXnn : ∀ x, 0 ≤ X.lieDeriv f x)
    (hXpos : ∀ x, 0 < X.lieDeriv f x ↔ ¬ IsCriticalPt 5 f x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve X γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ R)
    (hends : ∀ x : CappedInterior U, S.F_self x.1 < 0 ∨ 5 < S.F_self x.1 →
      f x = S.F_self x.1 ∧ X.toFun x = S.X_self.toFun x)
    (hcharts : ∀ p : CappedInterior U, IsCriticalPt 5 f p →
      ∃ (k : ℕ) (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        (k = 2 ∨ k = 3) ∧ f p = (k : ℝ) ∧ p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ.symm φ.target ∧
        (∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k 5 y)) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ)
      (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C' := by
  classical
  let F : CappedCylinder U → ℝ := fun x =>
    if h : x ∈ CappedInterior U then f ⟨x, h⟩ else S.F_self x
  have hFi (x : CappedInterior U) : F x.1 = f x := by simp [F, x.2]
  have hFcomp : F ∘ (Subtype.val : CappedInterior U → CappedCylinder U) = f := funext hFi
  have hFends (x : CappedCylinder U) (hx : S.F_self x < 0 ∨ 5 < S.F_self x) :
      F x = S.F_self x := by
    by_cases hi : x ∈ CappedInterior U
    · exact (hFi ⟨x, hi⟩).trans (hends ⟨x, hi⟩ hx).1
    · simp [F, hi]
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ CappedInterior U
    · have hval := (isOpen_cappedInterior U).isOpenEmbedding_subtypeVal
      exact (hval.continuousAt_iff.mp (show ContinuousAt (F ∘ Subtype.val) (⟨x, hx⟩ : CappedInterior U) by
        rw [hFcomp]; exact hf.continuous.continuousAt))
    · rw [cappedInterior_eq_compl_ends] at hx
      have he : x ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by simpa only [Set.mem_compl_iff, not_not] using hx
      have hO : IsOpen {z : CappedCylinder U | S.F_self z < 0 ∨ 5 < S.F_self z} :=
        (isOpen_lt S.F_self_continuous continuous_const).union
          (isOpen_lt continuous_const S.F_self_continuous)
      have hxO : x ∈ {z : CappedCylinder U | S.F_self z < 0 ∨ 5 < S.F_self z} := by
        rcases he with ⟨p, rfl⟩ | ⟨u, rfl⟩
        · left; rw [S.F_self_bot]; norm_num
        · right; rw [S.F_self_top]; norm_num
      exact S.F_self_continuous.continuousAt.congr
        (Filter.eventually_of_mem (hO.mem_nhds hxO) fun z hz => (hFends z hz).symm)
  have hFbot (x : P) : F (cappedBottom U x) = -(1 / 2 : ℝ) := by
    rw [hFends _ (Or.inl (by rw [S.F_self_bot]; norm_num)), S.F_self_bot]
  have hFtop (u : U) : F (cappedTop U u) = (11 / 2 : ℝ) := by
    rw [hFends _ (Or.inr (by rw [S.F_self_top]; norm_num)), S.F_self_top]
  have hFm : IsMorse 5 (F ∘ Subtype.val : CappedInterior U → ℝ) := by rwa [hFcomp]
  have hFsm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (F ∘ Subtype.val : CappedInterior U → ℝ) := by rwa [hFcomp]
  have hidx : ∀ p : CappedInterior U, IsCriticalPt 5 f p →
      ∃ k : Fin 6, (k.1 = 2 ∨ k.1 = 3) ∧ f p = (k.1 : ℝ) ∧
        ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
          p ∈ φ'.source → φ' p = 0 →
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
          (∀ y ∈ φ'.target, f (φ'.symm y) = f p + morseQuad k' 5 y) → k' = k.1 := by
    intro p hp
    obtain ⟨k, φ, hk, hheight, hsrc, hzero, hsm, hsms, hquad⟩ := hcharts p hp
    have hk5 : k ≤ 5 := by rcases hk with rfl | rfl <;> omega
    have hpF : IsCriticalPt 5 (F ∘ Subtype.val) p := by rwa [hFcomp]
    obtain ⟨l, _, huniq, _⟩ := morse_critical_point_chart_and_index hFsm hFm p hpF
    have hkl : k = l := huniq k hk5 φ hsrc hzero hsm hsms (fun y hy => by
      rw [hFi, hFi]; exact hquad y hy)
    refine ⟨⟨k, by omega⟩, hk, hheight, ?_⟩
    intro k' hk' φ' hs hz hsm' hsms' hquad'
    exact (huniq k' hk' φ' hs hz hsm' hsms' (fun y hy => by
      rw [hFi, hFi]; exact hquad' y hy)).trans hkl.symm
  let idx : CappedInterior U → Fin 6 := fun p =>
    if h : IsCriticalPt 5 f p then (hidx p h).choose else 2
  have hidx_spec (p : CappedInterior U) (hp : IsCriticalPt 5 f p) :
      (idx p).1 = 2 ∨ (idx p).1 = 3 := by
    simpa only [idx, dite_eq_left hp] using (hidx p hp).choose_spec.1
  have hheight (p : CappedInterior U) (hp : IsCriticalPt 5 f p) :
      f p = ((idx p).1 : ℝ) := by
    simpa only [idx, dite_eq_left hp] using (hidx p hp).choose_spec.2.1
  have hfinite (s : ℝ) : {p : CappedInterior U | IsCriticalPt 5 f p ∧ S.r_sm p.1 ≤ s}.Finite := by
    have hcompact := S.compact_int_band_sublevel s 0 5 (by norm_num) (by norm_num)
    have hfin := criticalPoints_inter_compact_finite (hf.of_le (by norm_num)) hcompact
      (hm.mono (Set.subset_univ _))
    apply hfin.subset
    intro p hp
    have hlo : 0 ≤ S.F_self p.1 := by
      by_contra! h
      have hh := (hends p (Or.inl h)).1
      rcases hidx_spec p hp.1 with hi | hi <;> rw [hheight p hp.1, hi] at hh <;> norm_num at hh <;> linarith
    have hhi : S.F_self p.1 ≤ 5 := by
      by_contra! h
      have hh := (hends p (Or.inr h)).1
      rcases hidx_spec p hp.1 with hi | hi <;> rw [hheight p hp.1, hi] at hh <;> norm_num at hh <;> linarith
    exact ⟨⟨hp.2, hlo, hhi⟩, hp.1⟩
  let T : BoundedSpreadMorseStructure5D hU D eU δ :=
    { S with
      F_self := F
      X_self := X
      critIdx := idx
      R_spread := R + 1
      R_spread_pos := by linarith
      F_self_continuous := hFcont
      F_self_bot := hFbot
      F_self_top := hFtop
      F_self_int_bounds := fun x => by rw [hFi]; exact hfb x
      F_self_smooth_int := hFsm
      F_self_isMorse := hFm
      crit_in_sublevel_finite := fun s => by rw [hFcomp]; exact hfinite s
      critIdx_unique := fun p hp k hk φ hs hz hsm hsms hquad => by
        rw [hFcomp] at hp
        have hu := (hidx p hp).choose_spec.2.2 k hk φ hs hz hsm hsms
        rw [show idx p = (hidx p hp).choose by simp [idx, hp]]
        exact hu (fun y hy => by rw [← hFi, ← hFi]; exact hquad y hy)
      self_indexed := fun p hp => by
        rw [hFcomp] at hp
        rw [hFi, hheight p hp]
        exact ⟨by linarith, by linarith⟩
      X_self_nn := fun x => by rw [hFcomp]; exact hXnn x
      X_self_pos := fun x => by rw [hFcomp]; exact hXpos x
      X_self_spread := fun a b hab γ hγ => (hspread a b hab γ hγ).trans (by linarith) }
  let V₀ := C.V₀ ∩ S.F_self ⁻¹' Set.Iio 0
  let V₁ := C.V₁ ∩ S.F_self ⁻¹' Set.Ioi 5
  let C' : BoundedSpreadBoundaryCollar5D T :=
    { V₀ := V₀
      V₁ := V₁
      β := C.β
      hV₀_open := C.hV₀_open.inter (isOpen_Iio.preimage S.F_self_continuous)
      hV₁_open := C.hV₁_open.inter (isOpen_Ioi.preimage S.F_self_continuous)
      hV₀₁_disj := C.hV₀₁_disj.mono inter_subset_left inter_subset_left
      hM₀_V₀ := by rintro _ ⟨p, rfl⟩; exact ⟨C.hM₀_V₀ ⟨p, rfl⟩, by change S.F_self _ < 0; rw [S.F_self_bot]; norm_num⟩
      hM₁_V₁ := by rintro _ ⟨u, rfl⟩; exact ⟨C.hM₁_V₁ ⟨u, rfl⟩, by change 5 < S.F_self _; rw [S.F_self_top]; norm_num⟩
      hV₁_sub := inter_subset_left.trans C.hV₁_sub
      hβ_sm := C.hβ_sm
      hβ_bound := C.hβ_bound
      hF_collar := fun x hx => by
        change F x = _
        rcases hx with h0 | h1
        · rw [hFends x (Or.inl h0.2)]; exact C.hF_collar x (Or.inl h0.1)
        · rw [hFends x (Or.inr h1.2)]; exact C.hF_collar x (Or.inr h1.1)
      hr_bot_indep := fun x hx => C.hr_bot_indep x hx.1
      hr_top_indep := fun x hx hu => C.hr_top_indep x hx.1 hu
      hr_bot_sm := C.hr_bot_sm
      hr_top_sm := C.hr_top_sm }
  refine ⟨T, C', rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp
    change IsCriticalPt 5 (F ∘ Subtype.val) p at hp
    rw [hFcomp] at hp
    exact hidx_spec p hp
  · intro p hp
    change IsCriticalPt 5 (F ∘ Subtype.val) p at hp
    rw [hFcomp] at hp
    exact (hFi p).trans (hheight p hp)
  · intro p hp
    rcases hp with h0 | h1
    · change tangentSpaceCastModel (𝓘(ℝ, Euc 5)) p (X.toFun p) = _
      rw [(hends p (Or.inl h0.2)).2]
      exact hVert p (Or.inl h0.1)
    · change tangentSpaceCastModel (𝓘(ℝ, Euc 5)) p (X.toFun p) = _
      rw [(hends p (Or.inr h1.2)).2]
      exact hVert p (Or.inr h1.1)

#print axioms w2_swarm_assemble_interior_trade_5d
end Poincare4DModern.Outer.Close6
