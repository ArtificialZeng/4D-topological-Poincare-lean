import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ControlledJoiningPaths5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth joining curves in the actual 5-dimensional interior. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

theorem w2_exists_smooth_curve_of_path_5d
    {M : Type} [MetricSpace M] [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M}
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc 5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), γ t ∈ U := by
  let e1 : ℝ ≃L[ℝ] Euc 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  let f : Euc 1 → M := fun x => α (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * x 0 - 1))
  have hf_cont : Continuous f :=
    α.continuous.comp (continuous_projIcc.comp
      ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).sub continuous_const))
  let C : Set (Euc 1) := e1 '' Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ)
  have hC_cpt : IsCompact C := isCompact_Icc.image e1.continuous
  let A : Set (Euc 1) := {e1 0, e1 1}
  have hA_closed : IsClosed A := (isClosed_singleton).union isClosed_singleton
  let V₀ : Set (Euc 1) := {x : Euc 1 | x 0 < 1 / 3 ∨ 2 / 3 < x 0}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const).union
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
  have hAV₀ : A ⊆ V₀ := by
    rintro x (rfl | rfl)
    · left; change (0 : ℝ) < 1 / 3; norm_num
    · right; change (2 / 3 : ℝ) < 1; norm_num
  have hf_V₀ : ContMDiffOn (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc 5)) ∞ f V₀ := by
    intro x hx
    rcases hx with hlt | hgt
    · have hO : IsOpen {y : Euc 1 | y 0 < 1 / 3} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
      have hev : f =ᶠ[𝓝 x] fun _ => p := by
        filter_upwards [hO.mem_nhds hlt] with y hy
        have hle : 3 * y 0 - 1 ≤ 0 := by linarith [show y 0 < 1 / 3 from hy]
        have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * y 0 - 1) = 0 :=
          Set.projIcc_of_le_left zero_le_one hle
        dsimp only [f]; rw [hp]; exact α.source
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hO : IsOpen {y : Euc 1 | 2 / 3 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have hev : f =ᶠ[𝓝 x] fun _ => q := by
        filter_upwards [hO.mem_nhds hgt] with y hy
        have hge : 1 ≤ 3 * y 0 - 1 := by linarith [show 2 / 3 < y 0 from hy]
        have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * y 0 - 1) = 1 :=
          Set.projIcc_of_right_le zero_le_one hge
        dsimp only [f]; rw [hp]; exact α.target
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨g, V, _, hCV, _, _, hg_sm, hg_A, hg_U, _⟩ :=
    exists_rel_smooth_approx_manifold hf_cont hC_cpt hU (by rintro _ ⟨x, _, rfl⟩; exact hα_U _)
      hA_closed hV₀_open hAV₀ hf_V₀ zero_lt_one
  refine ⟨g ∘ e1, ?_, ?_, ?_, fun t ht => hg_U (e1 t) ⟨t, ht, rfl⟩⟩
  · exact hg_sm.comp e1.contDiff.contMDiff.contMDiffOn fun t ht => hCV ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  · change g (e1 0) = p
    rw [hg_A (e1 0) (Or.inl rfl)]
    have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (0 : ℝ) - 1) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    dsimp only [f]; change α (Set.projIcc 0 1 zero_le_one (3 * (0 : ℝ) - 1)) = p
    rw [hp]; exact α.source
  · change g (e1 1) = q
    rw [hg_A (e1 1) (Or.inr rfl)]
    have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (1 : ℝ) - 1) = 1 :=
      Set.projIcc_of_right_le zero_le_one (by norm_num)
    dsimp only [f]; change α (Set.projIcc 0 1 zero_le_one (3 * (1 : ℝ) - 1)) = q
    rw [hp]; exact α.target

section Family
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

private abbrev Euc5 := Euc 5

/-- The strict height band below all index zero points contains no critical point. -/
theorem w2_not_critical_below_zero
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (q : CappedInterior U) (hq : S.F_self q.1 < -(1 / 4 : ℝ)) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q := by
  intro hc
  have h := (S.self_indexed q hc).1
  have hn : 0 ≤ ((S.critIdx q).1 : ℝ) := Nat.cast_nonneg _
  linarith

/-- The dual strict upper band contains no critical point. -/
theorem w2_not_critical_above_five
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (q : CappedInterior U) (hq : 21 / 4 < S.F_self q.1) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q := by
  intro hc
  have h := (S.self_indexed q hc).2
  have hn : (S.critIdx q).1 ≤ 5 := by omega
  have hn' : ((S.critIdx q).1 : ℝ) ≤ 5 := by exact_mod_cast hn
  linarith

/-- A locally finite family of smooth curves joining every critical point to
the lower regular band, inside a radial neighborhood of half-unit radius.
The curves are not yet cancelling trajectories. -/
theorem exists_w2_smooth_bottom_joining_family
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    let I := {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
    ∃ α : I → ℝ → CappedInterior U,
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (α i) (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ))) ∧
      (∀ i, α i 0 = i.1) ∧
      (∀ i, S.F_self (α i 1).1 < -(1 / 4 : ℝ) ∧
        ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (α i 1)) ∧
      (∀ i t, t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ) →
        |S.r_sm (α i t).1 - S.r_sm i.1.1| < 1 / 2) ∧
      LocallyFinite (fun i => (fun t => (α i t).1) '' Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) := by
  intro I
  have one (i : I) : ∃ γ : ℝ → CappedInterior U,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = i.1 ∧ S.F_self (γ 1).1 < -(1 / 4 : ℝ) ∧
      (∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), |S.r_sm (γ t).1 - S.r_sm i.1.1| < 1 / 2) := by
    obtain ⟨q, p, hq, hp⟩ := w2_exists_controlled_join_below_zero S hδ i.1
    let V : Set (CappedInterior U) := {w | |S.r_sm w.1 - S.r_sm i.1.1| < 1 / 2}
    have hV : IsOpen V := isOpen_lt ((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs continuous_const
    obtain ⟨γ, hγsm, hγ₀, hγ₁, hγV⟩ := w2_exists_smooth_curve_of_path_5d hV p hp
    exact ⟨γ, hγsm, hγ₀, hγ₁.symm ▸ hq, hγV⟩
  choose α hsm hα₀ hα₁ hαbd using one
  refine ⟨α, hsm, hα₀, fun i => ⟨hα₁ i, w2_not_critical_below_zero S _ (hα₁ i)⟩, hαbd, ?_⟩
  apply (w2_critical_radial_neighborhoods_locallyFinite S).subset
  intro i x hx
  rcases hx with ⟨t,ht,he⟩
  rw [← he]
  exact hαbd i t ht

/-- The corresponding locally finite family of smooth joins into the upper
regular band. -/
theorem exists_w2_smooth_top_joining_family
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    let I := {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
    ∃ α : I → ℝ → CappedInterior U,
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (α i) (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ))) ∧
      (∀ i, α i 0 = i.1) ∧
      (∀ i, 21 / 4 < S.F_self (α i 1).1 ∧
        ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (α i 1)) ∧
      (∀ i t, t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ) →
        |S.r_sm (α i t).1 - S.r_sm i.1.1| < 1 / 2) ∧
      LocallyFinite (fun i => (fun t => (α i t).1) '' Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) := by
  intro I
  have one (i : I) : ∃ γ : ℝ → CappedInterior U,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = i.1 ∧ 21 / 4 < S.F_self (γ 1).1 ∧
      (∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), |S.r_sm (γ t).1 - S.r_sm i.1.1| < 1 / 2) := by
    obtain ⟨q, p, hq, hp⟩ := w2_exists_controlled_join_above_five S hδ i.1
    let V : Set (CappedInterior U) := {w | |S.r_sm w.1 - S.r_sm i.1.1| < 1 / 2}
    have hV : IsOpen V := isOpen_lt ((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs continuous_const
    obtain ⟨γ, hγsm, hγ₀, hγ₁, hγV⟩ := w2_exists_smooth_curve_of_path_5d hV p hp
    exact ⟨γ, hγsm, hγ₀, hγ₁.symm ▸ hq, hγV⟩
  choose α hsm hα₀ hα₁ hαbd using one
  refine ⟨α, hsm, hα₀, fun i => ⟨hα₁ i, w2_not_critical_above_five S _ (hα₁ i)⟩, hαbd, ?_⟩
  apply (w2_critical_radial_neighborhoods_locallyFinite S).subset
  intro i x hx
  rcases hx with ⟨t,ht,he⟩
  rw [← he]
  exact hαbd i t ht

#print axioms w2_exists_smooth_curve_of_path_5d
#print axioms exists_w2_smooth_bottom_joining_family
#print axioms exists_w2_smooth_top_joining_family
end Family
end Poincare4DModern.Outer
