-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_BeltBirths.lean (sha256 0f1eb7b0539944c09359077392f90c368e7d14862cca2ac449b5061d5835b8d3), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_DualBirths
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_ProjectedCircles

/-!
Actual simultaneous directed birth families on the adapted leveled source.
The chosen centers use the parameter-zero points of the original belt
circles; the protected middle-level sets separate all birth supports.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

theorem w2_swarm_belt_family_transit_births_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel T.toBoundedSpread)
    (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int T.X_self
      (9/4) (((2 : Fin 5).1 : ℝ) + 1/2) (11/4) (T.toBoundedSpread.regular_five_levels 2))
    (I₁ I₄ : Type)
    (p₁ : I₁ → CappedInterior U) (p₄ : I₄ → CappedInterior U)
    (hp₁ : Function.Injective p₁) (hp₄ : Function.Injective p₄)
    (hc₁ : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p₁ i))
    (hc₄ : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p₄ i))
    (hind₁ : ∀ i, (T.critIdx (p₁ i)).1 = 1)
    (hind₄ : ∀ i, (T.critIdx (p₄ i)).1 = 4)
    (dataLo : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) (p₁ i))
    (dataHi : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) (p₄ i))
    (hlo : ∀ i j, i ≠ j → ∀ s t, (dataLo i).γ s ≠ (dataLo j).γ t)
    (hhi : ∀ i j, i ≠ j → ∀ s t, (dataHi i).γ s ≠ (dataHi j).γ t)
    (hcross : ∀ i j s t, (dataLo i).γ s ≠ (dataHi j).γ t) :
    let p := Sum.elim p₁ p₄
    let γ := Sum.elim (fun i => (dataLo i).γ) (fun i => (dataHi i).γ)
    let a := fun i => T.r_sm (p i).1
    let h : I₁ ⊕ I₄ → ℝ := Sum.elim (fun _ => 2.42) (fun _ => 2.58)
    let ε : I₁ ⊕ I₄ → ℝ := fun _ => 0.01
    let p₀ := fun i => strip.Ψ (γ i 0,h i)
    ∃ (O : (I₁ ⊕ I₄) → Set (T.toBoundedSpread.intermediateLevel 2))
      (ch : (I₁ ⊕ I₄) → OpenPartialHomeomorph (T.toBoundedSpread.intermediateLevel 2) Euc4)
      (r_ch : (I₁ ⊕ I₄) → ℝ)
      (W : (I₁ ⊕ I₄) → Set (CappedInterior U))
      (B : W2SwarmTransitBirthData5D (T.F_self ∘ Subtype.val) T.X_self p₀ W ε),
      (∀ i, IsOpen (O i)) ∧ (∀ i, Set.range (γ i) ⊆ O i) ∧ Pairwise (Disjoint on O) ∧
      (∀ i, 0 < r_ch i ∧ γ i 0 ∈ (ch i).source ∧
        Metric.ball (ch i (γ i 0)) (r_ch i) ⊆ (ch i).target ∧
        (∀ z ∈ Metric.ball (ch i (γ i 0)) (r_ch i), |T.r_sm ((ch i).symm z).1.1 - a i| < 13)) ∧
      (∀ i, IsOpen (W i)) ∧ (∀ i, p₀ i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ LocallyFinite W ∧
      (∀ i x, x ∈ W i → |T.F_self x.1 - h i| < ε i ∧ |T.r_sm x.1 - a i| < 17 ∧ strip.π_M4 x ∈ O i ∧
        strip.π_M4 x ∈ (ch i).source ∧ ch i (strip.π_M4 x) ∈ Metric.ball (ch i (γ i 0)) (r_ch i)) ∧
      (∀ i x, x ∈ B.K_box i → |B.F_born x - h i| < ε i) ∧
      (∀ x, IsCriticalPt 5 B.F_born x ↔ IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ∨
        (∃ i, x = (B.e_box i).symm (localBirth23_p2 (B.δ i))) ∨
        (∃ i, x = (B.e_box i).symm (localBirth23_p3 (B.δ i)))) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → B.F_born =ᶠ[𝓝 x] (T.F_self ∘ Subtype.val) ∧
        ∀ᶠ z in 𝓝 x, B.X_born.toFun z = T.X_self.toFun z) ∧
      (∀ i, (B.e_box i).symm (localBirth23_p2 (B.δ i)) ∈ B.K_box i ∧
        (B.e_box i).symm (localBirth23_p3 (B.δ i)) ∈ B.K_box i) ∧
      (∀ s t, s ≤ t → ∀ α : ℝ → CappedInterior U, IsPosCollinearCurve B.X_born α s t →
        |T.r_sm (α t).1 - T.r_sm (α s).1| ≤ 42) := by
  intro p γ a h ε p₀
  obtain ⟨_, hfin, O,hOo,hγO,hOpw,_,hOrad⟩ := w2_swarm_joint_belt_neighborhoods_5d
    T I₁ I₄ p₁ p₄ hp₁ hp₄ hc₁ hc₄ hind₁ hind₄ dataLo dataHi hlo hhi hcross
  let _ := T.toBoundedSpread.intermediateLevelChartedSpace 2
  let N := T.toBoundedSpread.intermediateLevel 2
  let ch : (I₁ ⊕ I₄) → OpenPartialHomeomorph N Euc4 := fun i => chartAt Euc4 (γ i 0)
  have hchsrc : ∀ i, γ i 0 ∈ (ch i).source := fun i => mem_chart_source Euc4 (γ i 0)
  have hsmall : ∀ i, ∃ r : ℝ, 0 < r ∧ Metric.ball (ch i (γ i 0)) r ⊆
      (ch i).target ∩ (ch i).symm ⁻¹' O i := by
    intro i
    have hopen := (ch i).continuousOn_symm.isOpen_inter_preimage (ch i).open_target (hOo i)
    have hmem : ch i (γ i 0) ∈ (ch i).target ∩ (ch i).symm ⁻¹' O i := by
      refine ⟨(ch i).map_source (hchsrc i),?_⟩
      change (ch i).symm (ch i (γ i 0)) ∈ O i
      rw [(ch i).left_inv (hchsrc i)]
      exact hγO i ⟨0,rfl⟩
    exact Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  choose r_ch hr_ch hball using hsmall
  let V : (I₁ ⊕ I₄) → Set N := fun i => (ch i).source ∩ ch i ⁻¹' Metric.ball (ch i (γ i 0)) (r_ch i)
  have hVo : ∀ i, IsOpen (V i) := fun i => (ch i).continuousOn.isOpen_inter_preimage
    (ch i).open_source Metric.isOpen_ball
  have hVsub : ∀ i, V i ⊆ O i := by
    intro i x hx
    have h := (hball i hx.2).2
    change (ch i).symm (ch i x) ∈ O i at h
    rwa [(ch i).left_inv hx.1] at h
  have hVpw : Pairwise (Disjoint on V) := fun i j hij =>
    Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hOpw hij) (hVsub i hx) (hVsub j hy))
  have hV0 : ∀ i, γ i 0 ∈ V i := fun i => ⟨hchsrc i,Metric.mem_ball_self (hr_ch i)⟩
  have hyr : ∀ i, |T.r_sm (γ i 0).1.1 - a i| ≤ 12 := fun i => by
    cases i with
    | inl i => exact ((dataLo i).hγ_rad 0).le
    | inr i => exact ((dataHi i).hγ_rad 0).le
  have hband : ∀ x : CappedInterior U, (9/4 : ℝ) < T.F_self x.1 → T.F_self x.1 < 11/4 →
      0 < T.X_self.lieDeriv (T.F_self ∘ Subtype.val) x := by
    intro x hx hy
    apply (T.X_self_pos x).mpr
    intro hc
    have he := hSame x hc
    change T.F_self x.1 = ((T.critIdx x).1 : ℝ) at he
    have hnat : (T.critIdx x).1 ≤ 2 ∨ 3 ≤ (T.critIdx x).1 := by omega
    rcases hnat with hn | hn
    · have hn' : ((T.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith
    · have hn' : (3 : ℝ) ≤ ((T.critIdx x).1 : ℝ) := by exact_mod_cast hn
      linarith
  obtain ⟨W,B,hWo,hWp,hWpw,hWlf,hW,hbnd,hcrit,hgerm,hborn,hspread⟩ :=
    w2_swarm_dual_transit_births_5d T.F_self_smooth_int
      (T.r_sm_continuous.comp continuous_subtype_val) T.X_self_nn T.X_self_pos
      (by norm_num) (by norm_num) (T.toBoundedSpread.regular_five_levels 2) hband strip
      (R := 4) (D := 12) (by norm_num) (by norm_num)
      (fun _ _ hst _ hα => wallTrapped_posCollinear_spread_le_four T hst hα)
      a hfin (fun i => γ i 0) hyr V hVo hV0 hVpw
  refine ⟨O,ch,r_ch,W,B,hOo,hγO,hOpw,?_,hWo,hWp,hWpw,hWlf,?_,hbnd,hcrit,hgerm,hborn,?_⟩
  · intro i
    exact ⟨hr_ch i,hchsrc i,fun z hz => (hball i hz).1,fun z hz => hOrad i _ (hball i hz).2⟩
  · intro i x hx
    obtain ⟨h₁,h₂,h₃⟩ := hW i x hx
    exact ⟨h₁,by norm_num at h₂; exact h₂,hVsub i h₃,h₃.1,h₃.2⟩
  · intro s t hst α hα
    have hs := hspread s t hst α hα
    norm_num at hs
    exact hs

#print axioms w2_swarm_belt_family_transit_births_5d
end Poincare4DModern.Outer.Close6
