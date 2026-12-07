-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_DualTwists.lean (sha256 a0a99c0e23c045732c2cecbf950e0bfc5bcec535bd576eb200c98cc8d14605be), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_BirthHomotopies

/-! The two actual scheduled twist windows are disjoint from the birth
windows and from each other. Each direction lists both endpoint families
of the other direction as its obstacles. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

private theorem w2_swarm_obstacle_finite
    {N ι : Type} (r : N → ℝ) (a : ι → ℝ)
    (ha : ∀ s, {i | a i ≤ s}.Finite)
    (γ₀ γ₁ : ι → ℝ → N)
    (h₀ : ∀ i θ, |r (γ₀ i θ)-a i| ≤ 18)
    (h₁ : ∀ i θ, |r (γ₁ i θ)-a i| ≤ 18) :
    ∀ s, {k : ι ⊕ ι | (Set.range ((Sum.elim γ₀ γ₁) k) ∩ {x | r x ≤ s}).Nonempty}.Finite := by
  intro s
  refine (((ha (s+18)).image Sum.inl).union ((ha (s+18)).image Sum.inr)).subset ?_
  intro k hk
  obtain ⟨x,⟨θ,rfl⟩,hx⟩ := hk
  cases k with
  | inl i =>
    have h := (abs_le.mp (h₀ i θ)).1
    change r (γ₀ i θ) ≤ s at hx
    exact Or.inl ⟨i,by change a i ≤ s+18; linarith,rfl⟩
  | inr i =>
    have h := (abs_le.mp (h₁ i θ)).1
    change r (γ₁ i θ) ≤ s at hx
    exact Or.inr ⟨i,by change a i ≤ s+18; linarith,rfl⟩

theorem w2_swarm_dual_scheduled_twists_5d
    {M I₁ I₄ : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F g r : M → ℝ}
    {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g) (hr : Continuous r)
    {X Y : SmoothVectorField 5 M}
    {c : ℝ} (hc₁ : 9/4 < c) (hc₂ : c < 11/4)
    {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X (9/4) c (11/4) hreg)
    (hband : ∀ x, (9/4 : ℝ) < F x → F x < 11/4 → 0 < X.lieDeriv F x)
    (hgb : ∀ x, -(1/2:ℝ) ≤ g x ∧ g x ≤ 11/2)
    (hYnn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hagreeLo : ∀ x, F x ∈ Set.Ioo (2.27:ℝ) 2.40 ∨ g x ∈ Set.Ioo (2.27:ℝ) 2.40 →
      g x = F x ∧ Y.toFun x = X.toFun x)
    (hagreeHi : ∀ x, F x ∈ Set.Ioo (2.60:ℝ) 2.73 ∨ g x ∈ Set.Ioo (2.60:ℝ) 2.73 →
      g x = F x ∧ Y.toFun x = X.toFun x)
    (hXspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ 4)
    (hYspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      |r (γ b)-r (γ a)| ≤ 42)
    (a : I₁ ⊕ I₄ → ℝ) (ha : ∀ i, -1 ≤ a i) (hfin : ∀ s, {i | a i ≤ s}.Finite)
    (γ₀ γ₁ : I₁ ⊕ I₄ → ℝ → {x : M // F x = c})
    (hγsm : let _ := regularLevelChartedSpace hF hreg
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (γ₀ i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (γ₁ i)))
    (hγper : (∀ i θ, γ₀ i (θ+2*Real.pi) = γ₀ i θ) ∧ (∀ i θ, γ₁ i (θ+2*Real.pi) = γ₁ i θ))
    (hγinj : (∀ i, Set.InjOn (γ₀ i) (Set.Ico 0 (2*Real.pi))) ∧
      (∀ i, Set.InjOn (γ₁ i) (Set.Ico 0 (2*Real.pi))))
    (hγimm : let _ := regularLevelChartedSpace hF hreg
      (∀ i θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c} →
        γ₀ i θ ∈ e.source → deriv (e ∘ γ₀ i) θ ≠ 0) ∧
      (∀ i θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c} →
        γ₁ i θ ∈ e.source → deriv (e ∘ γ₁ i) θ ≠ 0))
    (O : I₁ ⊕ I₄ → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hγO : ∀ i θ, γ₀ i θ ∈ O i ∧ γ₁ i θ ∈ O i)
    (hγrad : ∀ i θ, |r (γ₀ i θ).1-a i| ≤ 18 ∧ |r (γ₁ i θ).1-a i| ≤ 18)
    (H : I₁ ⊕ I₄ → ℝ → ℝ → {x : M // F x = c})
    (hHsm : let _ := regularLevelChartedSpace hF hreg
      ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,Euc4)) ∞ (Function.uncurry (H i)))
    (hHper : ∀ i t θ, H i t (θ+2*Real.pi) = H i t θ)
    (hH₀ : ∀ i t, t ≤ 1/8 → ∀ θ, H i t θ = γ₀ i θ)
    (hH₁ : ∀ i t, 7/8 ≤ t → ∀ θ, H i t θ = γ₁ i θ)
    (hHrad : ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ θ, |r (H i t θ).1-a i| < 18) :
    let _ := regularLevelChartedSpace hF hreg
    let _ := (regular_level_is_smooth_4manifold hF hreg).1
    let γL₀ := γ₀ ∘ Sum.inl
    let γL₁ := γ₁ ∘ Sum.inl
    let γR₀ := γ₀ ∘ Sum.inr
    let γR₁ := γ₁ ∘ Sum.inr
    ∃ (L : W2SwarmScheduledTwistsData5D g r Y 2.28 2.39 0.01 S.Ψ S.π_M4 γL₀ γL₁ (Sum.elim γR₀ γR₁))
      (R : W2SwarmScheduledTwistsData5D g r L.X_tw 2.61 2.72 0.01 S.Ψ S.π_M4 γR₀ γR₁ (Sum.elim γL₀ γL₁)),
      (∀ x, R.X_tw.lieDeriv g x = Y.lieDeriv g x) ∧
      (∀ x, g x ∉ Set.Ioo (2.28:ℝ) 2.39 → g x ∉ Set.Ioo (2.61:ℝ) 2.72 →
        R.X_tw.toFun x = Y.toFun x) ∧
      (∀ x, g x ≤ 2.50 → R.X_tw.toFun x = L.X_tw.toFun x) ∧
      (∀ s t, s ≤ t → ∀ γ : ℝ → M, IsPosCollinearCurve R.X_tw γ s t →
        |r (γ t)-r (γ s)| ≤ R.R_new) := by
  intro inst instM γL₀ γL₁ γR₀ γR₁
  have hfinL : ∀ s, {i : I₁ | a (Sum.inl i) ≤ s}.Finite := fun s =>
    (hfin s).preimage Sum.inl_injective.injOn
  have hfinR : ∀ s, {i : I₄ | a (Sum.inr i) ≤ s}.Finite := fun s =>
    (hfin s).preimage Sum.inr_injective.injOn
  have hdisc : ∀ {i j : I₁ ⊕ I₄}, i ≠ j → ∀ {x y : {x : M // F x = c}}, x ∈ O i → y ∈ O j → x ≠ y := by
    intro i j hij x y hx hy he
    exact Set.disjoint_left.mp (hOpw hij) hx (he.symm ▸ hy)
  have hrad : ∀ y s, s ∈ Set.Ioo (9/4:ℝ) (11/4) → |r (S.Ψ (y,s))-r y.1| ≤ 4 :=
    fun y s hs => S.radial_spread ⟨hc₁,hc₂⟩ hband hXspread y hs
  obtain ⟨L⟩ := w2_swarm_scheduled_twist_in_preserved_strip_5d hg hr S hband
    (lo := 2.28) (hi := 2.39) (δ_s := 0.01) (by norm_num) (by norm_num)
    hgb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hagreeLo x (by norm_num at hx ⊢; exact hx)) hYnn (by norm_num) hYspread
    (fun y s hs => (hrad y s ⟨by linarith [hs.1],by linarith [hs.2]⟩).trans (by norm_num))
    (a := a ∘ Sum.inl) (fun i => ha _) hfinL (d := 18) (by norm_num)
    (γ_bot := γL₀) (γ_top := γL₁)
    (fun i => hγinj.1 _) (fun i => hγinj.2 _) (fun i => hγimm.1 _) (fun i => hγimm.2 _)
    (fun i j hij s t => hdisc (fun h => hij (Sum.inl_injective h)) (hγO _ s).1 (hγO _ t).1)
    (fun i j hij s t => hdisc (fun h => hij (Sum.inl_injective h)) (hγO _ s).2 (hγO _ t).2)
    (fun i j hij s t => hdisc (fun h => hij (Sum.inl_injective h)) (hγO _ s).1 (hγO _ t).2)
    (H₀ := H ∘ Sum.inl) (fun i => hHsm _) (fun i => hHper _) (fun i => hH₀ _)
    (fun i => hH₁ _) (fun i => hHrad _)
    (Obs := Sum.elim γR₀ γR₁)
    (fun k => by cases k with | inl i => exact hγsm.1 _ | inr i => exact hγsm.2 _)
    (fun k θ => by cases k with | inl i => exact hγper.1 _ _ | inr i => exact hγper.2 _ _)
    (w2_swarm_obstacle_finite (r ∘ Subtype.val) (a ∘ Sum.inr) hfinR γR₀ γR₁
      (fun i θ => (hγrad _ θ).1) (fun i θ => (hγrad _ θ).2))
    (fun i j s t => by
      cases j with
      | inl j => exact hdisc (Sum.inl_ne_inr) (hγO (Sum.inl i) s).1 (hγO (Sum.inr j) t).1
      | inr j => exact hdisc (Sum.inl_ne_inr) (hγO (Sum.inl i) s).1 (hγO (Sum.inr j) t).2)
    (fun i j s t => by
      cases j with
      | inl j => exact hdisc (Sum.inl_ne_inr) (hγO (Sum.inl i) s).2 (hγO (Sum.inr j) t).1
      | inr j => exact hdisc (Sum.inl_ne_inr) (hγO (Sum.inl i) s).2 (hγO (Sum.inr j) t).2)
  have hLout : ∀ x, g x ∉ Set.Ioo (2.28:ℝ) 2.39 → L.X_tw.toFun x = Y.toFun x := fun x hx =>
    L.hX_out x (by
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact hx (L.hK_sub i hi))
  have hLhi : ∀ x, F x ∈ Set.Ioo (2.61-0.01:ℝ) (2.72+0.01) ∨ g x ∈ Set.Ioo (2.61-0.01:ℝ) (2.72+0.01) →
      g x = F x ∧ L.X_tw.toFun x = X.toFun x := by
    intro x hx
    have hh := hagreeHi x (by norm_num at hx ⊢; exact hx)
    have hgHi : g x ∈ Set.Ioo (2.60:ℝ) 2.73 := by
      rcases hx with hx | hx
      · rw [hh.1]; norm_num at hx ⊢; exact hx
      · norm_num at hx ⊢; exact hx
    exact ⟨hh.1,(hLout x (fun h => by linarith [h.2,hgHi.1])).trans hh.2⟩
  obtain ⟨R⟩ := w2_swarm_scheduled_twist_in_preserved_strip_5d hg hr S hband
    (lo := 2.61) (hi := 2.72) (δ_s := 0.01) (by norm_num) (by norm_num)
    hgb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLhi
    (fun x => by rw [L.hX_lie]; exact hYnn x)
    (R := max L.R_new 4) (by positivity)
    (fun s t hst γ hγ => (L.hX_spread s t hst γ hγ).trans (le_max_left _ _))
    (fun y s hs => (hrad y s ⟨by linarith [hs.1],by linarith [hs.2]⟩).trans (le_max_right _ _))
    (a := a ∘ Sum.inr) (fun i => ha _) hfinR (d := 18) (by norm_num)
    (γ_bot := γR₀) (γ_top := γR₁)
    (fun i => hγinj.1 _) (fun i => hγinj.2 _) (fun i => hγimm.1 _) (fun i => hγimm.2 _)
    (fun i j hij s t => hdisc (fun h => hij (Sum.inr_injective h)) (hγO _ s).1 (hγO _ t).1)
    (fun i j hij s t => hdisc (fun h => hij (Sum.inr_injective h)) (hγO _ s).2 (hγO _ t).2)
    (fun i j hij s t => hdisc (fun h => hij (Sum.inr_injective h)) (hγO _ s).1 (hγO _ t).2)
    (H₀ := H ∘ Sum.inr) (fun i => hHsm _) (fun i => hHper _) (fun i => hH₀ _)
    (fun i => hH₁ _) (fun i => hHrad _)
    (Obs := Sum.elim γL₀ γL₁)
    (fun k => by cases k with | inl i => exact hγsm.1 _ | inr i => exact hγsm.2 _)
    (fun k θ => by cases k with | inl i => exact hγper.1 _ _ | inr i => exact hγper.2 _ _)
    (w2_swarm_obstacle_finite (r ∘ Subtype.val) (a ∘ Sum.inl) hfinL γL₀ γL₁
      (fun i θ => (hγrad _ θ).1) (fun i θ => (hγrad _ θ).2))
    (fun i j s t => by
      cases j with
      | inl j => exact hdisc (Sum.inr_ne_inl) (hγO (Sum.inr i) s).1 (hγO (Sum.inl j) t).1
      | inr j => exact hdisc (Sum.inr_ne_inl) (hγO (Sum.inr i) s).1 (hγO (Sum.inl j) t).2)
    (fun i j s t => by
      cases j with
      | inl j => exact hdisc (Sum.inr_ne_inl) (hγO (Sum.inr i) s).2 (hγO (Sum.inl j) t).1
      | inr j => exact hdisc (Sum.inr_ne_inl) (hγO (Sum.inr i) s).2 (hγO (Sum.inl j) t).2)
  have hRout : ∀ x, g x ∉ Set.Ioo (2.61:ℝ) 2.72 → R.X_tw.toFun x = L.X_tw.toFun x := fun x hx =>
    R.hX_out x (by
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact hx (R.hK_sub i hi))
  exact ⟨L,R,fun x => (R.hX_lie x).trans (L.hX_lie x),fun x h₁ h₂ => (hRout x h₂).trans (hLout x h₁),
    fun x hx => hRout x (fun h => by linarith [h.1]),R.hX_spread⟩

#print axioms w2_swarm_dual_scheduled_twists_5d
end Poincare4DModern.Outer.Close6
