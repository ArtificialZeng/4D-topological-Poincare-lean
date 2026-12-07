-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_DualBirths.lean (sha256 654051f94295c583b5c998d818d35b32c03156a62f0c88be6588952bf36a8af9), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_BirthPlacement

/-!
The two directions use disjoint strict height windows, with all supports
additionally separated by the original strip projection. The latter gives
a uniform spread estimate independent of the number of births in a
radial slab.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

theorem w2_swarm_dual_transit_births_5d
    {M I₁ I₄ : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (hr : Continuous r)
    {X : SmoothVectorField 5 M}
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {c : ℝ} (hc₁ : 9/4 < c) (hc₂ : c < 11/4)
    (hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x)
    (hband : ∀ x, (9/4 : ℝ) < F x → F x < 11/4 → 0 < X.lieDeriv F x)
    (strip : W2SwarmStripProduct5D F hF X (9/4) c (11/4) hreg)
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve X γ a b → |r (γ b) - r (γ a)| ≤ R)
    (a : I₁ ⊕ I₄ → ℝ) (ha : ∀ s, {i | a i ≤ s}.Finite)
    (y : I₁ ⊕ I₄ → {x : M // F x = c})
    (hyr : ∀ i, |r (y i).1 - a i| ≤ D)
    (O : I₁ ⊕ I₄ → Set {x : M // F x = c})
    (hO : ∀ i, IsOpen (O i)) (hyO : ∀ i, y i ∈ O i)
    (hOpw : Pairwise (Disjoint on O)) :
    let h : I₁ ⊕ I₄ → ℝ := Sum.elim (fun _ => 2.42) (fun _ => 2.58)
    let ε : I₁ ⊕ I₄ → ℝ := fun _ => 0.01
    let p₀ := fun i => strip.Ψ (y i, h i)
    ∃ (W : I₁ ⊕ I₄ → Set M) (B : W2SwarmTransitBirthData5D F X p₀ W ε),
      (∀ i, IsOpen (W i)) ∧ (∀ i, p₀ i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ LocallyFinite W ∧
      (∀ i x, x ∈ W i → |F x - h i| < ε i ∧ |r x - a i| < D + R + 1 ∧ strip.π_M4 x ∈ O i) ∧
      (∀ i x, x ∈ B.K_box i → |B.F_born x - h i| < ε i) ∧
      (∀ x, IsCriticalPt 5 B.F_born x ↔ IsCriticalPt 5 F x ∨
        (∃ i, x = (B.e_box i).symm (localBirth23_p2 (B.δ i))) ∨
        (∃ i, x = (B.e_box i).symm (localBirth23_p3 (B.δ i)))) ∧
      (∀ x, IsCriticalPt 5 F x → B.F_born =ᶠ[𝓝 x] F ∧
        ∀ᶠ z in 𝓝 x, B.X_born.toFun z = X.toFun z) ∧
      (∀ i, (B.e_box i).symm (localBirth23_p2 (B.δ i)) ∈ B.K_box i ∧
        (B.e_box i).symm (localBirth23_p3 (B.δ i)) ∈ B.K_box i) ∧
      (∀ s t, s ≤ t → ∀ γ : ℝ → M, IsPosCollinearCurve B.X_born γ s t →
        |r (γ t) - r (γ s)| ≤ 2*(D+R+1)+2*R) := by
  intro h ε p₀
  have hy : Function.Injective y := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hOpw hn) (hyO i) (he.symm ▸ hyO j)
  have hε : ∀ i, 0 < ε i := fun i => by norm_num [ε]
  have hh : ∀ i, (9/4 : ℝ) < h i - ε i ∧ h i + ε i < 11/4 := fun i => by
    cases i <;> norm_num [h, ε]
  have hpF : ∀ i, F (p₀ i) = h i := fun i =>
    (strip.hΨ_inv (y i) (h i) ⟨by linarith [(hh i).1, hε i], by linarith [(hh i).2, hε i]⟩).2
  obtain ⟨W,hWo,hWp,hWpw,hWlf,hW,⟨B⟩⟩ := w2_swarm_place_transit_strip_births_5d hF hr hnn hpos
    hc₁ hc₂ hreg hband strip hspread a ha y hy hyr h ε hε hh O hO hyO
  have hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo (9/4 : ℝ) (11/4) ∧ strip.π_M4 x ∈ O i := by
    intro i x hx
    have habs := abs_lt.mp (hW i x hx).1
    have hlow : h i - ε i < F x := by linarith only [habs.1]
    have hhigh : F x < h i + ε i := by linarith only [habs.2]
    exact ⟨⟨(hh i).1.trans hlow, hhigh.trans (hh i).2⟩, (hW i x hx).2.2⟩
  have hWreg : ∀ i x, x ∈ W i → ¬ IsCriticalPt 5 F x := fun i x hx =>
    (hpos x).mp (hband x (hWstrip i x hx).1.1 (hWstrip i x hx).1.2)
  have hbnd := w2_swarm_birth_family_support_height_5d B.toW2SwarmBirthData5D hWo hWpw
    (fun i x hx => by rw [hpF i]; exact (hW i x hx).1)
  obtain ⟨hcrit,hgerm,hborn⟩ := w2_swarm_birth_family_critical_germs_5d B.toW2SwarmBirthData5D hWlf hWreg
  have hs := w2_swarm_transit_birth_spread_5d hnn strip hband B hWlf hWpw O hOpw hWstrip
    a (by linarith : 0 ≤ D + R + 1) hR (fun i x hx => (hW i x hx).2.1.le) hspread
  refine ⟨W,B,hWo,hWp,hWpw,hWlf,hW,?_,hcrit,hgerm,hborn,hs⟩
  intro i x hx
  rw [← hpF i]
  exact hbnd i x hx

#print axioms w2_swarm_dual_transit_births_5d
end Poincare4DModern.Outer.Close6
