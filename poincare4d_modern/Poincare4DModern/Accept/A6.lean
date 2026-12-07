import Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckModel5D

theorem Poincare4DModern.Accept.a6_closed
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Poincare4DModern.Core.Euc4 → Poincare4DModern.Core.Euc4)
    (hH₀_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    (P₀ P₁ : Poincare4DModern.DiffTop.Euc 2 →L[ℝ] Poincare4DModern.DiffTop.Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Poincare4DModern.DiffTop.Euc 2)
    (K₀ K₁ : Poincare4DModern.DiffTop.Euc 2 →L[ℝ] Poincare4DModern.DiffTop.Euc 2)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Poincare4DModern.Core.Euc4,
      let w := (Poincare4DModern.Core.euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = Poincare4DModern.Core.euc2ProdToEuc4
        (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Poincare4DModern.Core.Euc4,
      let w := (Poincare4DModern.Core.euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = Poincare4DModern.Core.euc2ProdToEuc4
        (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]))
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1)
    (cap₀ cap₁ : ℝ → Poincare4DModern.DiffTop.Euc 2 → Poincare4DModern.DiffTop.Euc 2)
    (hcap₀_cd : ∀ δ > 0, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cap₀ δ)
      {w : Poincare4DModern.DiffTop.Euc 2 | ‖w‖ < 3})
    (hcap₁_cd : ∀ δ > 0, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cap₁ δ)
      {w : Poincare4DModern.DiffTop.Euc 2 | ‖w‖ < 3})
    (hcap₀_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c →
      ∀ w : Poincare4DModern.DiffTop.Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap₀ δ w - δ • Poincare4DModern.Outer.blendCapMap lam₀ w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => cap₀ δ u - δ • Poincare4DModern.Outer.blendCapMap lam₀ u) w‖ ≤ η * δ)
    (hcap₁_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c →
      ∀ w : Poincare4DModern.DiffTop.Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap₁ δ w - δ • Poincare4DModern.Outer.blendCapMap lam₁ w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => cap₁ δ u - δ • Poincare4DModern.Outer.blendCapMap lam₁ u) w‖ ≤ η * δ) :
    ∃ (ε δ₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 16 ∧ 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ →
        ∃ Φ : Poincare4DModern.Core.Euc4 → Poincare4DModern.Core.Euc4,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
          (∀ z : Poincare4DModern.Core.Euc4,
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3 + 1| ≤ 2 * ε →
            Φ z = H₀ (Poincare4DModern.Core.euc2ProdToEuc4
              (cap₀ δ (Poincare4DModern.Core.euc4ToEuc2Prod z).1,
                WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Poincare4DModern.Core.Euc4,
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3 - 1| ≤ 2 * ε →
            Φ z = H₁ (Poincare4DModern.Core.euc2ProdToEuc4
              (cap₁ δ (Poincare4DModern.Core.euc4ToEuc2Prod z).1,
                WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ {z : Poincare4DModern.Core.Euc4 |
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧
            |z 2| ≤ 2 * ε ∧ |z 3| ≤ 1 + 2 * ε} ∧
          (∀ z : Poincare4DModern.Core.Euc4,
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z : Poincare4DModern.Core.Euc4,
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod (Φ z)).1‖ < r_box ∧
            |(Φ z) 2| < r_box ∧ |(Φ z) 3| < 1 + r_box) ∧
          (∀ z : Poincare4DModern.Core.Euc4,
            1 / 2 ≤ ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ →
            ‖(Poincare4DModern.Core.euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            (Poincare4DModern.Core.euc4ToEuc2Prod (Φ z)).1 ≠ 0) :=
  Poincare4DModern.Outer.exists_euclidean_neck_blend_4d_A6 hrH hrBox H₀ H₁ hH₀_cd hH₁_cd
    hH₀_0 hH₁_0 P₀ P₁ hP₀_det hP₁_det Bx₀ Bx₁ Bt₀ Bt₁ K₀ K₁ a₀ a₁ b₀ b₁ c₀ c₁ ha₀ ha₁ hc₀ hc₁
    hJ₀ hJ₁ lam₀ lam₁ hlam₀ hlam₁ cap₀ cap₁ hcap₀_cd hcap₁_cd hcap₀_rem hcap₁_rem

#print axioms Poincare4DModern.Accept.a6_closed
