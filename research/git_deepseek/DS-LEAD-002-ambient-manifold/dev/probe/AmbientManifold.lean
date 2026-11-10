import IdealHandleTargets

/-!
# `Ambient = Real.Angle × ℝ × ℂ` is a four-manifold in the sense of the frozen `IsFourManifold`

Proof of the frozen `Poincare4D.IdealHandleModel.ambientManifoldTarget`: second countability, and around every point
an open partial homeomorphism into `ℂ × ℂ` (a chart of the circle times the identity).
-/

set_option autoImplicit false

namespace Poincare4D.IdealHandleModel

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient)

theorem ambientManifold_holds : ambientManifoldTarget := by
  unfold ambientManifoldTarget IsFourManifold
  haveI : SecondCountableTopology Real.Angle := by
    unfold Real.Angle
    exact QuotientAddGroup.instSecondCountableTopology (G := ℝ)
      (N := AddSubgroup.zmultiples (2 * Real.pi))
  refine ⟨inferInstance, ?_⟩
  rintro ⟨θ, t, w⟩
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let a : ℝ := θ.toReal - Real.pi
  let c : OpenPartialHomeomorph ℝ Real.Angle :=
    AddCircle.openPartialHomeomorphCoe (2 * Real.pi) a
  have hmem : θ.toReal ∈ Set.Ioo a (a + 2 * Real.pi) := by
    rw [Set.mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  have hmem' : θ.toReal ∈ c.source := by
    simpa [c] using hmem
  have hcapply : c θ.toReal = θ := by
    change ((θ.toReal : ℝ) : Real.Angle) = θ
    exact Real.Angle.coe_toReal θ
  let e₁ : OpenPartialHomeomorph Real.Angle ℝ := c.symm
  have hθsource : θ ∈ e₁.source := by
    dsimp only [e₁]
    rw [OpenPartialHomeomorph.symm_source, ← hcapply]
    exact c.map_source hmem'
  let e₂ : OpenPartialHomeomorph (Real.Angle × ℝ × ℂ) (ℝ × ℝ × ℂ) :=
    e₁.prod (OpenPartialHomeomorph.refl (ℝ × ℂ))
  let h : ℝ × ℝ × ℂ ≃ₜ ℂ × ℂ :=
    (Homeomorph.prodAssoc ℝ ℝ ℂ).symm.trans
      (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl ℂ))
  let k : OpenPartialHomeomorph (Real.Angle × ℝ × ℂ) (ℂ × ℂ) :=
    e₂.trans h.toOpenPartialHomeomorph
  have hkx : (θ, t, w) ∈ k.source := by
    dsimp only [k]
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · dsimp only [e₂]
      rw [OpenPartialHomeomorph.prod_source, Set.mem_prod]
      exact ⟨hθsource, Set.mem_univ _⟩
    · dsimp only [h]
      rw [Homeomorph.toOpenPartialHomeomorph_source]
      exact Set.mem_univ _
  exact ⟨k, hkx⟩

end Poincare4D.IdealHandleModel

#print axioms Poincare4D.IdealHandleModel.ambientManifold_holds
