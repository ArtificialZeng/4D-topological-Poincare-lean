import AccumulatedRoomTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Function Filter Metric Topology

namespace Poincare4D.ActualOriginalFingerAccumulatedRoom
open ActualWholeWhitneyBoundarySection (complexLens)

theorem accumulatedRoomTarget_literal : accumulatedRoomTarget ↔
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (g f β₀ βbefore βafter : ℂ → X) (G : ℝ → ℂ → X) (R : ℝ)
    (Pacc Pnew A : Set ℂ) (Rm : Set (ℂ × ℂ)) (p y : ℂ),
    let K := closedBall (0 : ℂ) R
    let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₀ q.1 = g q.2}
    let Mcurrent := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f q.2}
    let Bacc := g '' Pacc ∪ f '' Pacc
    Continuous g → Continuous f → (∀ t : ℝ, Continuous (G t)) →
    IsCompact Pacc → Pacc ⊆ ball (0 : ℂ) R → EqOn f g Paccᶜ →
    Rm ⊆ M₀ → Rm.Finite → Mcurrent = M₀ \ Rm → (p,y) ∈ Mcurrent →
    complexLens ∩ βbefore ⁻¹' Baccᶜ = complexLens \ (Prod.fst '' Rm) →
    (∀ z q, q ∈ Bacc → (βafter z = q ↔ βbefore z = q)) →
    IsCompact Pnew → Pnew ⊆ A → A ⊆ ball (0 : ℂ) R → y ∈ Pnew →
    G 0 = f → (∀ t : ℝ, EqOn (G t) f Pnewᶜ) →
    (∀ t : ℝ, Disjoint ((G t) '' Pnew) Bacc) →
    Disjoint A (f ⁻¹' (βafter '' frontier complexLens)) →
    (∀ x ∈ K, ∀ z ∈ complexLens, G 1 x = βafter z ↔ x ∉ A ∧ f x = βafter z) →
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = G 1 q.2} =
      Mcurrent \ {(p,y)} →
    let f' := G 1
    let P' := Pacc ∪ Pnew
    let Rm' := insert (p,y) Rm
    let Z' := Prod.fst '' Rm'
    let B' := g '' P' ∪ f' '' P'
    let W' := B'ᶜ
    Disjoint Pnew Pacc ∧ EqOn f' f Pacc ∧ EqOn f g Pnew ∧
    IsCompact P' ∧ P' ⊆ ball (0 : ℂ) R ∧ (∀ t : ℝ, EqOn (G t) g P'ᶜ) ∧
    B' = Bacc ∪ (f '' Pnew ∪ f' '' Pnew) ∧ IsCompact B' ∧ IsOpen W' ∧
    Rm' ⊆ M₀ ∧ Rm'.Finite ∧ (p,y) ∉ Rm ∧
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f' q.2} = M₀ \ Rm' ∧
    Z' ⊆ interior complexLens ∧ complexLens ∩ βafter ⁻¹' W' = complexLens \ Z' ∧
    βafter '' frontier complexLens ⊆ W' ∧
    (βafter '' complexLens) ∩ W' = (βafter '' complexLens) \ (βafter '' Z') ∧
    (∀ q ∈ W', ∀ x : ℂ, f' x = q ↔ g x = q) ∧
    (∀ q ∈ W', f' ⁻¹' {q} = g ⁻¹' {q} ∧ K ∩ f' ⁻¹' {q} = K ∩ g ⁻¹' {q}) ∧
    (∀ q ∈ W', ∀ x : ℂ, g x = q → ∀ t : ℝ, (G t) =ᶠ[𝓝 x] g) ∧
    g '' K ⊆ f' '' K ∪ B'
 := Iff.rfl

end Poincare4D.ActualOriginalFingerAccumulatedRoom

#print axioms Poincare4D.ActualOriginalFingerAccumulatedRoom.accumulatedRoomTarget_literal
