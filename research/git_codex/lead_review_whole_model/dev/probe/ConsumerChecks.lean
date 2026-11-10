import IdealAmbientLocalizationTarget
import IdealStepTwo
import IdealPathDesign
import IdealDiskSep

set_option autoImplicit false
namespace Poincare4D.IdealWholeModel.Review
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking (restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

-- Nonempty path designs and separated disk inputs exist without assuming Step 3.
theorem common_geometric_inputs_inhabited :
    ∃ (P : List Bool → Set (List Step)), IsPathDesign P ∧
      (∀ e, ([] : List Step) ∉ P e) ∧ (∀ e, (P e).Nonempty) ∧
      ∃ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ)
        (θ : List Bool → List Step → ℝ × ℝ → ℝ),
        (∀ e, ρ e < rightEndpoint e - leftEndpoint e) ∧ IsDiskFamily P ρ ε κ W θ ∧
        ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p) := by
  let P := uniformDesign 1 false 1
  have hP : IsPathDesign P := idealPathDesign_holds.2.1 1 false 1 (by norm_num)
  have hn : ∀ e, ([] : List Step) ∉ P e := by
    intro e h
    have hh := h.1
    simp only [List.length_nil, one_mul] at hh
    omega
  let ρ := fun e => (rightEndpoint e - leftEndpoint e) / 2
  have hpos : ∀ e, 0 < ρ e := by
    intro e
    dsimp [ρ]
    linarith [DS045CantorGapIntervals.leftEndpoint_lt_rightEndpoint e]
  obtain ⟨ε, κ, W, θ, hF, hS⟩ := idealDiskSep_holds.2 P hP ρ hpos
  refine ⟨P, hP, hn, fun e => idealPathDesign_holds.2.2 1 false 1 (by norm_num) e,
    ρ, ε, κ, W, θ, ?_, hF, hS⟩
  intro e
  dsimp [ρ]
  linarith [DS045CantorGapIntervals.leftEndpoint_lt_rightEndpoint e]

-- Necessary fibre test: crushing a raw disk survives in the final composite.
theorem same_disk_same_composite
    {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    {Q X₂ Y : Type} [MetricSpace Q] [TopologicalSpace X₂]
    (π : Ambient → Q) (α₂ : ↥(π '' coreK) → X₂) (α₃ : X₂ → Y)
    (h₂ : IsDiskQuotient P θ π α₂) {e : List Bool} {p : List Step} (hp : p ∈ P e)
    (x y : ↥coreK) (hx : (x : Ambient) ∈ placedDisk p (θ e p))
    (hy : (y : Ambient) ∈ placedDisk p (θ e p)) :
    α₃ (α₂ (restrictPiece π coreK x)) = α₃ (α₂ (restrictPiece π coreK y)) := by
  apply congrArg α₃
  exact (h₂.2.2 _ _).2 (Or.inr ⟨e, p, hp, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩)

-- Necessary fibre test: the closed hole, including its end faces, survives too.
theorem same_hole_same_composite
    {P : List Bool → Set (List Step)} {Q X₂ Y : Type} [MetricSpace Q]
    [TopologicalSpace X₂] [TopologicalSpace Y]
    (π : Ambient → Q) (α₂ : ↥(π '' coreK) → X₂) (α₃ : X₂ → Y)
    (h₃ : IsHoleQuotient P π α₂ α₃) {e : List Bool} {p : List Step} (hp : p ∈ P e)
    (x y : ↥coreK) (hx : (x : Ambient) ∈ closedHole e p) (hy : (y : Ambient) ∈ closedHole e p) :
    α₃ (α₂ (restrictPiece π coreK x)) = α₃ (α₂ (restrictPiece π coreK y)) := by
  exact (h₃.2.2 _ _).2 (Or.inr ⟨e, p, hp,
    ⟨restrictPiece π coreK x, ⟨x, hx, rfl⟩, rfl⟩,
    ⟨restrictPiece π coreK y, ⟨y, hy, rfl⟩, rfl⟩⟩)

-- Only the compact minimum step of localization; not the localization target.
theorem majorant_has_core_bound (η : Ambient → ℝ) (hc : Continuous η)
    (hp : ∀ x, 0 < η x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ coreK, δ ≤ η x := by
  have hne : coreK.Nonempty := ⟨(0, 0, 0), by
    change (0 : ℝ) ∈ Icc (-1 : ℝ) 2 ∧ ‖(0 : ℂ)‖ ≤ 3
    norm_num⟩
  obtain ⟨x, _, hmin⟩ := isCompact_coreK.exists_isMinOn hne hc.continuousOn
  exact ⟨η x, hp x, fun y hy => hmin hy⟩

#print axioms common_geometric_inputs_inhabited
#print axioms same_disk_same_composite
#print axioms same_hole_same_composite
#print axioms majorant_has_core_bound
end Poincare4D.IdealWholeModel.Review
