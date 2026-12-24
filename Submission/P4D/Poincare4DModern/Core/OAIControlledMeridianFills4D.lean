import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIControlledInessential4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled simultaneous disk fills on arbitrary families of loops
anchored to the same grope carrier. This supplies the diameter bound
for a common enlarged support without asserting disjointness. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold

/-- Every loop in A lying in the controlled exterior admits a disk
extension there, and the whole (even infinite) family of extensions
together with A obeys one common control diameter using the star-union
estimate. The fillings are anchored by their prescribed boundaries. -/
theorem exists_controlled_starFills
    {M : Type} [TopologicalSpace M]
    {r : M → HalfLine} {A V : Set M} {δ η ε : ControlRadius}
    (hfill : IsDeltaEtaOneConnected (fun x : V => r x.1) δ η)
    (hAδ : HasControlDiameter r δ A)
    (hAε : HasControlDiameter r (chainControlRadius ε 3 (by omega)) A)
    (hη : ∀ t, η t ≤ chainControlRadius ε 3 (by omega) t)
    {J : Type} (γ : J → C(BoundaryS1,M))
    (hγA : ∀ j, range (γ j) ⊆ A)
    (hγV : ∀ j, range (γ j) ⊆ V) :
    ∃ F : J → C(ClosedD2,M),
      (∀ j z, F j (boundaryS1ToD2 z) = γ j z) ∧
      (∀ j, range (F j) ⊆ V) ∧
      (∀ j, HasControlDiameter r η (range (F j))) ∧
      HasControlDiameter r ε (A ∪ ⋃ j, range (F j)) := by
  have hone (j : J) :
      ∃ F : C(ClosedD2,M),
        (∀ z, F (boundaryS1ToD2 z) = γ j z) ∧ range F ⊆ V ∧
        HasControlDiameter r η (range F) := by
    let γV : C(BoundaryS1,V) :=
      ⟨fun z => ⟨γ j z,hγV j ⟨z,rfl⟩⟩, (γ j).continuous.subtype_mk _⟩
    have hsmall : HasControlDiameter (fun x : V => r x.1) δ (range γV) := by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact hAδ _ (hγA j ⟨x,rfl⟩) _ (hγA j ⟨y,rfl⟩)
    obtain ⟨D,hD,hDs⟩ := hfill γV hsmall
    let F : C(ClosedD2,M) := ⟨fun z => (D z).1,continuous_subtype_val.comp D.continuous⟩
    refine ⟨F,fun z => congrArg Subtype.val (hD z),?_,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (D z).2
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact hDs (D x) ⟨x,rfl⟩ (D y) ⟨y,rfl⟩
  choose F hbdy hFV hFη using hone
  refine ⟨F,hbdy,hFV,hFη,hasControlDiameter_star_union hAε
    (fun j => hasControlDiameter_mono_radius hη (hFη j)) ?_⟩
  intro j
  exact ⟨γ j basePointS1,hγA j ⟨basePointS1,rfl⟩,
    ⟨boundaryS1ToD2 basePointS1,hbdy j basePointS1⟩⟩

/-- At the actual rebased scales the entire family of second-layer
continuous fillers (before the required geometric separation) can be
supported in a common set of diameter ε_T, with original N₀ and
all obstacle-avoiding disk images contained. -/
theorem exists_secondLayer_controlledFills
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (ε_T : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P
      (chainControlRadius
        (chainControlRadius (chainControlRadius
          (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) 3 (by omega))
          5 (by omega)) 2 (by omega))
      (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)))
    (N₀ : OG.κ → Set M)
    (hsmall : ∀ k, HasControlDiameter r
      (gropeHeightRaisingRadius
        (chainControlRadius
          (chainControlRadius (chainControlRadius
            (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) 3 (by omega))
            5 (by omega)) 2 (by omega))) (N₀ k))
    (k : OG.κ) {J : Type} (γ : J → C(BoundaryS1,M))
    (hγN : ∀ j, range (γ j) ⊆ N₀ k)
    (hγV : ∀ j, range (γ j) ⊆ OG.obstacleWExtᶜ) :
    ∃ F : J → C(ClosedD2,M),
      (∀ j z, F j (boundaryS1ToD2 z) = γ j z) ∧
      (∀ j, range (F j) ⊆ OG.obstacleWExtᶜ) ∧
      HasControlDiameter r ε_T (N₀ k ∪ ⋃ j, range (F j)) := by
  let ε₁ := chainControlRadius ε_T 3 (by omega)
  let η_fill := chainControlRadius ε₁ 4 (by omega)
  let η₀ := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
  let δ_out := chainControlRadius η₀ 2 (by omega)
  have hN : HasControlDiameter r δ_out (N₀ k) :=
    hasControlDiameter_mono_radius (gropeHeightRaisingRadius_le_self _) (hsmall k)
  have hδε (t : HalfLine) : δ_out t ≤ ε₁ t :=
    (chainControlRadius_le_self η₀ (by omega) t).trans
      ((chainControlRadius_le_self (chainControlRadius η_fill 3 (by omega)) (by omega) t).trans
        ((chainControlRadius_le_self η_fill (by omega) t).trans
          (chainControlRadius_le_self ε₁ (by omega) t)))
  obtain ⟨F,hbdy,hV,_,hF⟩ := exists_controlled_starFills OG.one_connected_compl_eta
    hN (hasControlDiameter_mono_radius hδε hN)
    (chainControlRadius_le_self ε₁ (by omega)) γ hγN hγV
  exact ⟨F,hbdy,hV,hF⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_controlled_starFills
#print axioms Poincare4DModern.Core.exists_secondLayer_controlledFills
