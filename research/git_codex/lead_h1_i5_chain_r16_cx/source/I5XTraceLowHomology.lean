import I5XTraceSide
import I5XTraceRetract
import I5XBallLowHomology

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private theorem relativeTrace_of_disk {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace Z] [T2Space Z] {T A S : Set Z}
    (hT : IsClosed T) (hA : IsClosed A) (hS : IsClosed S) (hs : T ∩ S ⊆ A)
    (f : E → Z) (hf : Continuous f) (hi : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ (A ∪ S)ᶜ)
    (hR : SetRetract T (A ∪ f '' closedBall 0 1))
    (k : ℕ) (hBall : Subsingleton (integralRelativeHomology k (puncturedOpenBallInBall E))) :
    Subsingleton (relH k (T ∪ S) (A ∪ S)) := by
  have heq : (A ∪ f '' closedBall 0 1) ∪ S = diskUnion (A ∪ S) f := by
    ext w
    simp [diskUnion, or_assoc, or_left_comm, or_comm]
  have hre := setRetract_union_closed hT hS (hs.trans subset_union_left) hR
  rw [heq] at hre
  exact relativeSubsingleton_of_setRetract hre subset_union_left k
    (relativeSubsingleton_of_actualAdjunction _ (hA.union hS) f hf hi
      (hb.trans subset_union_left) hd k hBall)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem tradeTraceLowHomologyTarget_holds : tradeTraceLowHomologyTarget U := by
  intro n B X N mode M Res
  let S := paritySection n X
  let T := trace mode X Res.tail
  have hS := closed_paritySection (neat_isClosed N) n
  have hside := trade_trace_inter_parity_subset n M Res
  have hdisj := disjoint_interior_paritySection n X
  cases mode with
  | attach =>
    let g : CocoreR2 Res.tail T M.support .interior 2 := Res.cocore 0
    have hT : IsClosed T := Res.closed.inter isOpen_interior.isClosed_compl
    have hunion : (⋃ i, (Res.cocore i).set) = g.map '' closedBall 0 1 := by
      ext w
      constructor
      · intro hw
        obtain ⟨i, hi⟩ := mem_iUnion.mp hw
        have he : i = 0 := Subsingleton.elim _ _
        subst i
        exact hi
      · intro hw
        exact mem_iUnion.mpr ⟨0, hw⟩
    have hr : SetRetract T (frontier Res.tail ∪ g.map '' closedBall 0 1) := by
      apply setRetract_of_stratRetract (U := U)
      rw [← hunion]
      exact Res.retract_cocore
    have hb : g.map '' sphere 0 1 ⊆ frontier Res.tail := by
      rintro _ ⟨z, hz, rfl⟩
      exact g.boundary (mem_image_of_mem _ ⟨hz, sphere_subset_closedBall hz⟩)
    have hd : g.map '' ball 0 1 ⊆ (frontier Res.tail ∪ S)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (hw | hw)
      · exact (g.inside (mem_image_of_mem _ ⟨hz, ball_subset_closedBall hz⟩)).2 hw
      · exact disjoint_left.mp hdisj (g.in_stratum (mem_image_of_mem _ (ball_subset_closedBall hz))) hw
    exact relativeTrace_of_disk hT isClosed_frontier hS hside g.map g.continuous g.injOn hb hd hr
      2 puncturedOpenBall_relativeH2
  | subtract =>
    let f := M.core.core
    have hT : IsClosed T := (neat_isClosed N).inter isOpen_interior.isClosed_compl
    have hunion : (⋃ i, (M.sites i).disk) = f '' closedBall 0 1 := by
      change (⋃ _ : Fin 1, f '' closedBall 0 1) = f '' closedBall 0 1
      exact iUnion_const _
    have hr : SetRetract T (frontier X ∪ f '' closedBall 0 1) := by
      apply setRetract_of_stratRetract (U := U)
      rw [← hunion]
      exact Res.retract_core
    have hd : f '' ball 0 1 ⊆ (frontier X ∪ S)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (hw | hw)
      · have hz' : z ∈ closedBall 0 1 \ sphere 0 1 := by rwa [closedBall_sdiff_sphere]
        exact hw.2 (M.core.side (mem_image_of_mem f hz'))
      · exact disjoint_left.mp hdisj (M.core.in_stratum (mem_image_of_mem _ (ball_subset_closedBall hz))) hw
    exact relativeTrace_of_disk hT isClosed_frontier hS hside f M.core.smooth.continuous M.core.injOn
      M.core.attaching hd hr 1 puncturedOpenBall_relativeH1

end Poincare4D.H1.Handle.I5X
