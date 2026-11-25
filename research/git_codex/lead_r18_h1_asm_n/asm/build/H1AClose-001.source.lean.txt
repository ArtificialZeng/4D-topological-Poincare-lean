import I4VCloseI4
import I3WConclusion
import I5XCircleClosure
import H345MasterR4

/-!
# H1 Closed Assembly (`H1AClose`)

Assembles the accepted I2, I3, I4, and I5 leaves in a single environment to close
the H1 frame unconditionally and discharge the master frame's `OwnH1LeavesR22` hypothesis.

Gate roots in `Poincare4D.H1A`:
1. `exists_anchored_h1Target`
2. `ownH1LeavesR22_holds`
3. `poincare_of_named_leaves_R4_h1_closed`
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1A

open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

/-- T1: Every homotopy 4-sphere `(M, h, p)` admits an anchored original realization `R`
satisfying `H1F.InitialExhaustionMeetsSides R`, `stagesMeetFrontier R`, and `H1Target R`. -/
theorem exists_anchored_h1Target
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧ H1Target R := by
  obtain ⟨c, hc, U, R, init, meets, _, hasm⟩ := I4V.exists_anchored_i4_closed h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets,
    hasm (I3W.i3GeometryW_holds R) (I5X.i5GeometryW_holds R)⟩

/-- T2: Unconditional proof of `Poincare4D.H345.OwnH1LeavesR22` on all own realizations. -/
theorem ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22 :=
  fun N _ _ _ _h p c hc _U seed =>
    let : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
    let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
    ⟨I3W.i3GeometryW_holds (H1F.anchoredOriginalRealization seed),
      I4V.i4GeometryWR22_holds (H1F.anchoredOriginalRealization seed),
      I5X.i5GeometryW_holds (H1F.anchoredOriginalRealization seed)⟩

universe u

/-- T3: The master frame theorem `Poincare4D.H345.poincare_of_all_named_leaves_R4` with its
`OwnH1LeavesR22` hypothesis discharged unconditionally. -/
theorem poincare_of_named_leaves_R4_h1_closed
    (LabelsAdmissible : Poincare4D.H2F.Diagram106Labels → Prop)
    (labels : Poincare4D.H2F.Diagram106Labels) (_labels : LabelsAdmissible labels)
    (K : Poincare4D.H345.R4.H3Policy labels)
    (h2 : Poincare4D.H345.OwnH2LeavesR2 labels)
    (h345 : Poincare4D.H345.R4.OwnH345LeavesR4 K)
    (h67 : Poincare4D.H345.R4.OwnH67LeavesR4 K) :
    Poincare4D.Section10Skeleton.H9Target.{u} :=
  Poincare4D.H345.poincare_of_all_named_leaves_R4.{u} LabelsAdmissible labels _labels K
    ownH1LeavesR22_holds h2 h345 h67

end Poincare4D.H1A
