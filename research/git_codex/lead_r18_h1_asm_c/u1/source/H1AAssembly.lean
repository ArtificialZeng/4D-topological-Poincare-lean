import I4VCloseI4
import I3WConclusion
import I5XCircleClosure
import H345MasterR4

/-!
# H1 Closed Frame Assembly and Master Frame H1 Discharge (`H1AAssembly`)

Unites the accepted proofs of I3 (`I3W.i3GeometryW_holds`), I4 (`I4V.i4GeometryWR22_holds` and
`I4V.exists_anchored_i4_closed`), and I5 (`I5X.i5GeometryW_holds`) with the R4 master frame
(`H345.OwnH1LeavesR22` and `H345.poincare_of_all_named_leaves_R4`).
-/

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1A

open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle
open OriginalCountableMorseDecomposition Section10Skeleton
open Poincare4D.H2F Poincare4D.H345 Poincare4D.H345.R4

/-- T1: Unconditional anchored `H1Target` on every Type-0 homotopy 4-sphere `(M, h, p)`. -/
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
  exact ⟨c, hc, U, R, init, meets, hasm (I3W.i3GeometryW_holds R) (I5X.i5GeometryW_holds R)⟩

/-- T2: Unconditional closure of `OwnH1LeavesR22` across all own realizations. -/
theorem ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22 := by
  intro N _ _ _ _h p c hc U seed
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
  exact ⟨I3W.i3GeometryW_holds (H1F.anchoredOriginalRealization seed),
    I4V.i4GeometryWR22_holds (H1F.anchoredOriginalRealization seed),
    I5X.i5GeometryW_holds (H1F.anchoredOriginalRealization seed)⟩

universe u

/-- T3: Master frame R4 endpoint with `OwnH1LeavesR22` discharged. -/
theorem poincare_of_named_leaves_R4_h1_closed (LabelsAdmissible : Diagram106Labels → Prop)
    (labels : Diagram106Labels) (_labels : LabelsAdmissible labels)
    (K : H3Policy labels) (h2 : OwnH2LeavesR2 labels)
    (h345 : OwnH345LeavesR4 K) (h67 : OwnH67LeavesR4 K) : H9Target.{u} :=
  poincare_of_all_named_leaves_R4 LabelsAdmissible labels _labels K
    ownH1LeavesR22_holds h2 h345 h67

end Poincare4D.H1A
