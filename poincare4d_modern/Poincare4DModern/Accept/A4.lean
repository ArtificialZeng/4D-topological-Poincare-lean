import Poincare4DModern.Core.BKKPR15_16_A4_PreparedObstruction4D
import Poincare4DModern.Core.BKKPR15_16_A4_Refutation4D
import Poincare4DModern.Core.BKKPR15_16_A4_RelativeExcision4D
import Poincare4DModern.Core.BKKPR15_16_A4_DiscWhitneyFamily4D
import Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D

/-!
# W2-A4 Acceptance File (DET Pillar A — Whitney Completion Refutations & Compiled Engines)

Exports the unconditionally compiled deliverables of helper lane W2-A4 as of the LEAD Decision 18
project pause. The adopted replacement residual `P1AWhitneyCompletionHyp_piece`
(`Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126`) remains OPEN and is NOT claimed closed here.

1. `a4_refuted_prepared : ¬ Poincare4DModern.Core.P1AWhitneyCompletionHyp_prepared`
   — Unconditional compiled refutation of the original target (`BKKPR15_16Stage4PreparedReduction4D.lean:364`).
2. `a4_refuted_fineTorus : ¬ Poincare4DModern.Core.P1AWhitneyCompletionHyp_fineTorus`
   — Unconditional compiled refutation of the Continuation-1 target (`BKKPR15_16Stage4V3FineInput4D.lean:103`).
3. `a4_prepared_disjoint_distinct_disc_cores`
   — Structural obstruction: any `P1APreparedStage3Output` forces pairwise-disjoint distinct disc cores.
4. `a4_relativeCollarExcision_of_modelCharts`
   — Unconditional `P1ARelativeCollarExcision` constructor from local thin-collar model charts
     (answering the relative-excision obstruction via `a4ModelRetract`/`a4ModelPush`).
5. `a4_disc_framedWhitney_family`
   — Global locally finite controlled disc–disc framed Whitney disc family at the exact piece scales
     of `P1AWhitneyCompletionHyp_piece`.
6. `a4_liftCliffordModel`
   — Universal smooth genus-1 punctured Clifford torus stage with puncture disc and globally embedded
     disjoint flat-core shifted meridians inside any `SmoothChart4D M K` with `4 * C.scale < C.radius`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Unconditional compiled refutation of the original prepared Whitney completion target
`P1AWhitneyCompletionHyp_prepared` (`Core/BKKPR15_16Stage4PreparedReduction4D.lean:364`). -/
theorem a4_refuted_prepared : ¬ Poincare4DModern.Core.P1AWhitneyCompletionHyp_prepared :=
  Poincare4DModern.Core.not_p1aWhitneyCompletionHyp_prepared

/-- Unconditional compiled refutation of the Continuation-1 V3 fine-torus target
`P1AWhitneyCompletionHyp_fineTorus` (`Core/BKKPR15_16Stage4V3FineInput4D.lean:103`). -/
theorem a4_refuted_fineTorus : ¬ Poincare4DModern.Core.P1AWhitneyCompletionHyp_fineTorus :=
  Poincare4DModern.Core.not_p1aWhitneyCompletionHyp_fineTorus

/-- Structural obstruction theorem underlying both refutations: every `P1APreparedStage3Output`
has pairwise-disjoint distinct disc cores. -/
theorem a4_prepared_disjoint_distinct_disc_cores
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} [Countable ι]
    {η_fill : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) {i j : ι} (hij : i ≠ j) :
    Disjoint (Set.range (Q.S.F' i).core) (Set.range (Q.S.F' j).core) :=
  Poincare4DModern.Core.preparedStage3Output_disjoint_distinct_disc_cores Q hij

/-- General `P1ARelativeCollarExcision` constructor from locally finite pairwise-disjoint thin
collar model charts (`a4CubeOpen (1 + δ k)` matching `(B k, A ∩ U k)` to `(a4CubeBox 1, a4ModelObstacle)`). -/
def a4_relativeCollarExcision_of_modelCharts
    {M : Type} [MetricSpace M] {κ : Type}
    {B : κ → Set M} {r : M → HalfLine} {η_fill : ControlRadius} {A : Set M}
    (U : κ → Set M) (U_open : ∀ k, IsOpen (U k))
    (U_lf : LocallyFinite U) (U_pw : Pairwise (Function.onFun Disjoint U))
    (contains : ∀ k, B k ⊆ U k)
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k))
    (δ : κ → ℝ) (hδ : ∀ k, 0 < δ k)
    (e : ∀ k, U k ≃ₜ a4CubeOpen (1 + δ k))
    (heB : ∀ k (x : U k), x.1 ∈ B k ↔ (e k x).1 ∈ a4CubeBox 1)
    (heA : ∀ k (x : U k), x.1 ∈ A ↔ (e k x).1 ∈ a4ModelObstacle) :
    P1ARelativeCollarExcision B r η_fill A :=
  Poincare4DModern.Core.p1aRelativeCollarExcision_of_modelCharts_A4
    U U_open U_lf U_pw contains small δ hδ e heB heA

/-- Global locally finite controlled disc–disc framed Whitney disc family at the exact piece scales
of `P1AWhitneyCompletionHyp_piece`. -/
theorem a4_disc_framedWhitney_family
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} [Countable ι]
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (D : Stage3DiscWhitneyArcs_A4 A) (N : D.κ → Set M)
      (b : D.κ → Bool) (ρ_c : D.κ → ℝ) (Φ_col : D.κ → Euc4 → M)
      (W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
        (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k)),
      (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, Disjoint (N k) ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)) ∧
      Pairwise (Function.onFun Disjoint N) ∧ LocallyFinite N ∧
      (∀ k, 0 < ρ_c k ∧ ρ_c k < 1 / 4) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col k)
        (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, Set.InjOn (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col k z) ∘ Φ_col k) z)) ∧
      (∀ k, Φ_col k '' Metric.thickening (ρ_c k) parabLensBdry4D ⊆ interior (N k)) ∧
      (∀ (k : D.κ) (s t : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k (b k) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ (k : D.κ) (t s : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) :=
  Poincare4DModern.Core.exists_stage3_disc_framedWhitney_family_A4 A

/-- Universal smooth genus-1 punctured Clifford torus stage with complementary puncture disc and
globally embedded disjoint flat-core shifted meridians inside any `SmoothChart4D M K`
with `4 * C.scale < C.radius`. -/
def a4_liftCliffordModel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) (hKObs : K ⊆ Obs)
    (hObsBody : Disjoint (C.scaledEmbed '' a4ModelStage.toThickened.thickening) Obs)
    (hObsPunc : Disjoint (C.scaledEmbed '' Set.range a4ModelPuncture.framing) Obs) :
    LiftedCliffordModel_A4 C hKObs :=
  Poincare4DModern.Core.a4LiftCliffordModel C hR hKObs hObsBody hObsPunc

#print axioms a4_refuted_prepared
#print axioms a4_refuted_fineTorus
#print axioms a4_prepared_disjoint_distinct_disc_cores
#print axioms a4_relativeCollarExcision_of_modelCharts
#print axioms a4_disc_framedWhitney_family
#print axioms a4_liftCliffordModel

end Poincare4DModern.Accept
