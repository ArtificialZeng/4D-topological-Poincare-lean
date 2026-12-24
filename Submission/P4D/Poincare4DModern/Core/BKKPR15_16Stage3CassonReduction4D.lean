import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3GlobalIteration4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4FineScaleReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Separate the controlled Casson iteration from the Whitney family construction

The original Stage 3 residual is factored through the finalized framed
disc/sphere families. The Casson stage starts at the actual Stage 2 families
and leaves a smaller radius than the final Whitney-disc stage.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Intermediate Casson radius, reserving headroom for the subsequently
constructed disc–disc Whitney family. -/
def p1aCassonRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (p1aFineStage3Radius η_fill) 2 (by omega)

lemma p1aBalancedRadius_le_casson (η_fill : ControlRadius) (t : HalfLine) :
    p1aBalancedRadius η_fill t ≤ p1aCassonRadius η_fill t := by
  unfold p1aBalancedRadius p1aCassonRadius chainControlRadius lipschitzControlRadius
  change infConvFun (p1aFineStage3Radius η_fill) (4 * ((8 : ℕ) : ℝ))
      (1 / (4 * ((8 : ℕ) : ℝ))) t ≤
    infConvFun (p1aFineStage3Radius η_fill) (4 * ((2 : ℕ) : ℝ))
      (1 / (4 * ((2 : ℕ) : ℝ))) t
  simp only [Nat.cast_ofNat, show (4 : ℝ) * 8 = 32 by norm_num,
    show (4 : ℝ) * 2 = 8 by norm_num]
  conv_rhs => unfold infConvFun
  refine le_ciInf fun z => ?_
  refine (infConvFun_le (p1aFineStage3Radius η_fill)
    (C := 32) (L := 1 / 32) (by norm_num) (by norm_num) t z).trans ?_
  change (p1aFineStage3Radius η_fill) z / 32 + (1 / 32 : ℝ) * dist t z ≤
    (p1aFineStage3Radius η_fill) z / 8 + (1 / 8 : ℝ) * dist t z
  linarith [(p1aFineStage3Radius η_fill).pos z, dist_nonneg (x := t) (y := z)]

section Weaken

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Change only the diameter bounds of the Stage 2 framed families. -/
def Stage2BalancedDETData.weakenForCasson (S : Stage2BalancedDETData P δ)
    (h : ∀ t : HalfLine, δ t ≤ δ' t) : Stage2BalancedDETData P δ' where
  F₁ := S.F₁
  G₁ := S.G₁
  F₁_small := fun i => hasControlDiameter_mono_radius h (S.F₁_small i)
  G₁_small := fun i => hasControlDiameter_mono_radius h (S.G₁_small i)
  FG_lf := S.FG_lf
  F₁_int_disj_bdy := S.F₁_int_disj_bdy
  F₁_disj_bdy_ne := S.F₁_disj_bdy_ne
  G₁_disj_bdy := S.G₁_disj_bdy
  F₁_bij := S.F₁_bij
  G₁_bij := S.G₁_bij
  F₁_dp_open := S.F₁_dp_open
  FG_transv := S.FG_transv
  GG_ne_transv := S.GG_ne_transv
  GG_self_transv := S.GG_self_transv
  FF_ne_transv := S.FF_ne_transv
  FF_self_transv := S.FF_self_transv
  FF_ne_balanced := S.FF_ne_balanced
  FF_self_balanced := S.FF_self_balanced
  diag_dual_pt := S.diag_dual_pt
  diag_dual_pt_pos := S.diag_dual_pt_pos
  diag_rest_balanced := S.diag_rest_balanced
  off_diag_balanced := S.off_diag_balanced
  dual_off_diag_balanced := S.dual_off_diag_balanced
  dual_self_balanced := S.dual_self_balanced
  no_triple := S.no_triple

end Weaken

/-- Remaining controlled geometric Casson step: choose the support blocks,
compact envelopes, invariants and one-step move rule for the Stage 2 data.
Exact stabilization and transfer to the final clean families are proved
separately in the global iteration module. -/
def P1ACassonIterationHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (S2 : Stage2BalancedDETData P (p1aBalancedRadius η_fill)),
    Nonempty (Stage3CassonIterationPlan
      (S2.weakenForCasson (p1aBalancedRadius_le_casson η_fill)))

/-- Remaining second Whitney family: build the pairing and framed Whitney
discs/collars and the fine-scale certificate, on the already clean disc
and geometric dual families. The cores are held fixed; the framings may
be thinned/reparametrized to fit the collar charts. -/
def P1AWhitneyCompletionHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aCassonRadius η_fill)),
    ∃ S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill),
      (∀ i, (S.F' i).core = (A.F i).core) ∧
      (∀ i, (S.G' i).core = (A.G i).core) ∧
      Nonempty (Stage3FineScaleProp16Certificate S η_fill)

/-- The two residuals suffice for the certified Stage 3 stage of P1A.
No smooth geometric construction is hidden in the stabilization theorem. -/
theorem p1aStage3Completion_of_casson_and_whitney
    (hcasson : P1ACassonIterationHyp) (hwhitney : P1AWhitneyCompletionHyp) :
    P1AStage3CompletionHyp := by
  intro η_fill M _ _ _ _ r K ι P S2
  obtain ⟨Q⟩ := hcasson η_fill P S2
  obtain ⟨A⟩ := stage3_casson_geometric_of_iteration_plan
    (S2.weakenForCasson (p1aBalancedRadius_le_casson η_fill)) Q
  obtain ⟨S, _, _, C⟩ := hwhitney η_fill P A
  exact ⟨S, C⟩

#print axioms p1aStage3Completion_of_casson_and_whitney

end Poincare4DModern.Core
