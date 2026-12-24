import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_1FineScale4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled reduction of Proposition 16.1 to the Stage 3 completion

The extra radius subdivision below the filling scale pays for excising the
closed outer halves of the Whitney collars. The remaining geometric input
is a compatible clean Stage 3 output with a certificate for the collar
charts, framing pushout, product tubes and private Whitney core points.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff

/-- Radius at which the Proposition 16.1 complement is required to fill loops,
including the loss for collar excision. -/
def p1aRebasedOuterRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega))
    5 (by omega)) 2 (by omega)

/-- Radius for the final clean Stage 3 families. -/
def p1aFineStage3Radius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius
    (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
    3 (by omega)

/-- Radius for the balanced Stage 2 families, leaving headroom for Stage 3. -/
def p1aBalancedRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (p1aFineStage3Radius η_fill) 8 (by omega)

/-- Input radius for the Stage 2 tubing procedure. -/
def p1aGeometricRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (p1aBalancedRadius η_fill) 8 (by omega)

lemma p1aFineStage3Radius_le_outer (η_fill : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius η_fill t ≤ p1aRebasedOuterRadius η_fill t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (gropeHeightRaisingRadius_le_self _ t))

lemma p1aFineStage3Radius_le_pipe (η_fill : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius η_fill t ≤
      chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t :=
  (p1aFineStage3Radius_le_outer η_fill t).trans
    (chainControlRadius_le_self _ (by omega) t)

lemma p1aGeometricRadius_le_outer (η_fill : ControlRadius) (t : HalfLine) :
    p1aGeometricRadius η_fill t ≤ p1aRebasedOuterRadius η_fill t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (p1aFineStage3Radius_le_outer η_fill t))

/-- The particular geometric certificates needed to pass from clean Stage 3
families to the fine-scale output. These certificates are demanded of the
chosen clean families, not of arbitrary elements of the weaker
`Stage3CleanDualOutput` structure. -/
structure Stage3FineScaleProp16Certificate
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (η_fill : ControlRadius) where
  pushTubes : S.Stage3FramingPushoutTubes
  charts : S.OuterCollarMatchesTwistedModel
  collarTubes : ∀ k, (S.outerCollar k).ClosedHalfTube
  tubesPairwise : Pairwise (Disjoint on fun k => Set.range (collarTubes k).map)
  tubesLocallyFinite : LocallyFinite (fun k => Set.range (collarTubes k).map)
  center : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), p.2.1 = 0 →
    (collarTubes k).map p ∈ stage3WhitneyObstacle P S.F'
  ray : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
    (collarTubes k).map p ∉ stage3WhitneyObstacle P S.F' →
    (collarTubes k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F'
  tubesSmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
    (Set.range (collarTubes k).map)
  q : S.κ → M
  q_core : ∀ k, q k ∈ Set.range (S.whitney k).core
  q_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core

/-- Residual global Stage 3 geometric construction: the locally finite Stage 2
families must admit clean duals and Whitney collars satisfying the certificates
used by the radial-excision and fixed-chart gluing procedures. -/
def P1AStage3CompletionHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (_S2 : Stage2BalancedDETData P (p1aBalancedRadius η_fill)),
    ∃ S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill),
      Nonempty (Stage3FineScaleProp16Certificate S η_fill)

/-- At the rebased radii a certified Stage 3 family yields the controlled
Proposition 16.1 output and the two finer diameter bounds needed by Stage 4. -/
theorem exists_p1aFineProp16Output_of_stage3
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill))
    (C : Stage3FineScaleProp16Certificate S η_fill) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier) := by
  exact exists_twoScale_prop16_1_output_fine_of_stage3 S
    (p1aFineStage3Radius_le_outer η_fill) (fun _ => le_rfl)
    C.pushTubes C.charts C.collarTubes C.tubesPairwise C.tubesLocallyFinite
    C.center C.ray C.tubesSmall
    (p1aFineStage3Radius_le_pipe η_fill) (p1aGeometricRadius_le_outer η_fill)
    (fun _ => le_rfl) C.q C.q_core C.q_clean

/-- General position and simultaneous Stage 2 tubing are discharged. Only the
global Stage 3 completion remains to obtain a fine-scale Proposition 16.1
output. -/
theorem exists_p1aFineProp16Output
    (hStage3 : P1AStage3CompletionHyp) (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier) := by
  obtain ⟨S1⟩ := stage1_generic_position_det_input P P.orient.chartSign_locallyConstant
  obtain ⟨S2⟩ := stage2_tube_disc_intersections_into_duals
    (δ_3 := p1aBalancedRadius η_fill) (fun _ => le_rfl) P S1
  obtain ⟨S, ⟨C⟩⟩ := hStage3 η_fill P S2
  exact exists_p1aFineProp16Output_of_stage3 η_fill S C

/-- Inf-convolution evaluates a radius which is constant in its argument
exactly, not just up to a pointwise inequality. -/
lemma chainControlRadius_of_constant_value (ε : ControlRadius) (c : ℝ)
    (hc : ∀ t : HalfLine, ε t = c) {N : ℕ} (hN : 1 ≤ N) (t : HalfLine) :
    chainControlRadius ε N hN t = c / (4 * (N : ℝ)) := by
  apply le_antisymm
  · simpa only [hc] using chainControlRadius_le ε hN t
  · unfold chainControlRadius lipschitzControlRadius
    change c / (4 * (N : ℝ)) ≤ infConvFun ε (4 * (N : ℝ)) (1 / (4 * (N : ℝ))) t
    unfold infConvFun
    refine le_ciInf fun z => ?_
    change c / (4 * (N : ℝ)) ≤ ε z / (4 * (N : ℝ)) + (1 / (4 * (N : ℝ))) * dist t z
    rw [hc z]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) dist_nonneg)

/-- The old outer-radius expression violates the current collar-excision
assembler's loop-scale bound at the constant radius one (audit N3). This
does not assert that the frozen existence proposition itself is false. -/
lemma p1a_old_outerRadius_not_le_rebased :
    ¬ ∀ η_fill : ControlRadius, ∀ t : HalfLine,
      chainControlRadius (chainControlRadius η_fill 5 (by omega)) 2 (by omega) t ≤
        p1aRebasedOuterRadius η_fill t := by
  intro h
  let η : ControlRadius := constControlRadius 1 (by norm_num)
  let t : HalfLine := ⟨0, le_rfl⟩
  have hη : ∀ x : HalfLine, η x = 1 := fun _ => rfl
  have h5 : ∀ x : HalfLine, chainControlRadius η 5 (by omega) x = 1 / 20 := by
    intro x
    rw [chainControlRadius_of_constant_value η 1 hη]
    norm_num
  have h3 : ∀ x : HalfLine, chainControlRadius η 3 (by omega) x = 1 / 12 := by
    intro x
    rw [chainControlRadius_of_constant_value η 1 hη]
    norm_num
  have h35 : ∀ x : HalfLine,
      chainControlRadius (chainControlRadius η 3 (by omega)) 5 (by omega) x = 1 / 240 := by
    intro x
    rw [chainControlRadius_of_constant_value _ (1 / 12) h3]
    norm_num
  have hbad := h η t
  unfold p1aRebasedOuterRadius at hbad
  rw [chainControlRadius_of_constant_value _ (1 / 20) h5,
    chainControlRadius_of_constant_value _ (1 / 240) h35] at hbad
  norm_num at hbad

#print axioms exists_p1aFineProp16Output_of_stage3
#print axioms exists_p1aFineProp16Output
#print axioms p1a_old_outerRadius_not_le_rebased

end Poincare4DModern.Core
