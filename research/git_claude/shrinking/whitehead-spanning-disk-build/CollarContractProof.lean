import WhiteheadSpanningDiskTubeCollar

/-!
Typed contract for CL-WHITEHEAD-TUBE-PREIMAGE, completed milestone (root's shape from `NEXT-CONSUMER-PROPOSAL.md`,
plus the extra conjunct that `τ` keeps the source angle). A `Prop`-valued definition only: no proof, no `sorry`.
Not imported by any module.
-/

open Poincare4D.BingShrinking Poincare4D.BingShrinking.Whitehead

/-- The collar annulus of the original clasp disk over the original tube of source radius `R`. -/
def CollarPatternContract (R : ℝ) : Prop :=
  ∃ (c : Real.Angle × Set.Icc (0 : ℝ) 1 → ℝ × ℝ) (τ : Real.Angle × Set.Icc (0 : ℝ) 1 → Real.Angle × ℂ),
    Topology.IsEmbedding c ∧ Continuous τ ∧
    Set.range c ⊆ spanDomain ∧
    c '' {p | (p.2 : ℝ) = 0} = spanEdge ∧
    (∀ p, spanMap (c p) = tubeChart (τ p)) ∧
    (∀ p, (τ p).1 = p.1) ∧
    (∀ p, ‖(τ p).2‖ ≤ R) ∧
    (∀ p, (p.2 : ℝ) = 0 → τ p = (p.1, 0)) ∧
    (∀ p, (p.2 : ℝ) = 1 → ‖(τ p).2‖ = R) ∧
    (spanDomain ∩ spanMap ⁻¹' spanClosedTube R = Set.range c ∪ spanHatchLow R ∪ spanHatchHigh R) ∧
    Disjoint (Set.range c) (spanHatchLow R) ∧
    Disjoint (Set.range c) (spanHatchHigh R) ∧
    Disjoint (spanHatchLow R) (spanHatchHigh R)

/-- The theorem to be proved: every radius `0 < R ≤ 1` (the proof will in fact cover `0 < R ≤ 2`). -/
def CollarPatternTarget : Prop := ∀ R : ℝ, 0 < R → R ≤ 1 → CollarPatternContract R

/-- The typed contract holds (for every `0 < R ≤ 1`; the theorem covers `0 < R ≤ 2`). -/
theorem collarPatternTarget_holds : CollarPatternTarget := fun R hR hR1 =>
  exists_original_tube_collar_pattern R hR (by linarith)

#print axioms collarPatternTarget_holds
