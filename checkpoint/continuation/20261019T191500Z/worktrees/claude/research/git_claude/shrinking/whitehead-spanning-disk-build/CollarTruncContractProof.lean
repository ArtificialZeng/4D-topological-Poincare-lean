import WhiteheadSpanningDiskCollarRetained

/-!
Typed contract for CL-WHITEHEAD-COLLAR-TRUNCATION in root's form (`COLLAR-TRUNCATION.md`, integration `970f0f34`).
`Prop`-valued definitions only: no proof, no `sorry`. Not imported by any module.
-/

noncomputable section

open Set Poincare4D.BingShrinking Poincare4D.BingShrinking.Whitehead

/-- Root's inner circle: the image of the `v = 1` slice under the collar map. -/
def ContractInnerCircle (R : ℝ) : Set (ℝ × ℝ) := collarMap R '' {p | (p.2 : ℝ) = 1}

/-- Root's retained set `δ R = (spanDomain \ collarSet R) ∪ innerCircle R`. -/
def ContractDelta (R : ℝ) : Set (ℝ × ℝ) := (spanDomain \ collarSet R) ∪ ContractInnerCircle R

/-- The inner circle as a map of the original circle parameter. -/
def ContractInnerMap (R : ℝ) (u : Real.Angle) : ℝ × ℝ := collarMap R (u, ⟨1, zero_le_one, le_rfl⟩)

def CollarTruncationContract (R : ℝ) : Prop :=
  -- the retained set is the explicit open-collar truncation
  ContractDelta R = truncDisk R ∧
  -- 1. compact, in the original capsule, homeomorphic to it; exact planar frontier and interior
  IsCompact (ContractDelta R) ∧ ContractDelta R ⊆ spanDomain ∧
  Nonempty (spanDomain ≃ₜ ContractDelta R) ∧
  frontier (ContractDelta R) = ContractInnerCircle R ∧
  interior (ContractDelta R) = ContractDelta R \ ContractInnerCircle R ∧
  -- 2. the inner circle is an embedded circle over the original core parameter at normal norm `R`
  Topology.IsEmbedding (ContractInnerMap R) ∧ Set.range (ContractInnerMap R) = ContractInnerCircle R ∧
  (∀ u : Real.Angle, spanMap (ContractInnerMap R u) = tubeChart (u, (R : ℂ) * collarNormal u)) ∧
  (∀ u : Real.Angle, ‖(R : ℂ) * collarNormal u‖ = R) ∧
  -- 3. exact residual preimage; the hatched disks are compact, interior, disjoint from each other and the boundary
  ContractDelta R ∩ spanMap ⁻¹' spanClosedTube R = ContractInnerCircle R ∪ spanHatchLow R ∪ spanHatchHigh R ∧
  IsCompact (spanHatchLow R) ∧ IsCompact (spanHatchHigh R) ∧
  spanHatchLow R ⊆ interior (ContractDelta R) ∧ spanHatchHigh R ⊆ interior (ContractDelta R) ∧
  Disjoint (spanHatchLow R) (spanHatchHigh R) ∧
  Disjoint (spanHatchLow R) (frontier (ContractDelta R)) ∧
  Disjoint (spanHatchHigh R) (frontier (ContractDelta R))

/-- The theorem to be proved, for every radius `0 < R ≤ 2`. -/
def CollarTruncationTarget : Prop := ∀ R : ℝ, 0 < R → R ≤ 2 → CollarTruncationContract R

/-- The typed contract holds for every `0 < R ≤ 2`. -/
theorem collarTruncationTarget_holds : CollarTruncationTarget := fun R hR hR2 =>
  collar_truncation_contract R hR hR2

#print axioms collarTruncationTarget_holds

end
