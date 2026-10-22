import IncomingMarking
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-INDEXTHREE-INCOMING-MARKING (contract `d59f79b22`).

It audits ALL declarations, including private and generated ones, in the two new owned modules and the owned
predecessors `PointwiseCrossingTarget`/`PointwiseCrossing` (re-audited in this environment). It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration.

The examples are expanded raw consumers of the frozen target (`5bd5dc3ff`, hash `38aeda71…`). From ORIGINAL data at an
ACTUAL index-three point and ANY `η > 0` they give ONE `CommonCrossing C₃` and a parameter homeomorphism `Θ` of the
entire incoming face onto `S² × closedBall 0 κᵢₙ`. For EVERY parameter `w`, the cell copy at `Θ⁻¹ w` IS the lower copy
of the literal original-chart point `χ(√(‖n‖² + b/2) • m, n)` at the lower cut, and `C₃.homeo` agrees on both. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IncomingMarkingTarget, `IncomingMarking, `PointwiseCrossingTarget, `PointwiseCrossing]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.ActualIndexThreeIncomingMarking.indexThreeIncomingTarget_holds
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.indexThreeIncomingTarget_holds
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.cut_cell_point
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.cut_cell_level
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.incoming_glue
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.incomingParameter

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology
open Poincare4D.ActualIndexThreeIncomingMarking

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    indexThreeIncomingTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  indexThreeIncomingTarget_holds

/-- From ORIGINAL data at the ACTUAL index-three point and ANY `η > 0`:
- ONE `CommonCrossing C₃` with `ρ ≤ η`;
- the ORIGINAL incoming radius `κᵢₙ = R·s > 0`;
- a homeomorphism `Θ` of the entire incoming face onto `S² × closedBall 0 κᵢₙ`.

For EVERY `w = (m, n)`, the literal original-chart point `χ(√(‖n‖² + b/2) • m, n)`:
- lies in the lower set, exactly at `C₃.lowerCut`;
- its lower copy IS the cell copy at `Θ⁻¹ w`, the actual gluing trace;
- `C₃.homeo` takes the same value on both.

No crossing, homeomorphism, trace, marking, flow or radial law is an input. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) {c₂ : ℝ} (G : AdjacentGap U g f₀ f₁ c₂ c)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk3 : F.interior.k p.val = 3) (η : ℝ) (hη : 0 < η) :
    ∃ (C : CommonCrossing F c η) (κ : ℝ)
      (Θ : incomingFace F c p ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ)),
      C.ρ ≤ η ∧ 0 < κ ∧
      ∀ w : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ,
        ∃ h : (F.interior.D p.val).χ (DifferentialGeometry.Topology.Morse.CellAttachment.recombine three_le_five
            (Real.sqrt (‖(w.2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + C.scales.b/2) • (w.1 : EuclideanSpace ℝ (Fin 3)))
            (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∈ C.scales.cut.lowerSet,
          g ((F.interior.D p.val).χ (DifferentialGeometry.Topology.Morse.CellAttachment.recombine three_le_five
            (Real.sqrt (‖(w.2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + C.scales.b/2) • (w.1 : EuclideanSpace ℝ (Fin 3)))
            (w.2 : EuclideanSpace ℝ (Fin (5-3))))) = C.lowerCut ∧
          C.scales.cut.cellCopy ⟨.inl p, (Θ.symm w).val⟩ = C.scales.cut.lowerCopy ⟨_, h⟩ ∧
          C.homeo (C.scales.cut.cellCopy ⟨.inl p, (Θ.symm w).val⟩) = C.homeo (C.scales.cut.lowerCopy ⟨_, h⟩) := by
  obtain ⟨C, S, -, -, hρη, -, -, -, -, -, hκ, -, -, -, hface, hlow, -, -, -, ⟨Θ, -, -, hread, hinv⟩⟩ :=
    indexThreeIncomingTarget_holds A₀ F hends c hc G p hk3 η hη
  refine ⟨C, _, Θ, hρη, hκ, fun w => ?_⟩
  have hpt := hread (Θ.symm w)
  rw [Homeomorph.apply_symm_apply] at hpt
  have hq := (Θ.symm w).property
  have hmem := (hface _).1 hq
  rw [hpt] at hmem
  have hg := hlow _ hq
  rw [hpt] at hg
  have hglue := (hinv w hmem).symm
  exact ⟨hmem, hg, hglue, congrArg C.homeo hglue⟩
