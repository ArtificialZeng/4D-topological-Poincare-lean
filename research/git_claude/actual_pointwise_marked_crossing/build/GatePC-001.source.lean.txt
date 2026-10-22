import PointwiseCrossing
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-POINTWISE-MARKED-CROSSING (contract `4be76998a`).

It audits ALL declarations, including private and generated ones, in the two new owned modules and the five owned
predecessor modules of `actual_free_face_level_isotopy` (re-audited in this environment). It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration.

The final examples are expanded raw consumers of the frozen targets (`ad9218a45`, hash `f9bcd779…`). From ORIGINAL data
at an ACTUAL index-two point and ANY `η > 0`, they give ONE actual `CommonCrossing F c η` and ONE band transport whose
trace `H`, composed with the inverse parameter homeomorphism, is LITERALLY the belt-tube map on `closedBall 0 κ × S²`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PointwiseCrossingTarget, `PointwiseCrossing, `RadialBandTarget, `RadialBand,
    `RadialSuspensionTarget, `RadialSuspension, `FreeFaceLevelIsotopy]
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

#check @Poincare4D.ActualPointwiseMarkedCrossing.pointwiseParameterTarget_holds
#check @Poincare4D.ActualPointwiseMarkedCrossing.pointwiseMarkedCrossingTarget_holds
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.pointwiseParameterTarget_holds
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.pointwiseMarkedCrossingTarget_holds
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.freeFaceParameter
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.belt_intertwining

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.RegularLevelSmoothTransport
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualMorseLevelSpheres Poincare4D.ActualCommonLevelPair
open Poincare4D.ActualRegularMiddleLevelBoundary DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualTubeCorrection Poincare4D.FiniteCommonCriticalAttachments
open Poincare4D.ActualPointwiseMarkedCrossing

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    pointwiseParameterTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) ∧
      pointwiseMarkedCrossingTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  ⟨pointwiseParameterTarget_holds, pointwiseMarkedCrossingTarget_holds⟩

/-- From ORIGINAL data at the ACTUAL index-two point and ANY `η > 0`:
- ONE actual `CommonCrossing F c η`, with `ρ ≤ η`, its `homeo` the composite of ONE actual suspension `S`;
- its free face at the upper cut `c + b/4`, at the EXACT same-chart radial point, positive radius² `κ²‖x‖² + b/2`;
- ONE band transport `B` and the trace `H = ψ ∘ homeo`;
- an actual homeomorphism `Θ` of the full cut free face onto `closedBall 0 κ × S²` such that, for EVERY parameter
  `w`, `H (cellCopy (Θ⁻¹ w)) = beltTubeMap D₂ w` and `H (cellCopy (Θ⁻¹ w)) = B.flow (homeo (cellCopy (Θ⁻¹ w)))`.
No crossing, homeomorphism, trace, marking, flow or radial law is an input. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) {c₃ : ℝ} (G : AdjacentGap U g f₀ f₁ c c₃)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2)
    (hdome : c+(handleRadius (indexTwoChart F p hk2))^2/2 < c₃) (η : ℝ) (hη : 0 < η) :
    ∃ (C : CommonCrossing F c η) (κ : ℝ) (hκr : κ < handleRadius (indexTwoChart F p hk2))
      (lo hi : ℝ) (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R)
      (H : C.scales.cut.adjunction ≃ₜ
        ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P))))
      (Θ : cutFreeFace F c p ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2))),
      C.ρ ≤ η ∧ κ = Real.sqrt (3*C.scales.b/4) ∧ (C.scales.qI p).ε = C.scales.b/4 ∧
      (∀ q ∈ cutFreeFace F c p, g (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = C.upperCut) ∧
      (∀ q ∈ cutFreeFace F c p, (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val =
        (indexTwoChart F p hk2).χ (DifferentialGeometry.Topology.Morse.CellAttachment.recombine two_le_five
          (κ • negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
          (Real.sqrt (κ^2*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 + C.scales.b/2) •
            posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
      (∀ w, (H (C.scales.cut.cellCopy ⟨.inl p, (Θ.symm w).val⟩)).val =
          (beltTubeMap (indexTwoChart F p hk2)
            (⟨w.1.val, lt_of_le_of_lt (mem_closedBall_zero_iff.1 w.1.property) hκr⟩, w.2)).val ∧
        (H (C.scales.cut.cellCopy ⟨.inl p, (Θ.symm w).val⟩)).val =
          B.dynamics.flow (C.homeo (C.scales.cut.cellCopy ⟨.inl p, (Θ.symm w).val⟩)).val
            (c + C.scales.b/4 - (c+(handleRadius (indexTwoChart F p hk2))^2/2))) := by
  obtain ⟨C, S, -, -, -, hρη, -, -, hεb, -, -, hκ, hκr, -, -, hbefore2, hlev0, -, lo, hi, R, B, -, -, -, -, -,
    -, -, -, -, -, -, ψ, H, -, -, -, -, hafter, -, -, -, ⟨Θ, -, -, hint⟩, -⟩ :=
    pointwiseMarkedCrossingTarget_holds A₀ F hends c hc G p hk2 hdome η hη
  have hκ2 : Real.sqrt (3*C.scales.b/4)^2 = 3*C.scales.b/4 :=
    Real.sq_sqrt (by have := C.scales.positive; positivity)
  refine ⟨C, Real.sqrt (3*C.scales.b/4), hκr, lo, hi, R, B, H, Θ, hρη, rfl, hεb, hlev0, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro q hq; rw [hκ2]; exact hbefore2 q hq
  · exact hint (Θ.symm w) _ (by rw [Homeomorph.apply_symm_apply]) (by rw [Homeomorph.apply_symm_apply])
  · exact hafter _ (Θ.symm w).property
