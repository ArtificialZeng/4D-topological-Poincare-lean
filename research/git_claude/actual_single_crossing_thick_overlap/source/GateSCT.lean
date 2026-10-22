import SingleCrossingThick
import SingleCrossingTrace
import Lean

/-! Strict all-owned gate for CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP (contract `6e65f4bee`, frozen targets
`408671e41` and `c8b2af910`). It audits ALL declarations, including private and generated ones, in the owned modules. It THROWS on a
nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. The final examples are
expanded raw consumers. The last one starts from ORIGINAL data alone (Morse data, two adjacent charts, raw gap) and
uses the common-level transport of `f8a6d8bd8`. Under an actual meeting, GLOBAL singleton incidence and transversality
of the actual spheres, it yields the exact closed bidisk for the whole thick overlap. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name :=
    #[`SingleCrossingThick, `SingleCrossingThickTarget, `SingleCrossingTrace, `SingleCrossingTraceTarget]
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

#check @Poincare4D.SingleCrossingThickOverlap.narrowFaceTarget_holds
#check @Poincare4D.SingleCrossingThickOverlap.thickOverlapTarget_holds
#print axioms Poincare4D.SingleCrossingThickOverlap.narrowFaceTarget_holds
#print axioms Poincare4D.SingleCrossingThickOverlap.thickOverlapTarget_holds
#check @Poincare4D.SingleCrossingThickOverlap.beltGapTarget_holds
#check @Poincare4D.SingleCrossingThickOverlap.domeLeafTarget_holds
#print axioms Poincare4D.SingleCrossingThickOverlap.beltGapTarget_holds
#print axioms Poincare4D.SingleCrossingThickOverlap.domeLeafTarget_holds

open Set Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D Poincare4D.ProperMorseHandleAttachment Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport
open Poincare4D.RegularLevelSmoothTransport Poincare4D.CountableMorseSupplier Poincare4D.FramedSphereTransport
open Poincare4D.RegularMorseSphereLevels Poincare4D.ActualCommonLevelPair Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualRegularMiddleLevelSmooth Poincare4D.ActualMorseLevelSpheres
open Poincare4D.ActualTransverseSphereCornerChart Poincare4D.TransverseSphereIntersections
open Poincare4D.SingleCrossingThickOverlap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
    {R : RegularBand U g a b} {c₃ : ℝ} :
    narrowFaceTarget (U := U) (g := g) (hg := hg) (R := R) (c₃ := c₃) :=
  narrowFaceTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
    {R : RegularBand U g a b} {c₂ c₃ : ℝ} :
    thickOverlapTarget (U := U) (g := g) (hg := hg) (R := R) (c₂ := c₂) (c₃ := c₃) :=
  thickOverlapTarget_holds

/-- From ORIGINAL data only: the SAME common-level band transport at `m` for which every actual single transverse
crossing of the actual spheres has its whole thick overlap carried exactly onto one closed bidisk. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    (A : OriginalMorseData U g f₀ f₁) {c₂ c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃) :
    ∃ (a b : ℝ) (R : RegularBand U g a b) (B : SmoothTransportFamily U g A.smooth a b R)
      (hs₂ : c₂+(handleRadius (gapChart D₂ (sub_pos.2 G.lt)))^2/2 ∈ Icc a b)
      (hs₃ : c₃-handleHeight (gapChart D₃ (sub_pos.2 G.lt)) ∈ Icc a b) (hm : (c₂+c₃)/2 ∈ Icc a b),
      Icc a b ⊆ Ioo c₂ c₃ ∧
      ∀ (u v : CellBoundary 3)
        (h : bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm u =
          bandAttachingSphere (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm v),
        range (bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm) ∩
            range (bandAttachingSphere (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm) =
          {bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm u} →
        (let _ := bandLevelChartedSpace R A.smooth ((c₂+c₃)/2) hm
         let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g ((c₂+c₃)/2)) := actualFullLevel_isManifold U g A.smooth _
           (bandInteriorRegular R _ hm) (bandBottomRegular R _ hm) (bandTopRegular R _ hm)
         MeetTransverseAt (bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm)
          (bandAttachingSphere (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm) u v h) →
        ∃ (δ : ℝ) (hδ : 0 < δ) (hδ₃ : δ < handleRadius (gapChart D₃ (sub_pos.2 G.lt)))
          (S : Set (E2 × E2)) (_ : S = closedBall (0:E2) δ ×ˢ closedBall (0:E2) δ),
          range (attach3δ (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm hδ hδ₃) =
            attachingThick (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm δ ∧
          ∃ φ : FullLevel U g ((c₂+c₃)/2) → E2 × E2,
            φ '' (beltThick (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm δ ∩
              range (attach3δ (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm hδ hδ₃)) = S := by
  obtain ⟨a, b, hs₂, hs₃, hm, -, -, hsub, -, -, -, R, B, -, -, -, -, -, -⟩ := cp2Target_holds f₀ f₁ A D₂ D₃ G
  refine ⟨a, b, R, B, hs₂, hs₃, hm, hsub, ?_⟩
  intro u v h hsingle htrans
  obtain ⟨δ, hδ, -, hδ₃, C, -, -, -, hrange, -, -, himage⟩ :=
    thickOverlapTarget_holds (gapChart D₂ (sub_pos.2 G.lt)) hs₂ (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B
      ((c₂+c₃)/2) hm u v h hsingle htrans
  let _ := bandLevelChartedSpace R A.smooth ((c₂+c₃)/2) hm
  exact ⟨δ, hδ, hδ₃, _, rfl, hrange, C.chart, himage⟩

/-- CP3 on the ACTUAL original index-two chart of `W`: the full belt tube is outside the original closed handle
off its zero section, and the domed first handle contains the original handle and carries the literal belt tube. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {c : ℝ} (D₂ : MorseChart 5 2 two_le_five c fiveModel g) :
    (∀ w : BeltTubeDomain D₂, w.1.val ≠ 0 → (beltTubeMap D₂ w).val ∉ range (closedHandle D₂)) ∧
    IsClosedEmbedding (domeHandle D₂) ∧ range (closedHandle D₂) ⊆ range (domeHandle D₂) ∧
    ∀ w : BeltTubeDomain D₂, domeHandle D₂ (domeBeltSource D₂ w) = (beltTubeMap D₂ w).val := by
  obtain ⟨hgap, -⟩ := beltGapTarget_holds D₂
  obtain ⟨-, -, hce, -, hsub, -, -, -, hbelt, -, -⟩ := domeLeafTarget_holds D₂
  exact ⟨hgap, hce inferInstance, hsub, hbelt⟩
