import Composition
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TWO-CRITICAL-MARKED-COMPOSITION (contract `ff6bf3283`).

It audits ALL declarations, including private and generated ones, in the two new owned modules and the owned
predecessors N2 (`IncomingMarkingTarget`, `IncomingMarking`) and N1 (`PointwiseCrossingTarget`, `PointwiseCrossing`),
re-audited in this environment. It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration.

The examples are expanded raw consumers of the frozen target (`38e674107`, hash `814ac24b…`). -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompositionTarget, `Composition, `IncomingMarkingTarget, `IncomingMarking,
    `PointwiseCrossingTarget, `PointwiseCrossing]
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

#check @Poincare4D.ActualTwoCriticalComposition.twoCriticalMarkedCompositionTarget_holds
#print axioms Poincare4D.ActualTwoCriticalComposition.twoCriticalMarkedCompositionTarget_holds

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open DifferentialGeometry.Topology.Morse
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualMorseLevelSpheres Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualTwoCriticalComposition

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    twoCriticalMarkedCompositionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  twoCriticalMarkedCompositionTarget_holds

/-- From ORIGINAL data at adjacent critical values `c₂ < c₃`, with interior points of indices 2 and 3 and
`s = c₂ + r(D₂)²/2 < c₃`, and ANY widths, we get:
- ONE `C₂`, ONE `C₃`, ONE new band `B₃`, `L` and the iterated adjunction homeomorphism `Φ` onto
  `{g ≤ C₃.upperCut}`, fixing `C₂`'s deep cut;
- **marking 1**: for every outgoing parameter `q` and belt parameter `w` with coordinates `Θ₂ q`, the final image of
  the `C₂` cell copy is `C₃.homeo` of the `C₃` lower copy of `B₃.flow (beltTubeMap D₂ w)` at `C₃.lowerCut`;
- **marking 2**: for EVERY incoming parameter `w₃ = (m, n)`, the iterated cell copy at `Θ₃⁻¹ w₃` IS the lower copy of
  `L.symm` of the ORIGINAL `D₃` point `χ(√(‖n‖² + b₃/2) • m, n)` at `C₃.lowerCut`. That point is
  `B₃.flow (·) (C₃.lowerCut − s)` in `H₂`'s level, and both have the SAME final image.

No crossing, band, homeomorphism, trace, marking, singleton, meridian or DET datum is an input. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (hc₂ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (hc₃ : c₃ ∈ allCriticalValues F)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (hdome : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (hη₂ : 0 < η₂) (η₃ : ℝ) (hη₃ : 0 < η₃) :
    ∃ (C₂ : CommonCrossing F c₂ η₂)
      (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
      (H₂ : C₂.scales.cut.adjunction ≃ₜ
        ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
      (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃) (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)
      (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
      (Φ : AdjunctionSpace C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ≃ₜ
        SublevelSpace g (c₃ + C₃.scales.b/4))
      (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
      (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))),
      C₂.ρ ≤ η₂ ∧ C₃.ρ ≤ η₃ ∧ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < C₃.lowerCut ∧
      Icc lo₃ hi₃ ⊆ Ioo c₂ c₃ ∧
      (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b →
        (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
          (C₂.scales.cut.lowerCopy x))).val = x.val) ∧
      (∀ (q : cutFreeFace F c₂ p₂) (w : BeltTubeDomain (indexTwoChart F p₂ hk2)),
        (w.1 : EuclideanSpace ℝ (Fin 2)) = ((Θ₂ q).1 : EuclideanSpace ℝ (Fin 2)) → w.2 = (Θ₂ q).2 →
        ∃ h : B₃.dynamics.flow (beltTubeMap (indexTwoChart F p₂ hk2) w).val
            (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - (c₃ - C₃.scales.cut.δ)) ∈ C₃.scales.cut.lowerSet,
          g (B₃.dynamics.flow (beltTubeMap (indexTwoChart F p₂ hk2) w).val
            (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - (c₃ - C₃.scales.cut.δ))) = C₃.lowerCut ∧
          Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
            (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)) = C₃.homeo (C₃.scales.cut.lowerCopy ⟨_, h⟩)) ∧
      (∀ w₃ : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s),
        ∃ h : (F.interior.D p₃.val).χ (DifferentialGeometry.Topology.Morse.CellAttachment.recombine
            ActualIndexThreeIncomingMarking.three_le_five
            (Real.sqrt (‖(w₃.2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + C₃.scales.b/2) • (w₃.1 : EuclideanSpace ℝ (Fin 3)))
            (w₃.2 : EuclideanSpace ℝ (Fin (5-3)))) ∈ C₃.scales.cut.lowerSet,
          adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching)
              ⟨.inl p₃, (Θ₃.symm w₃).val⟩ =
            adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) (L.symm ⟨_, h⟩) ∧
          (H₂ (L.symm ⟨_, h⟩)).val = B₃.dynamics.flow ((F.interior.D p₃.val).χ
            (DifferentialGeometry.Topology.Morse.CellAttachment.recombine
              ActualIndexThreeIncomingMarking.three_le_five
              (Real.sqrt (‖(w₃.2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + C₃.scales.b/2) •
                (w₃.1 : EuclideanSpace ℝ (Fin 3)))
              (w₃.2 : EuclideanSpace ℝ (Fin (5-3)))))
            ((c₃ - C₃.scales.cut.δ) - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) ∧
          Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching)
              ⟨.inl p₃, (Θ₃.symm w₃).val⟩) = C₃.homeo (C₃.scales.cut.lowerCopy ⟨_, h⟩)) := by
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, _, L, Φ, Θ₂, Θ₃, hρ₃, _, hsl, _, _, _, _, _, _, _,
    hsub₃, _, _, _, _, _, _, _, _, _, _, hΦdeep, _, _, _, hmark1, _, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Φ, Θ₂, Θ₃, C₂.small, hρ₃, hsl, hsub₃, hΦdeep, ?_, ?_⟩
  · intro q w hw1 hw2
    obtain ⟨-, hLv, hLg, hΦ⟩ := hmark1 q w hw1 hw2
    have hmem := (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).property
    rw [hLv] at hmem
    refine ⟨hmem, by rw [← hLv]; exact hLg, ?_⟩
    rw [hΦ]
    exact congrArg (fun y => C₃.homeo (C₃.scales.cut.lowerCopy y)) (Subtype.ext hLv)
  · intro w₃
    obtain ⟨hpt, hg, hrest⟩ := hmark2 (Θ₃.symm w₃)
    rw [Homeomorph.apply_symm_apply] at hpt
    have hmem : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm w₃).val⟩ ∈ C₃.scales.cut.lowerSet := by
      show g _ ≤ c₃ - C₃.scales.cut.δ
      rw [hg, C₃.scales.cut_eq]; exact le_rfl
    obtain ⟨hglue, hH, hΦ, -⟩ := hrest hmem
    have hmem' := hmem
    rw [hpt] at hmem'
    refine ⟨hmem', ?_, ?_, ?_⟩
    · rw [hglue]
      congr 2
      exact Subtype.ext hpt
    · have he : (⟨C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm w₃).val⟩, hmem⟩ : C₃.scales.cut.lowerSet) =
          ⟨_, hmem'⟩ := Subtype.ext hpt
      rw [← he, hH, hpt]
    · rw [hΦ]
      congr 2
      exact Subtype.ext hpt
