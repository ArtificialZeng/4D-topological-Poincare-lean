import IncomingMarkingTarget

/-!
# CL-ACTUAL-TWO-CRITICAL-MARKED-COMPOSITION: frozen raw target (N3)

ORIGINAL data on the SAME `W = CappedCylinder U`:
- `A₀`, `F`, the regular endpoints;
- adjacent critical values `c₂ < c₃` with the actual gap `G`;
- an interior `p₂` of index 2 with the true upstream placement `s := c₂ + r(D₂)²/2 < c₃`, where
  `D₂ = indexTwoChart F p₂ hk2`;
- an interior `p₃` of index 3;
- arbitrary widths `η₂, η₃ > 0`.

No singleton, meridian, Whitney/DET or cancellation input appears, and the selected pair is NOT assumed to be the
only cells: both crossings keep their WHOLE cut families.

**Named APIs used and their source correspondence.**
- `CommonCrossing` (Codex). `C₂` is an N1 crossing (`pointwiseMarkedCrossingTarget`); `C₃` is an N2 crossing
  (`indexThreeIncomingTarget`) at the width ceiling `min η₃ (c₃ − s)`.
- `SmoothTransportFamily` (regular-band transport of the SAME `g`). `B₂` is N1's band. `B₃` is a SEPARATELY chosen
  band on `[lo₃, hi₃] ⊆ (c₂, c₃)`. The two are composed, never identified.
- `collarLift`/`collarDrop`: the collar reparametrization used by `collarHomeo`.
- `AdjunctionSpace`, `adjunctionCell`, `adjunctionLower`, `CutFamily.inclusion`/`attaching` (the original cut family of
  `C₃`). The iterated adjunction is `AdjunctionSpace C₃.inclusion (L.symm ∘ C₃.attaching)`, with base the ORIGINAL
  attachment space of `C₂`.

**Outputs.**
- **Widths.** `C₃.ρ ≤ η₃` and `b₃ ≤ c₃ − s`; hence `s < C₃.lowerCut` and `s ≤ c₃ − b₃`.
- **`L`.** A homeomorphism from `C₂`'s attachment space onto `C₃`'s lower set, `L = (B₃ collar) ∘ H₂`, with literal
  forward/inverse flow laws, the deep cut, the partial identity below the new collar, and both ends.
- **`Φ`.** A homeomorphism from the iterated adjunction onto `{g ≤ C₃.upperCut}`, with the cell and lower values
  through `C₃.homeo`, the deep cut, and agreement with `H₂` below the collar.
- **Marking 1 (N1, outgoing).** For EVERY cut free-face parameter `q` and every belt parameter `w` with coordinates
  `Θ₂ q`: `H₂ = beltTubeMap D₂ w`; `L` is `B₃.flow (beltTubeMap D₂ w) (s − C₃.lowerCut)` at `C₃.lowerCut`; and `Φ` of
  its lower copy is `C₃.homeo` of the `C₃` lower copy.
- **Marking 2 (N2, incoming).** For EVERY incoming parameter `q`:
  - the ORIGINAL `D₃` chart point at `C₃.lowerCut`, with `κ₃ = R₃ s₃`;
  - its transported lower representative `L.symm ⟨·⟩` is glued to the SAME cell copy in the iterated adjunction;
  - `H₂` of that representative is `B₃.flow (point) (C₃.lowerCut − s)`;
  - both representatives have the SAME final image: `C₃.homeo` of the `C₃` lower copy, i.e.
    `S₃.endpoint (P₃ (point))`.
- **Corner caution.** Incoming corners land at `C₃.upperCut`; no final lower-cut formula is imposed.
- **`Θ₂` and `Θ₃`.** Retained as full parameter homeomorphisms with forward and inverse equations.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTwoCriticalComposition
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N3.** The actual two-critical-level iterated adjunction on the SAME `W`, with BOTH pointwise markings. -/
def twoCriticalMarkedCompositionTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_ : c₃ ∈ allCriticalValues F)
    (_ : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_ : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_ : 0 < η₂) (η₃ : ℝ) (_ : 0 < η₃),
  ∃ (C₂ : CommonCrossing F c₂ η₂)
    (S₂ : GeneralComparisonSuspension U (normalizedFamily C₂.scales) (C₂.scales.b/200))
    (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
    (S₃ : GeneralComparisonSuspension U (normalizedFamily C₃.scales) (C₃.scales.b/200))
    (lo₂ hi₂ : ℝ) (R₂ : RegularBand U g lo₂ hi₂) (B₂ : SmoothTransportFamily U g A₀.smooth lo₂ hi₂ R₂) (ε₂ : ℝ)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ
      ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
    (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃) (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃) (ε₃ : ℝ)
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (Φ : AdjunctionSpace C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ≃ₜ
      SublevelSpace g (c₃ + C₃.scales.b/4))
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))),
    -- (W) widths: the actual ceiling `c₃ − s` and the derived lower-cut placement
    C₃.ρ ≤ η₃ ∧ C₃.scales.b ≤ c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∧
    c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < C₃.lowerCut ∧
    c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ≤ c₃ - C₃.scales.b ∧
    -- (C₂) the SAME N1 crossing and its trace through its OWN band `B₂`
    (∀ z, (C₂.homeo z).val = S₂.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C₂.scales (C₂.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    Icc lo₂ hi₂ ⊆ Ioo c₂ c₃ ∧ 0 < ε₂ ∧
    (∀ z, (H₂ z).val = B₂.dynamics.flow (C₂.homeo z).val (g (C₂.homeo z).val -
      collarLift (c₂ + C₂.scales.b/4) ε₂ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) (g (C₂.homeo z).val))) ∧
    (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b → (H₂ (C₂.scales.cut.lowerCopy x)).val = x.val) ∧
    -- (C₃) the SAME N2 crossing
    (∀ z, (C₃.homeo z).val = S₃.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C₃.scales (C₃.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    -- (B₃) the NEW, separately chosen band, inside the SAME gap, and its collar placement
    Icc lo₃ hi₃ ⊆ Ioo c₂ c₃ ∧ 0 < ε₃ ∧
    lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ ∧ c₃ - C₃.scales.cut.δ < hi₃ ∧
    -- (L) the explicit composition of `H₂` with the `B₃` collar, forward and inverse
    (∀ z, (L z).val = B₃.dynamics.flow (H₂ z).val (g (H₂ z).val -
      collarLift (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ) (g (H₂ z).val))) ∧
    (∀ y, (H₂ (L.symm y)).val = B₃.dynamics.flow y.val (g y.val -
      collarDrop (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ) (g y.val))) ∧
    (∀ z, g (H₂ z).val ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ → (L z).val = (H₂ z).val) ∧
    (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b → (L (C₂.scales.cut.lowerCopy x)).val = x.val) ∧
    (∀ z, ((L z).val ∈ range (bottom (U:Set P)) ↔ (C₂.homeo z).val ∈ range (bottom (U:Set P))) ∧
      ((L z).val ∈ range (top (U:Set P)) ↔ (C₂.homeo z).val ∈ range (top (U:Set P)))) ∧
    -- (Φ) the iterated adjunction onto the SAME upper sublevel, through `L` and `C₃.homeo`
    (∀ b : C₃.scales.cut.cells, Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) b) =
      C₃.homeo (C₃.scales.cut.cellCopy b)) ∧
    (∀ z : C₂.scales.cut.adjunction, Φ (adjunctionLower (i := C₃.scales.cut.inclusion)
      (⇑L.symm ∘ C₃.scales.cut.attaching) z) = C₃.homeo (C₃.scales.cut.lowerCopy (L z))) ∧
    (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b →
      (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
        (C₂.scales.cut.lowerCopy x))).val = x.val) ∧
    (∀ z : C₂.scales.cut.adjunction, g (H₂ z).val ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ →
      (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) z)).val =
        (H₂ z).val) ∧
    -- (Θ₂) the N1 parameter homeomorphism, forward and inverse
    (∀ q : cutFreeFace F c₂ p₂,
      ((Θ₂ q).1 : EuclideanSpace ℝ (Fin 2)) = Real.sqrt (3*C₂.scales.b/4) •
          negTransport hk2 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
        ((Θ₂ q).2 : EuclideanSpace ℝ (Fin (5-2))) =
          posTransport hk2 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val)))) ∧
    (∀ w, ((Θ₂.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) =
          (Real.sqrt (3*C₂.scales.b/4))⁻¹ • (negTransport hk2).symm (w.1 : EuclideanSpace ℝ (Fin 2)) ∧
        ((Θ₂.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) =
          (posTransport hk2).symm (w.2 : EuclideanSpace ℝ (Fin (5-2)))) ∧
    -- MARKING 1: the N1 outgoing belt tube, through `B₃` to `C₃.lowerCut`, the `C₃` lower copy and `C₃.homeo`
    (∀ (q : cutFreeFace F c₂ p₂) (w : BeltTubeDomain (indexTwoChart F p₂ hk2)),
      (w.1 : EuclideanSpace ℝ (Fin 2)) = ((Θ₂ q).1 : EuclideanSpace ℝ (Fin 2)) → w.2 = (Θ₂ q).2 →
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).val = (beltTubeMap (indexTwoChart F p₂ hk2) w).val ∧
      (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).val =
        B₃.dynamics.flow (beltTubeMap (indexTwoChart F p₂ hk2) w).val
          (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - (c₃ - C₃.scales.cut.δ)) ∧
      g (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).val = C₃.lowerCut ∧
      Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
          (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)) =
        C₃.homeo (C₃.scales.cut.lowerCopy (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)))) ∧
    -- (Θ₃) the N2 parameter homeomorphism, forward and inverse
    (∀ q : incomingFace F c₃ p₃,
      ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)) =
          negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
        ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
            posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))) ∧
    (∀ w, ((Θ₃.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
          (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
        ((Θ₃.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)⁻¹ •
            (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
    -- MARKING 2: the N2 incoming attaching tube at `C₃.lowerCut`, glued in the iterated adjunction
    (∀ q : incomingFace F c₃ p₃,
      C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩ = (F.interior.D p₃.val).χ
        (recombine ActualIndexThreeIncomingMarking.three_le_five
        (Real.sqrt (‖((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + C₃.scales.b/2) •
          ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)))
        ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
      g (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩) = C₃.lowerCut ∧
      ∀ h : C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩ ∈ C₃.scales.cut.lowerSet,
        adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q.val⟩ =
          adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) (L.symm ⟨_, h⟩) ∧
        (H₂ (L.symm ⟨_, h⟩)).val = B₃.dynamics.flow (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩)
          ((c₃ - C₃.scales.cut.δ) - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) ∧
        Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q.val⟩) =
          C₃.homeo (C₃.scales.cut.lowerCopy ⟨_, h⟩) ∧
        (Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q.val⟩)).val =
          S₃.endpointHomeomorph (controlledAllStrataPastingHomeomorph C₃.scales
            ⟨C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩, Or.inl h⟩).val) ∧
    -- corner caution: incoming corners land at the UPPER cut
    (∀ q : incomingFace F c₃ p₃, ‖(q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))‖ = 1 →
      g (Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching)
        ⟨.inl p₃, q.val⟩)).val = C₃.upperCut)

end Poincare4D.ActualTwoCriticalComposition

#print Poincare4D.ActualTwoCriticalComposition.twoCriticalMarkedCompositionTarget
