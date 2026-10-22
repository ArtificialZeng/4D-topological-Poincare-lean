import PointwiseCrossingTarget

/-!
# CL-ACTUAL-INDEXTHREE-INCOMING-MARKING: frozen raw target (N2)

The actual index-three interior point `p` (`k(p) = 3`) at the critical value `c`, the original chart
`D = F.interior.D p`, and ONE actual `CommonCrossing C₃` built from ONE actual suspension `S`.

**Source correspondence, read from the actual definitions before this freeze.**
- The incoming (attaching) face is the ORIGINAL attaching domain `onFace F c (.inl p) = {‖x‖ = 1}`, i.e. `∂D³ × D²`.
  The actual attaching map of the cut is `allCellMap` on it (`CutFamily.attaching`).
- The ORIGINAL cut cell is `cellMap = closedHandle D ∘ interiorParameters d`. By `original_parameters_boxCap` its value
  is `boxCapMap δ (R s) (e s / 2) (q, 0)`:
  `allCellMap (x, y) = D.χ (recombine (√(2δ + (R s)² ‖y‖²) • x) ((R s) • y))`, where
  - `R = handleRadius D` (`R_eq`);
  - `s` is the cut-data parameter;
  - `e = 1`;
  - `δ = C.scales.cut.δ = b/4` (`cut_eq`, `δ_eq`).
- Its level (`interiorParameters_value`, with the normal-form half factor) is
  `c − b/4 + (b/4 + (R s)²‖y‖²/2)(1 − ‖x‖²)`. So the incoming face sits EXACTLY at the lower cut `c − b/4`, and
  `{g ≤ c − b/4}` meets the cell exactly in that face.
- **Constants.** The incoming positive radius is the ORIGINAL `κᵢₙ = R·s`, NOT `√(3b/4)`. The negative radius is
  `√(κᵢₙ²‖y‖² + b/2)`. The values `ε = r² = b/4` (rounding) and `b/16` (collar) are not involved.
- **Flag.** The face lies at the lower cut in the SOURCE: the lower set, glued through the actual trace
  `cellCopy q = lowerCopy (allCellMap q)`. After `homeo` the closed face does NOT stay at the lower cut: its corner
  `‖y‖ = 1` is also on the cut free face, which the actual crossing sends to the UPPER cut `c + b/4`. The target
  states this explicitly, instead of any target-side lower-cut formula.

`indexThreeIncomingTarget` asks, from ORIGINAL data and ANY `η > 0`, for ONE `C₃` with `ρ ≤ η` whose `homeo` is the
composite of ONE suspension, with:
- the literal chart readout of the whole cell, its level, and the exact incoming face and its lower level;
- the gluing identification and the SAME `homeo` through both representatives;
- the upper corner flag;
- an actual parameter homeomorphism of the ENTIRE incoming face onto `S² × closedBall 0 κᵢₙ` (index-three
  transports), with forward, inverse, chart-readout and inverse-gluing laws.

No crossing, homeomorphism, trace, marking, isotopy, flow or radial law is an input. No other crossing is asserted
equal to `C₃`.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualIndexThreeIncomingMarking
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualRegularMiddleLevelBoundary
open ActualCommonLevelPair ActualTubeCorrection FiniteCommonCriticalAttachments

theorem three_le_five : 3 ≤ 5 := by norm_num

/-- The canonical index transport of the negative coordinate along `k = 3`. -/
def negTransport3 {k : ℕ} (hk3 : k = 3) : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hk3)

/-- The canonical index transport of the positive coordinate along `k = 3`. -/
def posTransport3 {k : ℕ} (hk3 : k = 3) : EuclideanSpace ℝ (Fin (5-k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (5-3)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (congrArg (5 - ·) hk3))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- The ORIGINAL incoming (attaching) face of the interior cell of `p`: the attaching domain `onFace`. -/
def incomingFace (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    Set (cellSpace F c (.inl p)) :=
  {q | onFace F c (.inl p) q}

/-- **Incoming parameter law.** An actual parameter homeomorphism `Θ` of the ENTIRE incoming face onto
`S² × closedBall 0 κ` in index-three coordinates.
- Forward: `Θ(x, y) = (T₃ x, κ • T₂ y)`.
- Inverse: `Θ⁻¹(m, n) = (T₃⁻¹ m, κ⁻¹ • T₂⁻¹ n)`.
- Chart readout: the actual attaching map at `q` is the SAME original chart point `χ(√(‖n‖² + b/2) • m, n)`, with
  `(m, n) = Θ q`.
- Inverse gluing: every such lower-set point is glued to the cell at `Θ⁻¹(m, n)`. -/
def IncomingParameter (F : JointFamily U g f₀ f₁ u v N) {c ρ : ℝ} (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk3 : F.interior.k p.val = 3) (κ : ℝ) : Prop :=
  ∃ Θ : incomingFace F c p ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ),
    (∀ q : incomingFace F c p,
      ((Θ q).1 : EuclideanSpace ℝ (Fin 3)) =
          negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) ∧
        ((Θ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
          κ • posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))) ∧
    (∀ w : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ,
      ((Θ.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) =
          (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
        ((Θ.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) =
          κ⁻¹ • (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
    (∀ q : incomingFace F c p, A.cut.allCellMap ⟨.inl p, q.val⟩ =
      (F.interior.D p.val).χ (recombine three_le_five
        (Real.sqrt (‖((Θ q).2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + A.b/2) • ((Θ q).1 : EuclideanSpace ℝ (Fin 3)))
        ((Θ q).2 : EuclideanSpace ℝ (Fin (5-3))))) ∧
    (∀ (w : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ)
      (h : (F.interior.D p.val).χ (recombine three_le_five
        (Real.sqrt (‖(w.2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + A.b/2) • (w.1 : EuclideanSpace ℝ (Fin 3)))
        (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∈ A.cut.lowerSet),
      A.cut.lowerCopy ⟨_, h⟩ = A.cut.cellCopy ⟨.inl p, (Θ.symm w).val⟩)

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- **N2.** ONE actual `CommonCrossing C₃` built from ONE actual suspension, with the ORIGINAL index-three incoming
face marked pointwise at the lower cut, the gluing trace, and the parameter homeomorphism. -/
def indexThreeIncomingTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_ : c ∈ allCriticalValues F) {c₂ : ℝ} (_ : AdjacentGap U g f₀ f₁ c₂ c)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk3 : F.interior.k p.val = 3) (η : ℝ) (_ : 0 < η),
  ∃ (C : CommonCrossing F c η) (S : GeneralComparisonSuspension U (normalizedFamily C.scales) (C.scales.b/200)),
    -- the SAME crossing: `homeo` is the literal composite `E ∘ P ∘ cut` of the endpoint `E` of `S`
    (∀ z, (C.homeo z).val = S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C.scales (C.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    (∀ x, g x ≤ c - C.scales.b → S.endpointHomeomorph x = x ∧ S.endpointHomeomorph.symm x = x) ∧
    -- η control and the exact ORIGINAL cut constants
    C.ρ ≤ η ∧ C.scales.b ≤ η ∧
    C.scales.cut.δ = C.scales.b/4 ∧ (C.scales.cut.d (.inl p)).δ = C.scales.b/4 ∧
    (C.scales.cut.d (.inl p)).R = handleRadius (F.interior.D p.val) ∧ (C.scales.cut.d (.inl p)).e = 1 ∧
    0 < handleRadius (F.interior.D p.val) * (C.scales.cut.d (.inl p)).s ∧
    -- the SAME chart
    (∀ m, (C.scales.DI p).χ m = (F.interior.D p.val).χ m) ∧
    -- the ORIGINAL cut cell: literal chart readout and level, for EVERY cell parameter
    (∀ q : cellSpace F c (.inl p), C.scales.cut.allCellMap ⟨.inl p, q⟩ =
      (F.interior.D p.val).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (C.scales.b/2 + (handleRadius (F.interior.D p.val) * (C.scales.cut.d (.inl p)).s)^2 *
            ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖^2) •
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        ((handleRadius (F.interior.D p.val) * (C.scales.cut.d (.inl p)).s) •
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
    (∀ q : cellSpace F c (.inl p), g (C.scales.cut.allCellMap ⟨.inl p, q⟩) =
      c - C.scales.b/4 + (C.scales.b/4 + (handleRadius (F.interior.D p.val) * (C.scales.cut.d (.inl p)).s)^2 *
          ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖^2/2) *
        (1 - ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2)) ∧
    -- the incoming face is EXACTLY the part of the cell in the lower set, and it sits AT the lower cut
    (∀ q : cellSpace F c (.inl p), q ∈ incomingFace F c p ↔
      C.scales.cut.allCellMap ⟨.inl p, q⟩ ∈ C.scales.cut.lowerSet) ∧
    (∀ q ∈ incomingFace F c p, g (C.scales.cut.allCellMap ⟨.inl p, q⟩) = C.lowerCut) ∧
    -- the actual gluing trace: the cell copy IS the lower copy of the attaching point
    (∀ q ∈ incomingFace F c p, ∀ h : C.scales.cut.allCellMap ⟨.inl p, q⟩ ∈ C.scales.cut.lowerSet,
      C.scales.cut.cellCopy ⟨.inl p, q⟩ = C.scales.cut.lowerCopy ⟨_, h⟩) ∧
    -- the SAME `homeo` through the lower-set representative
    (∀ q ∈ incomingFace F c p, ∀ h : C.scales.cut.allCellMap ⟨.inl p, q⟩ ∈ C.scales.cut.lowerSet,
      (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = S.endpointHomeomorph
        (controlledAllStrataPastingHomeomorph C.scales ⟨C.scales.cut.allCellMap ⟨.inl p, q⟩, Or.inl h⟩).val) ∧
    -- flag: the incoming corner is also free face and reaches the UPPER cut under `homeo`
    (∀ q ∈ incomingFace F c p, ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖ = 1 →
      g (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = C.upperCut) ∧
    -- the parameter homeomorphism of the ENTIRE incoming face
    IncomingParameter F C.scales p hk3 (handleRadius (F.interior.D p.val) * (C.scales.cut.d (.inl p)).s)

end Poincare4D.ActualIndexThreeIncomingMarking

#print Poincare4D.ActualIndexThreeIncomingMarking.IncomingParameter
#print Poincare4D.ActualIndexThreeIncomingMarking.indexThreeIncomingTarget
