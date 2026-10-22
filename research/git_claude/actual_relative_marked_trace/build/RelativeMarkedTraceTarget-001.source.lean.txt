import SingleCrossingTraceTarget
import ActualRelativeAllCellAttachment

/-!
# CL-ACTUAL-RELATIVE-MARKED-TRACE frozen target (CP1, CP2)

Contract `99bf4bc3f`. The width-`2r` dome face of `89b3833f0` is literally the original belt tube at level
`s = c + r²/2`. The EXISTING actual whole single-critical crossing (`exists_actual_relative_all_cell_attachment`:
`a = (E ∘ P) ∘ cut.unionHomeomorph`) has target `{g ≤ c + b/4}`, and its outgoing face is the level `ℓ = c + b/4`.

* **CP1** (`relativeCollarTarget`, any SAME `B`). There is a relative collar absorption
  `ψ : {g ≤ ℓ} ≃ₜ {g ≤ s}`. It is built only from `B`'s actual flow, with the explicit piecewise-affine height
  reparametrization `collarLift`/`collarDrop`. It is the identity on `g ≤ ℓ - ε`. On the collar it follows the SAME
  flow line, so `faceProjection` and every normal parameter are preserved. It carries the B-transported full belt
  tube at `ℓ` onto the literal dome face, with forward and inverse formulas, and preserves both physical ends.
  Separately there is an actual OPEN face collar `BeltTubeDomain × Ioo lo hi ≃ₜ O`, with `O` open in `W`.
* **CP2** (`relativeMarkedTraceTarget`, ORIGINAL data). From original Morse data, the crossing data `F`, the
  original index-2 chart `D₂` at the SAME critical value `c` and the raw gap `AdjacentGap c c₃`:
  - the existing crossing `a` together with its exported laws;
  - ONE produced `B`, which also carries the framed full tube of `D₂`;
  - the composed relative trace `H = ψ ∘ a : cut.adjunction ≃ₜ {g ≤ s}`.

  `H` fixes the deep cut `g ≤ c - b` and keeps the lower-copy and cell-copy formulas of `a`. Its forward and
  inverse outgoing face equations match `a.symm` of the B-transported tube with the literal dome face, for EVERY
  normal parameter.

NOT claimed: that `a` sends the cut cells' own free-face coordinates to the B-transported tube. That is the E/P vs B
marking compatibility, still open. Also not claimed: global singleton incidence, `CommonCrossing` two-critical
compatibility, meridian reparametrization, M3, cancellation and the original theorem. No desired homeomorphism or
trace certificate is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.RelativeMarkedTrace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport FramedSphereTransport
open CountableMorseSupplier ActualCommonLevelPair SingleCrossingThickOverlap
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment

/-- Collar height reparametrization `Λ`: the identity up to `ℓ - ε`, then affine from `[ℓ - ε, ℓ]` onto
`[ℓ - ε, s]`. -/
def collarLift (ℓ ε s τ : ℝ) : ℝ := τ + max 0 (τ - (ℓ - ε)) * ((s - ℓ) / ε)

/-- Its inverse `Λ⁻¹`. -/
def collarDrop (ℓ ε s σ : ℝ) : ℝ := σ - max 0 (σ - (ℓ - ε)) * ((s - ℓ) / (s - ℓ + ε))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ} {R : RegularBand U g lo hi} {c₂ : ℝ}

/-- Projection to the dome face level `s` along the SAME actual flow of `B`. -/
def faceProjection (B : SmoothTransportFamily U g hg lo hi R) (s : ℝ)
    (x : CappedCylinder (U:Set P)) : CappedCylinder (U:Set P) :=
  B.dynamics.flow x (g x - s)

/-- Laws of the relative collar absorption `ψ : {g ≤ ℓ} ≃ₜ {g ≤ s}` built from the SAME `B`. The deep part
`g ≤ ℓ - ε` is fixed; on the collar it follows the SAME flow line, so it keeps every normal parameter. The
B-transported full belt tube at level `ℓ` goes onto the literal dome face at `s = c₂ + r²/2`. -/
def CollarLaws (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (B : SmoothTransportFamily U g hg lo hi R)
    (ℓ ε : ℝ) (hs : c₂+(handleRadius D₂)^2/2 ∈ Icc lo hi) (hℓ : ℓ ∈ Icc lo hi)
    (ψ : ({x | g x ≤ ℓ} : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x | g x ≤ c₂+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P)))) : Prop :=
  (∀ x, (ψ x).val = B.dynamics.flow x.val (g x.val - collarLift ℓ ε (c₂+(handleRadius D₂)^2/2) (g x.val))) ∧
  (∀ x, g (ψ x).val = collarLift ℓ ε (c₂+(handleRadius D₂)^2/2) (g x.val)) ∧
  (∀ y, (ψ.symm y).val = B.dynamics.flow y.val (g y.val - collarDrop ℓ ε (c₂+(handleRadius D₂)^2/2) (g y.val))) ∧
  (∀ x, g x.val ≤ ℓ - ε → (ψ x).val = x.val) ∧
  (∀ y, g y.val ≤ ℓ - ε → (ψ.symm y).val = y.val) ∧
  (∀ x, g x.val ∈ Icc (ℓ - ε) ℓ →
    faceProjection B (c₂+(handleRadius D₂)^2/2) (ψ x).val = faceProjection B (c₂+(handleRadius D₂)^2/2) x.val) ∧
  (∀ x, ((ψ x).val ∈ range (bottom (U:Set P)) ↔ x.val ∈ range (bottom (U:Set P))) ∧
    ((ψ x).val ∈ range (top (U:Set P)) ↔ x.val ∈ range (top (U:Set P)))) ∧
  (∀ y, ((ψ.symm y).val ∈ range (bottom (U:Set P)) ↔ y.val ∈ range (bottom (U:Set P))) ∧
    ((ψ.symm y).val ∈ range (top (U:Set P)) ↔ y.val ∈ range (top (U:Set P)))) ∧
  (∀ w : BeltTubeDomain D₂,
    (ψ ⟨(B.maps _ hs ℓ hℓ (beltTubeMap D₂ w)).val, le_of_eq (B.maps _ hs ℓ hℓ (beltTubeMap D₂ w)).property⟩).val =
      (beltTubeMap D₂ w).val) ∧
  (∀ w : BeltTubeDomain D₂,
    (ψ.symm ⟨(beltTubeMap D₂ w).val, le_of_eq (beltTubeMap D₂ w).property⟩).val =
      (B.maps _ hs ℓ hℓ (beltTubeMap D₂ w)).val)

/-- An actual OPEN collar of the dome face: every original normal parameter and every height in the open band,
along the SAME flow of `B`, with exact forward and inverse formulas, through the literal dome face. -/
def OpenFaceCollar (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (B : SmoothTransportFamily U g hg lo hi R)
    (hs : c₂+(handleRadius D₂)^2/2 ∈ Ioo lo hi) : Prop :=
  ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ ∃ C : (BeltTubeDomain D₂ × Ioo lo hi) ≃ₜ O,
    (∀ p, (C p).val = B.dynamics.flow (beltTubeMap D₂ p.1).val (c₂+(handleRadius D₂)^2/2 - p.2)) ∧
    (∀ p, g (C p).val = p.2) ∧
    (∀ x : O, (beltTubeMap D₂ (C.symm x).1).val = faceProjection B (c₂+(handleRadius D₂)^2/2) x.val ∧
      ((C.symm x).2 : ℝ) = g x.val) ∧
    (∀ w, (C (w, ⟨_, hs⟩)).val = domeHandle D₂ (domeBeltSource D₂ w))

/-- CP1: for the SAME band transport `B`, a crossing top level `ℓ` and the dome face level
`s = c₂ + r²/2` with `lo < ℓ - ε < ℓ < s < hi`, the collar absorption and the open face collar exist. -/
def relativeCollarTarget : Prop :=
  ∀ (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (B : SmoothTransportFamily U g hg lo hi R) (ℓ ε : ℝ)
    (hs : c₂+(handleRadius D₂)^2/2 ∈ Icc lo hi) (hℓ : ℓ ∈ Icc lo hi) (hε : 0 < ε) (hlo : lo < ℓ - ε)
    (hℓs : ℓ < c₂+(handleRadius D₂)^2/2) (hshi : c₂+(handleRadius D₂)^2/2 < hi),
    (∃ ψ, CollarLaws D₂ B ℓ ε hs hℓ ψ) ∧
    OpenFaceCollar D₂ B ⟨hlo.trans ((sub_lt_self ℓ hε).trans hℓs), hshi⟩

variable {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- CP2: from ORIGINAL data and the EXISTING actual whole single-critical crossing `a = (E ∘ P) ∘ cut`, the relative
collared marked trace `H = ψ ∘ a : cut.adjunction ≃ₜ {g ≤ s}` for ONE produced `B`. -/
def relativeMarkedTraceTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_ : c ∈ allCriticalValues F) {c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (_ : AdjacentGap U g f₀ f₁ c c₃)
    (_ : c+(handleRadius D₂)^2/2 < c₃),
  ∃ (ρ : ℝ) (A : JointRoundings F c ρ) (E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _))
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _)),
    0 < ρ ∧
    (∀ x, (e x).val = E (controlledAllStrataPastingHomeomorph A x).val) ∧
    (∀ x, g x ≤ c - A.b → E x = x ∧ E.symm x = x) ∧
    (∀ z, (a z).val = (e (A.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (a (A.cut.lowerCopy x)).val = x.val) ∧
    (∀ q : A.cut.cells, (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val) ∧
    ∃ (hℓs : c + A.b/4 < c+(handleRadius D₂)^2/2) (lo hi : ℝ) (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R) (ε : ℝ)
      (hs : c+(handleRadius D₂)^2/2 ∈ Icc lo hi) (hℓ : c + A.b/4 ∈ Icc lo hi) (hhi : hi ∈ Icc lo hi)
      (hε : 0 < ε) (hlo : lo < c + A.b/4 - ε) (hshi : c+(handleRadius D₂)^2/2 < hi),
      Icc lo hi ⊆ Ioo c c₃ ∧ c - A.b < c + A.b/4 - ε ∧
      HasBandBeltFramedTransport B D₂ hs hi hhi ∧
      OpenFaceCollar D₂ B ⟨hlo.trans ((sub_lt_self _ hε).trans hℓs), hshi⟩ ∧
      ∃ (ψ : ({x | g x ≤ c + A.b/4} : Set (CappedCylinder (U:Set P))) ≃ₜ
          ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))))
        (H : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P)))),
        CollarLaws D₂ B (c + A.b/4) ε hs hℓ ψ ∧
        (∀ z, (H z).val = (ψ (a z)).val) ∧
        (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val) ∧
        (∀ q : A.cut.cells, (H (A.cut.cellCopy q)).val = (ψ (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩)).val) ∧
        (∀ w : BeltTubeDomain D₂,
          H (a.symm ⟨(B.maps _ hs _ hℓ (beltTubeMap D₂ w)).val,
              le_of_eq (B.maps _ hs _ hℓ (beltTubeMap D₂ w)).property⟩) =
            ⟨(beltTubeMap D₂ w).val, le_of_eq (beltTubeMap D₂ w).property⟩) ∧
        (∀ w : BeltTubeDomain D₂,
          H.symm ⟨(beltTubeMap D₂ w).val, le_of_eq (beltTubeMap D₂ w).property⟩ =
            a.symm ⟨(B.maps _ hs _ hℓ (beltTubeMap D₂ w)).val,
              le_of_eq (B.maps _ hs _ hℓ (beltTubeMap D₂ w)).property⟩) ∧
        (∀ w : BeltTubeDomain D₂, domeHandle D₂ (domeBeltSource D₂ w) = (beltTubeMap D₂ w).val) ∧
        (∀ z, ((H z).val ∈ range (bottom (U:Set P)) ↔ (a z).val ∈ range (bottom (U:Set P))) ∧
          ((H z).val ∈ range (top (U:Set P)) ↔ (a z).val ∈ range (top (U:Set P))))

end Poincare4D.RelativeMarkedTrace

#print Poincare4D.RelativeMarkedTrace.relativeCollarTarget
#print Poincare4D.RelativeMarkedTrace.relativeMarkedTraceTarget
