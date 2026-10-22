import RelativeMarkedTraceTarget

/-!
# CL-ACTUAL-RELATIVE-MARKED-TRACE frozen target (CP3: the remaining marking compatibility, made exact)

After CP1/CP2 (`855cd1050`).
* `cutCellDomeTarget`, to be PROVED: source-side interior-chart confinement. Every interior cut cell point of the
  actual crossing lies in the old `closedHandle` and in the width-`2r` dome of the SAME original chart.
* `CrossingFreeFaceLevel` and `FreeFaceTubeCorrection` are NAMED OPEN raw types. They are the exact E/P-versus-B
  marking compatibility still missing between the cut cells' OWN free-face coordinates and the SAME-B dome face
  carried by `H`:
  - L2c-i: frontier preservation of `E ∘ P` on the cut free face.
  - L2c-ii: relative uniqueness / isotopy-extension of the two normal markings.

  They are NOT inputs to any proved theorem in this scope. They are stated so that the next producer has a precise
  target.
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

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- CP3 (PROVED next): source-side interior-chart confinement. Every point of every interior cut cell of the actual
crossing, `cellMap (.inl p) = closedHandle (F.interior.D p) ∘ interiorParameters`, lies in the width-`2r` dome of the
SAME original chart. So the dome chart coordinates cover the whole source cell. -/
def cutCellDomeTarget : Prop :=
  ∀ (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)),
    T.cellMap (.inl p) q ∈ range (domeHandle (F.interior.D p.val)) ∧
    T.cellMap (.inl p) q ∈ range (closedHandle (F.interior.D p.val))

/-- The free face of an interior cut cell: its belt region `‖y‖ = 1`. -/
def cutFreeFace (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    Set (cellSpace F c (.inl p)) :=
  {q | ‖(q.2 : EuclideanSpace ℝ (Fin (5 - F.interior.k p.val)))‖ = 1}

/-- NAMED OPEN raw type (L2c-i): the existing crossing `e` sends the WHOLE free face of the interior cut cell `p`
into the crossing's outgoing level `ℓ = c + b/4`. This is boundary preservation for `E ∘ P` on the cut cells.
`E ∘ P` is a homeomorphism of closed sets with no exported frontier or chart law, so this is NOT derivable from
the current exports. -/
def CrossingFreeFaceLevel (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Prop :=
  ∀ q ∈ cutFreeFace F c p,
    g (e ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val = c + A.b/4

/-- NAMED OPEN raw type (L2c-ii): a relative ambient correction of the dome-face sublevel, fixed on the deep part,
after which the trace `H` carries the WHOLE interior cut free face EXACTLY onto a closed sub-tube of the literal dome
face. This is the actual uniqueness / isotopy-extension of the two normal markings. It is NOT an input to any proved
theorem here. -/
def FreeFaceTubeCorrection (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    {c' : ℝ} (D₂ : MorseChart 5 2 two_le_five c' fiveModel g) (ε : ℝ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ c'+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Prop :=
  ∃ (J : ({x | g x ≤ c'+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x | g x ≤ c'+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P)))) (κ : ℝ),
    0 < κ ∧ κ < handleRadius D₂ ∧
    (∀ y, g y.val ≤ c + A.b/4 - ε → J y = y) ∧
    (fun q => (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val) '' cutFreeFace F c p =
      (fun w : BeltTubeDomain D₂ => (beltTubeMap D₂ w).val) '' {w | ‖w.1.val‖ ≤ κ}

end Poincare4D.RelativeMarkedTrace

#print Poincare4D.RelativeMarkedTrace.cutCellDomeTarget
#print Poincare4D.RelativeMarkedTrace.CrossingFreeFaceLevel
#print Poincare4D.RelativeMarkedTrace.FreeFaceTubeCorrection
