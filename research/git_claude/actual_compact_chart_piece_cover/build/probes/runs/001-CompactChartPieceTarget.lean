import IncomingAtlas
import ManifoldRelativeTarget

/-! # CL-RESUME-COMPACT-CHART-PIECE-COVER: frozen targets

The consumer is root's frozen `localBranchReadoutTarget` (`66f71a17b`). Its `branchCoord` is a globally smooth map into
`Ambient = ℂ × ℂ`, but the ACTUAL chart `lChartDiffeo … (i b)` is smooth only on its source. These targets turn ANY
globally smooth `g : ℂ → Ambient` and ANY actual chart `φ` into finitely many GLOBAL smooth plane pieces over any
compact parameter set `K` on which `g` lands in the chart source. No global smoothness of `φ`, extension or cover is
assumed, and source membership is assumed ONLY on `K` (`K = ∅` allowed).

1. `chartLocalPieceTarget`: at any `x` with `g x ∈ φ.source` there are `δ > 0` with `g '' closedBall x δ ⊆ φ.source`
   and a GLOBALLY smooth `e` with `e y = φ (g y)` on `closedBall x δ`.
2. `chartCompactPieceCoverTarget` (the contract's form): finite smooth `e i` with compact `L i`, and every `x ∈ K` lies
   in some `L i` with `e i x = φ (g x)`.
3. `chartCompactPieceFaithfulTarget`: the same, and moreover `g y ∈ φ.source ∧ e i y = φ (g y)` on EVERY `y ∈ L i`, so
   no piece adds spurious image.
4. `ieChartCompactPieceCoverTarget`: the specialization root uses, `φ = lChartDiffeo (ieFamily T v) idx` with
   `g x ∈ fSrc T v idx`, and the value `e i x = fMap T v idx ⟨g x, hx⟩`.

NOT claimed: a full C3 cover, Whitney/DET, the original theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualCompactChartPieceCover
open Set Metric Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartDiffeo lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)

/-- **Frozen generic local target.** -/
def chartLocalPieceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (φ : PartialDiffeomorph ICoord JFour Ambient X ∞) (g : ℂ → Ambient), ContDiff ℝ ∞ g →
    ∀ x : ℂ, g x ∈ φ.source →
      ∃ δ : ℝ, 0 < δ ∧ g '' closedBall x δ ⊆ φ.source ∧
        ∃ e : ℂ → X, ContMDiff IPlane JFour ∞ e ∧ ∀ y ∈ closedBall x δ, e y = φ (g y)

/-- **Frozen generic finite target** (the contract's form). -/
def chartCompactPieceCoverTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (φ : PartialDiffeomorph ICoord JFour Ambient X ∞) (g : ℂ → Ambient), ContDiff ℝ ∞ g →
    ∀ K : Set ℂ, IsCompact K → (∀ x ∈ K, g x ∈ φ.source) →
      ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
        (∀ x ∈ K, ∃ i, x ∈ L i ∧ e i x = φ (g x))

/-- **Frozen faithful finite target**: the pieces agree with `φ ∘ g` on ALL of their parameter sets. -/
def chartCompactPieceFaithfulTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (φ : PartialDiffeomorph ICoord JFour Ambient X ∞) (g : ℂ → Ambient), ContDiff ℝ ∞ g →
    ∀ K : Set ℂ, IsCompact K → (∀ x ∈ K, g x ∈ φ.source) →
      ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
        (∀ x ∈ K, ∃ i, x ∈ L i ∧ e i x = φ (g x)) ∧
        (∀ i, ∀ y ∈ L i, g y ∈ φ.source ∧ e i y = φ (g y))

/-- **Frozen `ieSet` specialization**: the actual `ieFamily` chart, source `fSrc`, value `fMap`. -/
def ieChartCompactPieceCoverTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (idx : FIndex T v) (g : ℂ → Ambient), ContDiff ℝ ∞ g →
    ∀ K : Set ℂ, IsCompact K → (∀ x ∈ K, g x ∈ fSrc T v idx) →
      letI := lChartedSpace (ieFamily T v)
      ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T v, ∃ L : Fin n → Set ℂ,
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
        (∀ x ∈ K, ∀ hx : g x ∈ fSrc T v idx, ∃ i, x ∈ L i ∧ e i x = fMap T v idx ⟨g x, hx⟩) ∧
        (∀ i, ∀ y ∈ L i, ∃ hy : g y ∈ fSrc T v idx, e i y = fMap T v idx ⟨g y, hy⟩)

/-- **The frozen full target.** -/
def compactChartPieceTarget : Prop :=
  chartLocalPieceTarget ∧ chartCompactPieceCoverTarget ∧ chartCompactPieceFaithfulTarget ∧
    ieChartCompactPieceCoverTarget

/-- The frozen literal raw consumer. -/
theorem compactChartPieceExactRaw (h : compactChartPieceTarget) : compactChartPieceTarget := h

end Poincare4D.ActualCompactChartPieceCover
#print axioms Poincare4D.ActualCompactChartPieceCover.compactChartPieceExactRaw
