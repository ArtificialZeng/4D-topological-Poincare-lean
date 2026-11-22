import GPLUpdate
import GPLCarrier

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- The closed ball for the metric stored in the original GPL geometry. -/
def Geometry.captureBall (D : Geometry M) (x : M.Space) (r : ℝ) : Set M.Space :=
  {y | D.metric.dist y x ≤ r}

open Classical in
/-- Exactly the original pieces whose interiors meet the window fibre over the centre. -/
def Window.captureIndices (W : Window D S) (x : M.Space) : Finset (Fin W.count) :=
  Finset.univ.filter fun i =>
    ∃ a ∈ W.window, a ∈ interior (W.piece i).compactSet ∧ M.into (f a) = x

/-- A restriction of each selected original piece to the literal window and ball.
Each output Piece supplies a global smooth extension and its open equality domain. -/
structure WindowCapture (W : Window D S) (x : M.Space) (η : ℝ)
    (j : Fin D.atlas.count) where
  piece : ↥(W.captureIndices x) → Piece D S
  same_center : ∀ i, (piece i).center = (W.piece i.val).center
  common_slot : ∀ i, (piece i).slot = j
  restricted : ∀ i, (piece i).compactSet =
    (W.window ∩ (W.piece i.val).compactSet) ∩ (M.into ∘ f) ⁻¹' D.captureBall x (2 * η)
  old_chart : ∀ i ∈ W.captureIndices x, D.captureBall x (2 * η) ⊆
    (M.charts.chart (D.atlas.anchor (W.piece i).slot)).source
  covers : ∀ a ∈ W.window, M.into (f a) ∈ D.captureBall x (2 * η) →
    ∃ i : ↥(W.captureIndices x), a ∈ interior (W.piece i.val).compactSet ∧
      a ∈ (piece i).compactSet

/-- The two native windows in the same original ambient chart. -/
structure CommonCapture (P : Problem D S T) (x : M.Space) where
  slot : Fin D.atlas.count
  η : ℝ
  positive : 0 < η
  ball_region : D.captureBall x (2 * η) ⊆ P.region \ P.fixedSet
  ball_chart : D.captureBall x (2 * η) ⊆ (M.charts.chart (D.atlas.anchor slot)).source
  first : WindowCapture P.first x η slot
  second : WindowCapture P.second x η slot

/-- The geometry is the original problem and an actual incidence in the two windows. -/
def commonCaptureTarget (P : Problem D S T) (x : M.Space) : Prop :=
  x ∈ P.region \ P.fixedSet →
  (∃ a ∈ P.first.window, M.into (f a) = x) →
  (∃ b ∈ P.second.window, M.into (g b) = x) →
  Nonempty (CommonCapture P x)

/-- A proposed new common endpoint in the smaller ball is enough to identify
the original branch indices and read both original maps in the common chart. -/
def captureEndpointTarget {P : Problem D S T} {x : M.Space} (C : CommonCapture P x) : Prop :=
  ∀ (a : A) (b : B) (y : M.Space),
    y = M.into (g b) →
    D.metric.dist y x < C.η →
    D.metric.dist y (M.into (f a)) < min (P.buffer / 2) C.η →
    a ∈ P.first.window ∧ b ∈ P.second.window ∧
    ∃ (i : ↥(P.first.captureIndices x)) (k : ↥(P.second.captureIndices x)),
      a ∈ (C.first.piece i).compactSet ∧ b ∈ (C.second.piece k).compactSet ∧
      (C.first.piece i).extension ((S.source.chart (P.first.piece i.val).center) a) =
        (M.charts.chart (D.atlas.anchor C.slot)) (M.into (f a)) ∧
      (C.second.piece k).extension ((T.source.chart (P.second.piece k.val).center) b) =
        (M.charts.chart (D.atlas.anchor C.slot)) y

end Poincare4D.GPL.Global
