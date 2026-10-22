import ActualTwoTubeCornerNormalFrame
import SmoothSignedBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality TransverseSphereIntersections
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SmoothDisjointSphereArcs

abbrev Plane := ℝ×ℝ
abbrev planeModel := 𝓘(ℝ,Plane)

/-- A polynomial lens with exactly two corners. This is not the smooth round
source carrying the old nonregular circleTime parametrization. -/
def lens : Set Plane := {z | z.1∈Icc (0:ℝ) 1 ∧ z.2∈Icc 0 (z.1*(1-z.1))}
abbrev Lens := ↥lens
def diam (t : ℝ) : Plane := (t,0)
def upper (t : ℝ) : Plane := (t,t*(1-t))
def lensDiam (t : unitInterval) : Lens :=
  ⟨diam t, t.property, le_rfl, mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)⟩
def lensUpper (t : unitInterval) : Lens :=
  ⟨upper t, t.property, mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2), le_rfl⟩

def cornerSourceZero (z : Plane) : Plane := (z.1+z.2,z.2*(1-z.1-z.2))
def cornerSourceOne (z : Plane) : Plane := (1-z.1-z.2,z.2*(1-z.1-z.2))

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Original sheet/tube and SAME smooth arc geometry, not collar success. -/
structure TubeArcData where
  arcs : SmoothCleanArcPair (𝓡∂ 4) X
  u₀ : CellBoundary 3
  v₀ : CellBoundary 3
  u₁ : CellBoundary 3
  v₁ : CellBoundary 3
  meet₀ : normalSlice O T a u₀=normalSlice Q S b v₀
  meet₁ : normalSlice O T a u₁=normalSlice Q S b v₁
  transverse₀ : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u₀ v₀ meet₀
  transverse₁ : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u₁ v₁ meet₁
  left_zero : arcs.leftExtension 0=normalSlice O T a u₀
  right_zero : arcs.rightExtension 0=normalSlice Q S b v₀
  left_one : arcs.leftExtension 1=normalSlice O T a u₁
  right_one : arcs.rightExtension 1=normalSlice Q S b v₁
  left_sheet : ∀ t, arcs.leftExtension t∈range (normalSlice O T a)
  right_sheet : ∀ t, arcs.rightExtension t∈range (normalSlice Q S b)

/-- Exact actual corner-patch germs, with regular source corner coordinates.
The complete old PrescribedPatchData is retained, not only endpoint vectors. -/
def AgreedCornerGerms (A : TubeArcData O T Q S a b) (N : Set Plane) (H : Plane→X) : Prop :=
  (∃ (C : ActualCornerChart O T Q S a b (normalSlice O T a A.u₀)) (ε δ : ℝ)
      (K : Plane→X),
    0<δ ∧ δ≤ε ∧ PrescribedPatchData O T Q S a b C
      A.arcs.leftExtension A.arcs.rightExtension ε K ∧
    IsOpen (cornerSourceZero '' openSquare δ) ∧
    cornerSourceZero '' openSquare δ⊆N ∧
    ∀ z∈openSquare δ, H (cornerSourceZero z)=K z) ∧
  (∃ (C : ActualCornerChart O T Q S a b (normalSlice O T a A.u₁)) (ε δ : ℝ)
      (K : Plane→X),
    0<δ ∧ δ≤ε ∧ PrescribedPatchData O T Q S a b C
      (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) ε K ∧
    IsOpen (cornerSourceOne '' openSquare δ) ∧
    cornerSourceOne '' openSquare δ⊆N ∧
    ∀ z∈openSquare δ, H (cornerSourceOne z)=K z)

/-- OUTPUT: one actual immersion near the COMPLETE frontier, with both whole
edge equations and exact agreed actual corner germs. -/
structure WholeCollar (A : TubeArcData O T Q S a b) where
  neighborhood : Set Plane
  open_neighborhood : IsOpen neighborhood
  frontier_in : frontier lens⊆neighborhood
  map : Plane→X
  smooth : ContMDiffOn planeModel (𝓡∂ 4) ∞ map neighborhood
  rank : ∀ z∈neighborhood, Injective (mfderiv planeModel (𝓡∂ 4) map z)
  left : ∀ t∈Icc (0:ℝ) 1, map (diam t)=A.arcs.leftExtension t
  right : ∀ t∈Icc (0:ℝ) 1, map (upper t)=A.arcs.rightExtension t
  corners : AgreedCornerGerms O T Q S a b A neighborhood map

/-- CP1 remains the genuine missing geometric producer; no successful collar
or desired immersion is a raw input. -/
def wholeWhitneyCollarTarget : Prop :=
  ∀ A : TubeArcData O T Q S a b, Nonempty (WholeCollar O T Q S a b A)

/-- The explicit topological source-boundary comparison must preserve the old
circleTime parameters and the upper/lower branch of the SAME original circle. -/
def BoundaryComparison (E : Lens ≃ₜ ClosedDisk) : Prop :=
  (∀ t : unitInterval, ∃ z : Circle,
    E (lensDiam t)=⟨z.val,sphere_subset_closedBall z.property⟩ ∧ circleTime z=t ∧ 0≤z.val.im) ∧
  (∀ t : unitInterval, ∃ z : Circle,
    E (lensUpper t)=⟨z.val,sphere_subset_closedBall z.property⟩ ∧ circleTime z=t ∧ z.val.im≤0)

def sourceComparisonTarget : Prop := ∃ E : Lens ≃ₜ ClosedDisk, BoundaryComparison E

/-- CP2 raw Final: old continuous filling of THESE arcs, CP1 collar and one
new continuous filling agreeing with that collar on an OPEN boundary germ.
No smoothing or framed/embedded disk is part of this output. -/
def wholeWhitneyFillingTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (C : WholeCollar O T Q S a b A) (E : Lens ≃ₜ ClosedDisk),
      BoundaryComparison E ∧ ∃ F : C(Lens,X),
        (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
        (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
        ∃ N : Set Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆C.neighborhood ∧
          ∀ z : Lens, z.val∈N → F z=C.map z.val

end Poincare4D.WholeWhitneyCollar
