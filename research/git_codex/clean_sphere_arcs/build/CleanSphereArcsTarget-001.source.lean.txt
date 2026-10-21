import WhitneyCircleTarget
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.CleanSphereArcs
universe u
open ActualWhitneyCircle

abbrev Plane := ℝ × ℝ
abbrev SphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The literal affine segment and the literal two-segment parametrization. -/
def segmentPoint (a b : Plane) (t : ℝ) : Plane := (1-t) • a + t • b

def polygonPoint (a c b : Plane) (t : unitInterval) : Plane :=
  if (t : ℝ) ≤ 1/2 then segmentPoint a c (2*(t : ℝ))
  else segmentPoint c b (2*(t : ℝ)-1)

def planarCleanArcTarget : Prop :=
  ∀ (F : Set Plane), F.Finite → ∀ (a b : Plane), a ≠ b → a ∉ F → b ∉ F →
    ∃ c : Plane, ∃ γ : C(unitInterval,Plane),
      (∀ t, γ t = polygonPoint a c b t) ∧ Injective γ ∧
      γ 0 = a ∧ γ 1 = b ∧ ∀ t, γ t ∉ F

def sphereFiniteAvoidanceTarget : Prop :=
  ∀ (F : Set SphereTwo), F.Finite → ∀ (a b : SphereTwo), a ≠ b → a ∉ F → b ∉ F →
    ∃ γ : C(unitInterval,SphereTwo), Injective γ ∧
      γ 0 = a ∧ γ 1 = b ∧ ∀ t, γ t ∉ F

/-- Entire arcs stay on the original sheets. Every interior arc point avoids
the actual common image, including the two endpoints by injectivity. -/
def SphereSheetArcConclusion {V : Type u} [TopologicalSpace V]
    (f g : C(SphereTwo,V)) (x y : V) (A : CleanArcPair V) : Prop :=
  A.left 0 = x ∧ A.left 1 = y ∧ A.right 0 = x ∧ A.right 1 = y ∧
  (∀ t, A.left t ∈ range f) ∧ (∀ t, A.right t ∈ range g) ∧
  (∀ t, t ≠ 0 → t ≠ 1 → A.left t ∉ range f ∩ range g) ∧
  (∀ t, t ≠ 0 → t ≠ 1 → A.right t ∉ range f ∩ range g)

/-- Frozen exact original finite-intersection target. Clean arcs are OUTPUT. -/
def cleanSphereSheetArcsTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)), Injective f → Injective g →
    (range f ∩ range g).Finite → ∀ (x y : V),
    x ∈ range f ∩ range g → y ∈ range f ∩ range g → x ≠ y →
    ∃ A : CleanArcPair V, SphereSheetArcConclusion f g x y A

end Poincare4D.CleanSphereArcs
