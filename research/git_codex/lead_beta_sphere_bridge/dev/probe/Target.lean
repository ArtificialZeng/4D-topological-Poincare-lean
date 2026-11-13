import ActualBetaRecognitionTarget
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaSphereBridge
universe u v s t

def imageMap {X : Type u} {Y : Type v} (q : X → Y) (U : Set X) (x : U) : ↥(q '' U) :=
  ⟨q x,⟨x,x.property,rfl⟩⟩

/-- Uniform relative sphere approximation. No fine approximation is assumed. -/
def UniformRelative {S : Type s} {T : Type t} [MetricSpace S] [MetricSpace T]
    (f : C(S,T)) (C : Set T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : S ≃ₜ T,
    (∀ x, dist (f x) (h x) < ε) ∧ ∀ x, f x ∈ C → h x = f x

/-- Explicit compactification comparison and a regular tail. The compact-core
field is stronger than fixing infinity alone. No approximation conclusion field. -/
structure CompactCoreData {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U A : Set X) (S : Type s) (T : Type t)
    [MetricSpace S] [CompactSpace S] [MetricSpace T] [CompactSpace T] where
  a : S
  b : T
  i : ↥U ≃ₜ ↥({a}ᶜ : Set S)
  j : ↥(q '' U) ≃ₜ ↥({b}ᶜ : Set T)
  f : C(S,T)
  infty : f a = b
  infty_fiber : ∀ z, f z = b → z = a
  commute : ∀ x : ↥U, (j (imageMap q U x) : T) = f (i x)
  C : Set T
  closed : IsClosed C
  regular : ∀ y ∈ C, ∀ z w, f z = y → f w = y → z = w
  infty_mem : b ∈ C
  protects : ∀ x : ↥U, (x : X) ∈ A → f (i x) ∈ C
  K : Set ↥U
  compact : IsCompact K
  regular_tail : ∀ x : ↥U, x ∉ K → f (i x) ∈ C

/-- Conditional B10 with an explicit compact active core; not actual β geometry. -/
def compactCoreBridgeTarget : Prop :=
  ∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U A : Set X), IsProperMap q → Function.Surjective q →
    IsOpen U → IsOpen (q '' U) → q ⁻¹' (q '' U) = U →
    (∀ x, x ∉ U → ∀ z, q z = q x → z = x) →
    ∀ (S : Type s) (T : Type t) [MetricSpace S] [CompactSpace S]
      [MetricSpace T] [CompactSpace T] (d : CompactCoreData q U A S T),
      UniformRelative d.f d.C → CollarEndpoint.RelativeMajorantApproximation q A

/-- The sphere-theorem application is distinct from compactification geometry. -/
def sphereUniformTarget : Prop :=
  ∀ (f : C(DiagramSphere,DiagramSphere)), Function.Surjective f →
    HasFlatCellNeighborhoods (SingularValues f) → IsNowhereDense (SingularValues f) →
    ∀ C : Set DiagramSphere, IsClosed C → Disjoint C (SingularValues f) →
      UniformRelative f C
end Poincare4D.BetaSphereBridge
