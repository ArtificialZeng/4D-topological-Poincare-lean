import ManifoldCompletionConsumer
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionSelfPairs
open ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The ACTUAL off-diagonal self-pairs of the original map on S. -/
def selfPairs (d : ℂ→X) (S : Set ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈S ∧ p.2∈S ∧ p.1≠p.2 ∧ d p.1=d p.2}

/-- Equality-certified transport of ACTUAL target tangent fibres. -/
def tangentTransport {a b : X} (h : a=b) : TangentSpace JFour a ≃L[ℝ] TangentSpace JFour b := by
  subst b
  exact ContinuousLinearEquiv.refl ℝ _

/-- Honest complementary ACTUAL tangent ranges at each distinct self-pair.
The y-derivative is transported along d y=d x into the SAME tangent fibre.
This is an additional geometric input, never inferred from rank two. -/
def NativeSelfTransverse (d : ℂ→X) (S : Set ℂ) : Prop :=
  ∀ x∈S, ∀ y∈S, x≠y → ∀ h : d x=d y,
    let A := (mfderiv IPlane JFour d x).toLinearMap
    let B := ((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour d y)).toLinearMap
    Disjoint (LinearMap.range A) (LinearMap.range B) ∧ LinearMap.range A ⊔ LinearMap.range B=⊤

def doublePointImages (d : ℂ→X) (S : Set ℂ) : Set X := d '' (Prod.fst '' selfPairs d S)

/-- A genuine fixed-point-free involution ON the actual self-pair subtype. -/
def ActualPairInvolution (d : ℂ→X) (S : Set ℂ) : Prop :=
  ∃ τ : selfPairs d S→selfPairs d S, Involutive τ ∧ (∀ p, τ p≠p) ∧
    ∀ p, (τ p:ℂ × ℂ)=Prod.swap (p:ℂ × ℂ)

/-- RAW rank/interior input; no local embedding cover or global chart. -/
def uniformSeparationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (_hinterior : ∀ x∈S, JFour.IsInteriorPoint (d x)),
    ∃ ε : ℝ, 0<ε ∧ ∀ x∈S, ∀ y∈S, dist x y<ε → d x=d y → x=y

def compactSelfPairsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (_hinterior : ∀ x∈S, JFour.IsInteriorPoint (d x)), IsCompact (selfPairs d S)

/-- RAW conditional transverse geometry. No isolation/finiteness is input,
and neither generic self-transversality nor absence of triples is output. -/
def finiteTransverseSelfPairsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (_hinterior : ∀ x∈S, JFour.IsInteriorPoint (d x)) (_htrans : NativeSelfTransverse d S),
    (∀ p∈selfPairs d S, ∃ V : Set (ℂ × ℂ), V∈𝓝 p ∧ ∀ q∈V, q∈selfPairs d S → q=p) ∧
    (selfPairs d S).Finite ∧ ActualPairInvolution d S ∧ (doublePointImages d S).Finite

/-- ORIGINAL raw immersion inputs only. A genuine strengthened consumer of
preceding finite producers retains interior, derives clauses 1/2, and makes
clause 3 conditional on self-transversality of the ACTUAL produced d. -/
def originalRawConsumerTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ→X) (_hδ : Continuous δ) (S N U : Set ℂ)
    (_hS : IsCompact S) (_hN : IsCompact N) (_hU : IsOpen U) (_hNU : N⊆U) (_hUS : U⊆S)
    (_hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (_himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)),
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U ∧
      (∃ ε : ℝ, 0<ε ∧ ∀ x∈S, ∀ y∈S, dist x y<ε → d x=d y → x=y) ∧
      IsCompact (selfPairs d S) ∧
      (NativeSelfTransverse d S → (selfPairs d S).Finite ∧ ActualPairInvolution d S ∧
        (doublePointImages d S).Finite)

end Poincare4D.ActualImmersionSelfPairs
