import ActualSelfPairsConsumer
import DifferentialGeometry.Topology.Manifold.TransversePerturbation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalPairTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ActualImmersionSelfPairs

/-- Surjectivity of the actual pair coincidence derivative, without a chosen
successful chart derivative or inverse as input. -/
def NativePairSurjectiveOn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (β : ℂ → X) (V : Set (ℂ × ℂ)) : Prop :=
  ∀ p∈V, β p.1=β p.2 → Surjective
    ((show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.fst) p) -
     (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.snd) p))

/-- Actual same-fibre complementary tangent ranges at the coincident pairs. -/
def NativePairComplementaryOn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (β : ℂ → X) (V : Set (ℂ × ℂ)) : Prop :=
  ∀ p∈V, ∀ h : β p.1=β p.2,
    let A := (mfderiv IPlane JFour β p.1).toLinearMap
    let B := ((tangentTransport h.symm).toContinuousLinearMap.comp
      (mfderiv IPlane JFour β p.2)).toLinearMap
    Injective A ∧ Injective B ∧ Disjoint (LinearMap.range A) (LinearMap.range B) ∧
      LinearMap.range A ⊔ LinearMap.range B=⊤

/-- RAW local Sard perturbation at one actual original distinct coincidence.
Only the left point belongs to the permitted open region. The target chart is
canonically produced from actual interiority, never supplied as an assumption.
There is no global rank-preservation or genericity conclusion. -/
def localPairTransversalityTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (U : Set ℂ) (_hU : IsOpen U) (x y : ℂ) (_hx : x∈U)
    (_hne : x≠y) (_hxy : d x=d y) (_hint : JFour.IsInteriorPoint (d x)),
    let e := nativeInteriorChart (d x)
    ∃ (ρ : ℂ → ℝ) (V : Set (ℂ × ℂ)) (η : ℝ),
      ContMDiff IPlane 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ z, ρ z∈Icc (0 : ℝ) 1) ∧ tsupport ρ⊆U∩d ⁻¹' e.source ∧
      IsOpen V ∧ (x,y)∈V ∧
      (∀ p∈V, ρ p.1=1 ∧ ρ p.2=0 ∧ d p.1∈e.source ∧ d p.2∈e.source) ∧
      0<η ∧
      ContMDiffOn (ICoord.prod IPlane) JFour ∞
        (fun q : Ambient × ℂ => e.patchMap d (fun z => e (d z)-ρ z • q.1) q.2)
        (ball 0 η ×ˢ univ) ∧
      ∀ ε>0, ∃ (v : Ambient) (β : ℂ → X), ‖v‖<min ε η ∧
        β=e.patchMap d (fun z => e (d z)-ρ z • v) ∧
        ContMDiff IPlane JFour ∞ β ∧ RelativeReplacement d β U ∧
        (∀ z, d z∈e.source → β z∈e.source ∧
          e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε) ∧
        NativePairSurjectiveOn β V ∧ NativePairComplementaryOn β V

end Poincare4D.ActualLocalPairTransversality
