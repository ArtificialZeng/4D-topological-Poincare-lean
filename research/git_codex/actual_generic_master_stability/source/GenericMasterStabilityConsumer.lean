import GenericMasterStability

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGenericMasterStability
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalPairTransversality
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition ActualLocalTripleExclusion ActualFiniteTripleExclusion

/-- One ball for a fixed finite actual master family. Self-transversality
is an original input and must persist at ALL new coincidences. -/
theorem exists_generic_master_stability :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (n : ℕ) (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (_hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (B : Fin n → Set ℂ) (_hB : ∀ i, IsCompact (B i))
    (_hsupp : ∀ i, tsupport (ρ i)⊆B i) (_hbound : ∀ i z, ‖ρ i z‖≤1)
    (_hchart : ∀ i, MapsTo d (B i) (e i).source)
    (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (_htrans : NativeSelfTransverse d S) (_htriple : selfTriples d S = ∅),
    ∃ η : ℝ, 0<η ∧ ∃ ε : ℝ, 0<ε ∧
      (∀ k : Fin (n+1), ContMDiffOn (JointModel n) JFour ∞
        (uncurry (prefixFamily e ρ d k.val)) (ball 0 η ×ˢ univ)) ∧
      ∀ v : Parameters n, ‖v‖<η →
        (∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d v) z)) ∧
        (∀ z∈S, JFour.IsInteriorPoint (masterFamily e ρ d v z)) ∧
        NativeSelfTransverse (masterFamily e ρ d v) S ∧
        selfTriples (masterFamily e ρ d v) S = ∅ ∧
        (∀ x∈S, ∀ y∈S, dist x y<ε → masterFamily e ρ d v x=masterFamily e ρ d v y → x=y) ∧
        ∀ k : Fin (n+1), ∀ j, MapsTo (prefixFamily e ρ d k.val v) (B j) (e j).source
 := by
  exact genericMasterStabilityTarget_holds

end Poincare4D.ActualGenericMasterStability
