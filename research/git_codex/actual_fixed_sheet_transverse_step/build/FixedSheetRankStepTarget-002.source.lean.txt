import FixedSheetTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ActualRankTransverseStep
open ActualRelativePairCover ActualLocalPairTransversality

/-- One actual mixed Sard step, with the original second sheet unchanged.
The input only contains conditions already achieved on old compact regions;
new mixed transversality on V is produced. The arbitrary open parameter gate
and finite future-chart constraints are retained for finite induction.
No globally transverse replacement or successful parameter ball is assumed. -/
def fixedSheetRankStepTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Finite ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : PartialDiffeomorph MixedModel (𝓘(ℝ,MixedVector)) MixedSpace MixedVector ∞)
    (d : ℂ → X) (g : DifferentialGeometry.Topology.CellBoundary 3 → X)
    (_hd : ContMDiff IPlane JFour ∞ d) (_hg : ContMDiff SphereModel JFour ∞ g)
    (ρ : ℂ → ℝ) (_hρ : ContMDiff IPlane 𝓘(ℝ) ∞ ρ)
    (_hcompact : HasCompactSupport ρ) (_hsupport : tsupport ρ⊆d ⁻¹' e.source)
    (_hbound : ∀ z, ‖ρ z‖≤1)
    (U : Set ℂ) (_hsuppU : tsupport ρ⊆U)
    (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (Lself : Set (ℂ × ℂ)) (_hLself : IsCompact Lself)
    (_hself : NativePairSurjectiveOn d Lself)
    (Lmix V : Set MixedSpace) (_hLmix : IsCompact Lmix)
    (_hmix : NativeMixedSurjectiveOn d g Lmix) (_hV : IsOpen V)
    (_hpairs : ∀ q∈V, d q.1∈e.source ∧ g q.2∈e.source)
    (_hone : ∀ q∈V, ρ q.1=1)
    (C : ι → Set ℂ) (O : ι → Set X)
    (_hC : ∀ j, IsCompact (C j)) (_hO : ∀ j, IsOpen (O j))
    (_hdCO : ∀ j, MapsTo d (C j) (O j))
    (G : Set Ambient) (_hG : IsOpen G) (_h0G : (0 : Ambient)∈G)
    (ε : ℝ) (_hε : 0<ε),
    ∃ (v : Ambient) (β : ℂ → X), ‖v‖<ε ∧ v∈G ∧
      β=e.patchMap d (fun z => e (d z)-ρ z • v) ∧
      ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      NativePairSurjectiveOn β Lself ∧
      NativeMixedSurjectiveOn β g (Lmix∪(V∩a.source)) ∧
      (∀ j, MapsTo β (C j) (O j)) ∧
      (∀ z, z∉tsupport ρ → β z=d z) ∧ RelativeReplacement d β U ∧
      ∀ z, d z∈e.source → β z∈e.source ∧
        e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε

end Poincare4D.ActualFixedSheetTransverseStep
