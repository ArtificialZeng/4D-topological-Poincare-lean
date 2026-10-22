import LocalFixedSheetCore
import FixedSheetRankStep

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualRankTransverseStep ActualRelativePairCover ActualLocalPairTransversality

/-- Literal expanded original target; no additional premise. -/
theorem exact_fixedSheetPatchTarget_raw :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : PartialDiffeomorph MixedModel (𝓘(ℝ,MixedVector)) MixedSpace MixedVector ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (ρ : ℂ → ℝ), ContMDiff IPlane 𝓘(ℝ) ∞ ρ → HasCompactSupport ρ →
    tsupport ρ ⊆ d ⁻¹' e.source → (∀ z, ‖ρ z‖≤1) →
    ∀ (V : Set MixedSpace), IsOpen V →
    (∀ q∈V, d q.1∈e.source ∧ g q.2∈e.source) →
    (∀ q∈V, ρ q.1=1) → ∀ ε>0,
    ∃ (v : Ambient) (β : ℂ → X), ‖v‖<ε ∧
      β=e.patchMap d (fun z=>e (d z)-ρ z • v) ∧
      ContMDiff IPlane JFour ∞ β ∧
      (∀ z, z∉tsupport ρ → β z=d z) ∧
      (∀ z, d z∈e.source → β z∈e.source ∧
        e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε) ∧
      NativeMixedSurjectiveOn β g (V∩a.source) := by
  exact fixedSheetPatchTarget_holds

#print axioms exact_fixedSheetPatchTarget_raw

/-- Literal expanded original target; no additional premise. -/
theorem exact_localFixedSheetTarget_raw :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (U : Set ℂ), IsOpen U → ∀ (x : ℂ) (y : CellBoundary 3), x∈U →
    d x=g y → JFour.IsInteriorPoint (d x) →
    let e:=nativeInteriorChart (d x)
    ∃ (ρ : ℂ → ℝ) (V : Set MixedSpace) (η : ℝ),
      ContMDiff IPlane 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ z,ρ z∈Icc (0:ℝ) 1) ∧ tsupport ρ⊆U∩d ⁻¹' e.source ∧
      IsOpen V ∧ (x,y)∈V ∧
      (∀ q∈V,ρ q.1=1 ∧ d q.1∈e.source ∧ g q.2∈e.source) ∧
      0<η ∧ ContMDiffOn (ICoord.prod IPlane) JFour ∞
        (fun q : Ambient × ℂ=>e.patchMap d (fun z=>e (d z)-ρ z • q.1) q.2)
        (ball 0 η ×ˢ univ) ∧
      ∀ ε>0,∃ (v : Ambient) (β : ℂ → X), ‖v‖<min ε η ∧
        β=e.patchMap d (fun z=>e (d z)-ρ z • v) ∧
        ContMDiff IPlane JFour ∞ β ∧ RelativeReplacement d β U ∧
        (∀ z,d z∈e.source → β z∈e.source ∧
          e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε) ∧
        NativeMixedSurjectiveOn β g V ∧
        (∀ q∈V,∀ h:g q.2=β q.1,IsCompl (mfderiv IPlane JFour β q.1).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv SphereModel JFour g q.2)).range)) := by
  exact localFixedSheetTarget_holds

#print axioms exact_localFixedSheetTarget_raw

/-- Literal expanded original target; no additional premise. -/
theorem exact_fixedSheetRankStepTarget_raw :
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
        e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε := by
  exact fixedSheetRankStepTarget_holds

#print axioms exact_fixedSheetRankStepTarget_raw

end Poincare4D.ActualFixedSheetTransverseStep
