import UnitRelativeIntegerMain
import UnitGClearMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitGClearIntegerRepair
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapCommonOrientation ActualUnitCapRelativeIntegerChange

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X} {caller : ℝ}

/-- A real g-clear support is chosen BEFORE the same all-integer family.
The old cap/g and all original source pairs are preserved literally. -/
structure UnitGClearIntegerRepairData (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (g : ℂ → X) (C : Set ℂ) (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ) where
  O : Set X
  open_O : IsOpen O
  subset_U : O⊆U
  contains_anchor : cap (theta0 : ℂ)∈O
  g_clear : Disjoint O (g '' C)
  E : PolarRoom cap c theta0 beta a O
  F : UnitCommonOrientationFamilyData Dold.coordinates E caller
  repair : UnitRelativeIntegerData M Dold F
  mixed : ∀ (m : ℤ) (x : ℂ),x∈disk → ∀ y∈C,
    (F.L m).capNew x=g y ↔ cap x=g y
  mixed_pairs : ∀ m : ℤ,
    {p : ℂ × ℂ | p.1∈disk ∧ p.2∈C ∧ (F.L m).capNew p.1=g p.2}=
    {p : ℂ × ℂ | p.1∈disk ∧ p.2∈C ∧ cap p.1=g p.2}
  mixed_germ : ∀ (m : ℤ) (x : ℂ),x∈disk →
    (cap x∈g '' C ∨ (F.L m).capNew x∈g '' C) → (F.L m).capNew=ᶠ[𝓝 x] cap

def unitGClearIntegerRepairTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (_hC : IsCompact C) (_hg : ContinuousOn g C)
    (hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
    (_oldHint : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma),
    IsOpen U → cap (theta0 : ℂ)∈U → cap (theta0 : ℂ)∉g '' C →
    0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    Nonempty (UnitGClearIntegerRepairData M Dold g C theta0 a U caller)

end Poincare4D.ActualUnitGClearIntegerRepair
#print axioms Poincare4D.ActualUnitGClearIntegerRepair.unitGClearIntegerRepairTarget
