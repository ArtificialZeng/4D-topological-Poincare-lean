import UnitSelfPairMain
import TransverseSelfPairGeometry
import NativeComplementaryDifferenceCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalBoundarySelfCleaning ActualOriginalMixedTransversality
open ActualDoublePointNormalForm ActualOriginalIsolatedMixedPlumbing
open ActualUnitCapSelfPairPreservation ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Literal ordered complex-source mixed pairs, including the empty case. -/
def mixedPairs (f g : ℂ → X) (C : Set ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈disk ∧ p.2∈C ∧ f p.1=g p.2}

def mixedSources (f g : ℂ → X) (C : Set ℂ) : Set ℂ :=
  {z | z∈disk ∧ f z∈g '' C}

def nativeMixedDifference (f g : ℂ → X) (p : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
    mfderiv (IPlane.prod IPlane) JFour (f ∘ Prod.fst) p) -
  (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
    mfderiv (IPlane.prod IPlane) JFour (g ∘ Prod.snd) p)

/-- Honest OLD hypotheses when used as input; no repaired success clauses. -/
structure NativeCapLedger (f g : ℂ → X) (C : Set ℂ) : Prop where
  self_transverse : NativeSelfTransverse f disk
  no_self_triples : selfTriples f disk=∅
  self_pairs_finite : (selfPairs f disk).Finite
  boundary_clean : BoundarySelfClean f
  mixed_transverse : PlaneMixedSurjectiveOn f g (disk ×ˢ C)
  mixed_pairs_finite : (mixedPairs f g C).Finite
  two_cap_one_g : ∀ x∈disk,∀ x'∈disk,∀ y∈C,
    x≠x' → f x=f x' → f x=g y → False
  one_cap_two_g : ∀ x∈disk,∀ y∈C,∀ y'∈C,
    y≠y' → g y=g y' → f x=g y → False

/-- Actual same-family ledger, with genuine unchanged physical values and
native tangent-transport/difference maps. No old full annulus is copied. -/
structure RepairedNativeLedger {cap g : ℂ → X} {C : Set ℂ}
    {hc : ContMDiff IPlane JFour ∞ cap}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ}
    {M : MarkedBoundaryFrame cap c beta}
    {Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma}
    {theta0 : Circle} {a : ℝ} {U : Set X} {caller : ℝ}
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller) (m : ℤ) : Prop where
  generic : NativeCapLedger (R.repaired.F.L m).capNew g C
  smooth : ContMDiff IPlane JFour ∞ (R.repaired.F.L m).capNew
  immersion : ∀ z∈disk,Injective (mfderiv IPlane JFour (R.repaired.F.L m).capNew z)
  self_pairs_eq : selfPairs (R.repaired.F.L m).capNew disk=selfPairs cap disk
  self_images_eq : doublePointImages (R.repaired.F.L m).capNew disk=doublePointImages cap disk
  self_images_finite : (doublePointImages (R.repaired.F.L m).capNew disk).Finite
  pair_involution : ActualPairInvolution (R.repaired.F.L m).capNew disk
  self_germs : ∀ x∈disk,∀ y∈disk,x≠y →
    (cap x=cap y ∨ (R.repaired.F.L m).capNew x=(R.repaired.F.L m).capNew y) →
    ((R.repaired.F.L m).capNew=ᶠ[𝓝 x] cap) ∧ ((R.repaired.F.L m).capNew=ᶠ[𝓝 y] cap)
  self_values : ∀ x∈disk,∀ y∈disk,x≠y →
    (cap x=cap y ∨ (R.repaired.F.L m).capNew x=(R.repaired.F.L m).capNew y) →
    (R.repaired.F.L m).capNew x=cap x ∧ (R.repaired.F.L m).capNew y=cap y
  self_difference : ∀ x∈disk,∀ y∈disk,∀ h : (R.repaired.F.L m).capNew y=(R.repaired.F.L m).capNew x,
    x≠y → ∀ hold : cap y=cap x,
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      nativeDifference (R.repaired.F.L m).capNew (R.repaired.F.L m).capNew x y
        ((R.repaired.F.L m).capNew x) rfl h)=
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      nativeDifference cap cap x y (cap x) rfl hold)
  self_difference_surjective : ∀ x∈disk,∀ y∈disk,x≠y →
    ∀ h : (R.repaired.F.L m).capNew y=(R.repaired.F.L m).capNew x,
    Surjective (nativeDifference (R.repaired.F.L m).capNew (R.repaired.F.L m).capNew
      x y ((R.repaired.F.L m).capNew x) rfl h)
  mixed_pairs_eq : mixedPairs (R.repaired.F.L m).capNew g C=mixedPairs cap g C
  mixed_sources_eq : mixedSources (R.repaired.F.L m).capNew g C=mixedSources cap g C
  mixed_sources_finite : (mixedSources (R.repaired.F.L m).capNew g C).Finite
  mixed_germs : ∀ x∈disk,∀ y∈C,(R.repaired.F.L m).capNew x=g y →
    (R.repaired.F.L m).capNew=ᶠ[𝓝 x] cap
  mixed_values : ∀ x∈disk,∀ y∈C,(R.repaired.F.L m).capNew x=g y →
    (R.repaired.F.L m).capNew x=cap x
  mixed_difference : ∀ p∈mixedPairs (R.repaired.F.L m).capNew g C,
    nativeMixedDifference (R.repaired.F.L m).capNew g p=nativeMixedDifference cap g p
  mixed_image_injective : Injective (fun p : mixedPairs (R.repaired.F.L m).capNew g C =>
    (R.repaired.F.L m).capNew p.val.1)
  g_double_images_clear : Disjoint ((R.repaired.F.L m).capNew '' disk) (doublePointImages g C)

/-- Strong raw fixes SAME actual R and every SAME L m. -/
def repairedNativeLedgerChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ)
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
    NativeCapLedger cap g C → ∀ m : ℤ,RepairedNativeLedger R m

/-- Primitive-only factory: unique anchor is discharged by OLD boundary clean.
All old genericity inputs are explicit, no successful new R/F/ledger is input. -/
def repairedNativeLedgerPrimitiveTarget : Prop :=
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
    (∀ u : Circle,((u : ℂ),beta)∈c.source) → NativeCapLedger cap g C →
    ∃ R : UnitSelfGClearRepairData M Dold g C theta0 a U caller,
      ∀ m : ℤ,RepairedNativeLedger R m
end Poincare4D.ActualRepairedCapNativeLedger
#print axioms Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerChosenTarget
#print axioms Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerPrimitiveTarget
