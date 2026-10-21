import SignedWhitneyFillings

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped BigOperators

namespace Poincare4D.SignedWhitneyFillings
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle
open ProperCobordism ActualRegularMiddleLevelBoundary ActualDETLevelComponent

/-- Original-type Core consumer on the SAME actual working component of the
original full capped-W level. Its group is literally that component's π₁ at
W.base. Pairing, clean circles and continuous exact-boundary disks are OUTPUT;
ambient SC and Boundaryless W are not inputs. Simultaneous disjointness is
supplied by the separate genuine CLI4-network Final consumer. -/
theorem native_signed_whitney_core {P : Type} [TopologicalSpace P] [T2Space P]
    (U : TopologicalSpace.Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ)
    (v₀ : FullLevel U g c)
    (f h : C(SphereTwo,LevelComponent U g c v₀)) (hf : Injective f) (hh : Injective h)
    (hfinite : (range f ∩ range h).Finite) (W : SheetWhiskers f h)
    (sign : ActualIntersection f h → ℤ) (hsign : ∀ x, sign x = 1 ∨ sign x = -1)
    (hzero : let _ := hfinite.fintype
      ∑ x : ActualIntersection f h, Finsupp.single (actualIntersectionLabel W x) (sign x) =
        (0 : FundamentalGroup (LevelComponent U g c v₀) W.base →₀ ℤ)) :
    ∃ σ : ActualIntersection f h ≃ ActualIntersection f h,
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧
      (∀ x, actualIntersectionLabel W (σ x) = actualIntersectionLabel W x) ∧
      (∀ x, sign (σ x) = -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x = p.val ∨ x = σ p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair (LevelComponent U g c v₀))
        (D : PositiveIndex sign → C(ClosedDisk,LevelComponent U g c v₀)),
        SignedFamilyGeometry f h σ sign A D :=
  signedWhitneyFillingsCoreTarget_holds _ f h hf hh hfinite W sign hsign hzero

end Poincare4D.SignedWhitneyFillings
