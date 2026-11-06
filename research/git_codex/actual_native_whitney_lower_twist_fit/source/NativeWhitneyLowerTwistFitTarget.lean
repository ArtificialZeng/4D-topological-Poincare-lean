import NativeWhitneyLowerTwistIsolationTarget
import IntegerFrequencyPatchTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistFit
open ActualBoundaryTwistStrip (Plane Four)
open ClosedBoundaryTwistPatch (straightBaseline)
open ActualIntegerFrequencyTwistPatch (multiPatch addedSource)
open WholeWhitneyCollar (lens planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)

def lowerTwistFitDomain : Set Plane := Ioo (-1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 3

def lowerTwistFitClosed : Set Plane := Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 3

def lowerTwistFitSupport : Set Plane := Icc (1/4 : ℝ) (3/4) ×ˢ Icc (-1/2 : ℝ) 1

def lowerTwistFitCutoff (v : ℝ) : ℝ := Real.smoothTransition (4*v+2)

def lowerTwistFitCut (m : ℤ) (q : Plane) : Four :=
  straightBaseline q + lowerTwistFitCutoff q.2 • (multiPatch m q - straightBaseline q)

def lowerTwistFitAffine (δ : ℝ) (x : Four) : LowerTwistSource :=
  ((1/2+δ*(x 0-1/2),δ*x 1),(δ*x 2,δ*x 3))

def lowerTwistFitSource (δ : ℝ) (q : Plane) : ℂ :=
  lowerTwistOriginalSource (1/2+δ*(q.1-1/2),δ*q.2)

def lowerTwistFitInverse (δ : ℝ) (z : ℂ) : Plane :=
  (((planeCoordinates z).1-1/2)/δ+1/2,(planeCoordinates z).2/δ)

def lowerTwistFitMap {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (δ : ℝ) (m : ℤ) (q : Plane) : X :=
  Ψ (lowerTwistFitAffine δ (lowerTwistFitCut m q))

/-- The exact fit in the already selected original chart and isolated closed box. -/
structure LowerTwistFitData {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet : Set X) (δ : ℝ) (m : ℤ) : Prop where
  pos : 0 < δ
  scale_le_room : δ ≤ r
  domain_open : IsOpen lowerTwistFitDomain
  closure_eq : closure lowerTwistFitDomain = lowerTwistFitClosed
  support_compact : IsCompact lowerTwistFitSupport
  support_in_domain : lowerTwistFitSupport ⊆ lowerTwistFitDomain
  affine_smooth : ContDiff ℝ ∞ (lowerTwistFitAffine δ)
  affine_injective : Injective (lowerTwistFitAffine δ)
  cut_smooth : ContDiff ℝ ∞ (lowerTwistFitCut m)
  fit_cut : MapsTo (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) lowerTwistFitClosed
    (lowerTwistClosedBox r)
  fit_baseline : MapsTo (lowerTwistFitAffine δ ∘ straightBaseline) lowerTwistFitClosed
    (lowerTwistClosedBox r)
  source_smooth : ContDiff ℝ ∞ (lowerTwistFitSource δ)
  inverse_smooth : ContDiff ℝ ∞ (lowerTwistFitInverse δ)
  inverse_rank : ∀ z, Injective (fderiv ℝ (lowerTwistFitInverse δ) z)
  source_left_inv : LeftInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ)
  source_right_inv : RightInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ)
  source_side : ∀ q ∈ lowerTwistFitDomain,
    (lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ q.2) ∧
    (lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' frontier lens ↔ q.2 = 0) ∧
    (lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' interior lens ↔ 0 < q.2)
  baseline : ∀ q ∈ lowerTwistFitClosed,
    Ψ (lowerTwistFitAffine δ (straightBaseline q)) = β (lowerTwistFitSource δ q) ∧
    Ψ.symm (β (lowerTwistFitSource δ q)) = lowerTwistFitAffine δ (straightBaseline q)
  cutoff_zero : ∀ v ≤ (-1/2 : ℝ), lowerTwistFitCutoff v = 0
  cutoff_one : ∀ v ≥ (-1/4 : ℝ), lowerTwistFitCutoff v = 1
  cut_off_support : EqOn (lowerTwistFitCut m) straightBaseline lowerTwistFitSupportᶜ
  cut_eq_patch : ∀ q, (-1/4 : ℝ) ≤ q.2 → lowerTwistFitCut m q = multiPatch m q
  cut_bottom : ∀ u, lowerTwistFitCut m (u,0) = straightBaseline (u,0)
  cut_zero : lowerTwistFitCut 0 = straightBaseline
  image_room : MapsTo (lowerTwistFitMap Ψ δ m) lowerTwistFitClosed V
  patch_inverse : ∀ q ∈ lowerTwistFitClosed,
    Ψ.symm (lowerTwistFitMap Ψ δ m q) = lowerTwistFitAffine δ (lowerTwistFitCut m q)
  model_rank : ∀ q ∈ lowerTwistFitDomain, 0 ≤ q.2 →
    Injective (fderiv ℝ (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) q)
  physical_smooth : ContMDiffOn planeModel JFour ∞ (lowerTwistFitMap Ψ δ m) lowerTwistFitDomain
  physical_injective : InjOn (lowerTwistFitMap Ψ δ m) (lowerTwistFitDomain ∩ {q | 0 ≤ q.2})
  physical_rank : ∀ q ∈ lowerTwistFitDomain, 0 ≤ q.2 →
    Injective (mfderiv planeModel JFour (lowerTwistFitMap Ψ δ m) q)
  physical_off_support : ∀ q ∈ lowerTwistFitDomain, q ∉ lowerTwistFitSupport →
    lowerTwistFitMap Ψ δ m q = β (lowerTwistFitSource δ q)
  physical_bottom : ∀ q ∈ lowerTwistFitDomain, q.2 = 0 →
    lowerTwistFitMap Ψ δ m q = β (lowerTwistFitSource δ q)
  physical_original_disk : ∀ q ∈ lowerTwistFitClosed,
    lowerTwistFitMap Ψ δ m q ∈ β '' (planeCoordinates ⁻¹' lens) ↔
      lowerTwistFitCut m q 1 = 0 ∧ lowerTwistFitCut m q 3 = 0 ∧ 0 ≤ lowerTwistFitCut m q 2
  sheet_hits : ∀ q ∈ lowerTwistFitDomain, 0 ≤ q.2 →
    (lowerTwistFitMap Ψ δ m q ∈ sphereSheet ↔ q.2 = 0 ∨ q ∈ addedSource m)
  added_finite : (lowerTwistFitSource δ '' addedSource m).Finite

def nativeWhitneyLowerTwistFitTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet : Set X) (m : ℤ),
    0 < r → r ≤ 1/8 → lowerTwistClosedBox r ⊆ Ψ.source →
    MapsTo Ψ (lowerTwistClosedBox r) V →
    (∀ q ∈ lowerTwistClosedBox r, Ψ q ∈ sphereSheet ↔ q.2.1 = 0 ∧ q.2.2 = 0) →
    (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) →
    (∀ q ∈ lowerTwistClosedBox r,
      Ψ q ∈ β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1) →
    ∃ δ : ℝ, LowerTwistFitData β Ψ r V sphereSheet δ m

end Poincare4D.ActualNativeWhitneyLowerTwistFit
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistFit.nativeWhitneyLowerTwistFitTarget
