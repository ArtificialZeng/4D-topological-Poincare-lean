import LocalTripleFinal
import MasterRelativeReplacement

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition

abbrev CurvePair := ℝ × ℂ
abbrev ICurvePair := 𝓘(ℝ, CurvePair)

def curvePatch {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ → X)
    (ρ : ℂ → ℝ) (v : Ambient) : ℂ → X :=
  e.patchMap d (fun z=>e (d z)-ρ z • v)

def CurveFreeOn {X : Type} (d : ℂ → X) (c : ℝ → ℂ) (K : Set CurvePair) : Prop :=
  ∀ q∈K,d (c q.1)≠d q.2

/-- RAW local curve/disk avoidance. The protected source point is outside U,
not assumed to have a pre-existing chart, bump or clean neighbourhood. -/
def protectedCurveAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (c : ℝ → ℂ) (_hc : ContDiff ℝ ∞ c) (U : Set ℂ) (_hU : IsOpen U)
    (t0 : ℝ) (y : ℂ) (_hy : y∈U) (_hprotected : c t0∉U)
    (_heq : d (c t0)=d y) (_hint : JFour.IsInteriorPoint (d (c t0)))
    (G : Set Ambient) (_hG : IsOpen G) (_h0G : (0:Ambient)∈G)
    (ε : ℝ) (_hε : 0<ε),
    let e := nativeInteriorChart (d (c t0))
    ∃ (ρ : ℂ → ℝ) (T : Set ℝ) (W : Set CurvePair) (v : Ambient) (β : ℂ → X),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z,ρ z∈Icc (0:ℝ) 1) ∧
      tsupport ρ⊆U∩d ⁻¹' e.source ∧ IsOpen T ∧ t0∈T ∧
      (∀ t∈T,ρ (c t)=0) ∧ IsOpen W ∧ (t0,y)∈W ∧
      (∀ q∈W,q.1∈T ∧ ρ q.2=1 ∧ d (c q.1)∈e.source ∧ d q.2∈e.source) ∧
      ‖v‖<ε ∧ v∈G ∧ β=curvePatch e d ρ v ∧
      ContMDiff IPlane JFour ∞ β ∧ RelativeReplacement d β U ∧
      (∀ z,z∉tsupport ρ → β z=d z) ∧ (∀ t∈T,β (c t)=d (c t)) ∧
      CurveFreeOn β c W

/-- The fixed-data finite-assembly step is distinct from the raw producer.
It retains any genuinely old compact curve-free region and any open gate. -/
def fixedCurvePatchStepTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (c : ℝ → ℂ) (_hc : ContDiff ℝ ∞ c)
    (ρ : ℂ → ℝ) (_hρ : ContDiff ℝ ∞ ρ) (_hρc : HasCompactSupport ρ)
    (_hbound : ∀ z,‖ρ z‖≤1) (_hsource : tsupport ρ⊆d ⁻¹' e.source)
    (U : Set ℂ) (_hU : tsupport ρ⊆U)
    (W : Set CurvePair) (_hW : IsOpen W)
    (_hchart : ∀ q∈W,d (c q.1)∈e.source ∧ d q.2∈e.source)
    (_hplateau : ∀ q∈W,ρ (c q.1)=0 ∧ ρ q.2=1)
    (L : Set CurvePair) (_hL : IsCompact L) (_hold : CurveFreeOn d c L)
    (G : Set Ambient) (_hG : IsOpen G) (_h0G : (0:Ambient)∈G)
    (ε : ℝ) (_hε : 0<ε),
    ∃ (v : Ambient) (β : ℂ → X),‖v‖<ε ∧ v∈G ∧ β=curvePatch e d ρ v ∧
      ContMDiff IPlane JFour ∞ β ∧ RelativeReplacement d β U ∧
      (∀ z,z∉tsupport ρ → β z=d z) ∧ CurveFreeOn β c (L∪W)

end Poincare4D.ActualProtectedCurveAvoidance
