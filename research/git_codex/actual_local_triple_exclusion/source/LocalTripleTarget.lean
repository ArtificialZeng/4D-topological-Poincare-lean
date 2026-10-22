import LocalPairPerturbation
import FinitePatchFamilyConsumer

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open FiniteNativePatchFamily
abbrev Triple := ℂ × ℂ × ℂ
abbrev TripleParameters := Parameters 2
abbrev ITriple := 𝓘(ℝ, Triple)
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

def triplePatch (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ→X) (ρ η : ℂ→ℝ) (p : TripleParameters) : ℂ→X :=
  e.patchMap d (fun x=>e (d x)-ρ x • p 0-η x • p 1)

/-- Two actual source points can move; the third may be protected. No local
no-triple family, chart covering the whole image, or rank certificate is input. -/
def localTripleExclusionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (U : Set ℂ) (_hU : IsOpen U) (x y z : ℂ) (_hx : x∈U) (_hy : y∈U)
    (_hxy : x≠y) (_hxz : x≠z) (_hyz : y≠z)
    (_hexy : d x=d y) (_hexz : d x=d z) (_hint : JFour.IsInteriorPoint (d x)),
    let e := nativeInteriorChart (d x)
    ∃ (ρ η : ℂ→ℝ) (W : Set Triple) (δ : ℝ),
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport ρ ∧ HasCompactSupport η ∧
      (∀t,ρ t∈Icc (0:ℝ) 1 ∧ η t∈Icc (0:ℝ) 1) ∧
      Disjoint (tsupport ρ) (tsupport η) ∧
      tsupport ρ⊆U∩d ⁻¹' e.source ∧ tsupport η⊆U∩d ⁻¹' e.source ∧
      IsOpen W ∧ (x,y,z)∈W ∧
      (∀q∈W,ρ q.1=1 ∧ η q.1=0 ∧ ρ q.2.1=0 ∧ η q.2.1=1 ∧
        ρ q.2.2=0 ∧ η q.2.2=0 ∧ d q.1∈e.source ∧ d q.2.1∈e.source ∧ d q.2.2∈e.source) ∧
      0<δ ∧ ContMDiffOn (JointModel 2) JFour ∞
        (fun q : TripleParameters × ℂ=>triplePatch e d ρ η q.1 q.2) (ball 0 δ ×ˢ univ) ∧
      ∀ ε>0,∃p : TripleParameters,‖p‖<min ε δ ∧
        ContMDiff IPlane JFour ∞ (triplePatch e d ρ η p) ∧
        RelativeReplacement d (triplePatch e d ρ η p) U ∧
        ∀q∈W,¬(triplePatch e d ρ η p q.1=triplePatch e d ρ η p q.2.1 ∧
          triplePatch e d ρ η p q.1=triplePatch e d ρ η p q.2.2)
end Poincare4D.ActualLocalTripleExclusion
