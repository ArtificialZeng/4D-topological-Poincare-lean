import ParametricSeparationConsumer
import DifferentialGeometry.Topology.Manifold.MapPerturbation

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
abbrev Parameters (n : ℕ) := Fin n → Ambient
abbrev JointModel (n : ℕ) := 𝓘(ℝ, Parameters n × ℂ)
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

def patchStep {n : ℕ} (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (i : Fin n) (v : Parameters n) (f : ℂ → X) : ℂ → X :=
  (e i).patchMap f (fun x => e i (f x) - ρ i x • v i)

def orderedFamily {n : ℕ} (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (l : List (Fin n)) (v : Parameters n) : ℂ → X :=
  l.foldl (fun f i => patchStep e ρ i v f) d

def prefixFamily {n : ℕ} (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (k : ℕ) : Parameters n → ℂ → X :=
  orderedFamily e ρ d ((List.finRange n).take k)

def masterFamily {n : ℕ} (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) : Parameters n → ℂ → X :=
  orderedFamily e ρ d (List.finRange n)

/-- Actual finite fold; all small-parameter source and target containments
are OUTPUTS. The raw inputs are the old map, actual charts, compact sets,
and genuine scalar bump data. -/
def finiteNativePatchFamilyTarget : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (_hρ : ∀i,ContDiff ℝ ∞ (ρ i))
    (K : Fin n → Set ℂ) (_hK : ∀i,IsCompact (K i))
    (_hsupp : ∀i,tsupport (ρ i) ⊆ K i)
    (_hbound : ∀i x,‖ρ i x‖ ≤ 1)
    (_hchart : ∀i,MapsTo d (K i) (e i).source),
    (∀x,masterFamily e ρ d 0 x=d x) ∧
    (∀v x,x∉⋃i,tsupport (ρ i) → masterFamily e ρ d v x=d x) ∧
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧
      (∀k : Fin (n+1),ContMDiffOn (JointModel n) JFour ∞
        (uncurry (prefixFamily e ρ d k.val)) (V ×ˢ univ)) ∧
      (∀v∈V,∀k : Fin (n+1),∀j,MapsTo (prefixFamily e ρ d k.val v) (K j) (e j).source) ∧
      (∀v∈V,∀i : Fin n,∀x,prefixFamily e ρ d i.val v x∈(e i).source →
        e i (prefixFamily e ρ d i.val v x)-ρ i x • v i∈(e i).target)
end Poincare4D.FiniteNativePatchFamily
