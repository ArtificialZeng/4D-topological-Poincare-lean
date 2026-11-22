import B7RimGraftMark
import B7RimMarking

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7FullRim

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage physicalBoundary)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead
open B7RimGerm
open SSLeafCrossing (crossingSrc)

/-- The rotated, rounded source normal followed by the fixed target rotation. -/
def roundedNormal (δ c : ℝ) (q : Ambient) : ℂ :=
  Y c (SSLeafPow.pow23 (SSRimCharts.forwardNormal δ q))

def radius (δ r c : ℝ) (q : Ambient) : ℝ := r + (roundedNormal δ c q).re

/-- The branch-free collar-coordinate expression with its literal phase lift. -/
def out (δ r c : ℝ) (q : Ambient) : Ambient :=
  ((q.1.re : ℂ) + ((roundedNormal δ c q).im : ℂ) * Complex.I,
    (radius δ r c q / ‖q.2‖) • q.2)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

def admissible (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) : Set Ambient :=
  {q | q ∈ seamModel s'.delta C'.ε ∧ s'.delta - C'.ε < ‖q.2‖ ∧
    0 < radius s'.delta r c q ∧ |(out s'.delta r c q).1.im| < C.ε ∧
    ‖(out s'.delta r c q).2‖ < s.delta}

def fullDomain (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) : Set (Stage S n) :=
  ⋃ p : ℝ × ℝ, sourceDomain C' C p.1 p.2 r c

/-- The single embedded open-source germ at the same actual original port. -/
def actualPortTarget : Prop :=
  ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (m n : ℕ) (a : PortIndex Q 0)
    {B' : StageBase (B7GraftSource.tree Q T) (n+1)} {B : StageBase Q (m+1)}
    (C' : SeamCollar B' (graftPortSeam Q T n a)) (C : SeamCollar B (originalPortSeam Q m a)),
    let r := (originalPortSeam Q m a).delta / 2
    let U := fullDomain C' C r 1
    IsOpen U ∧
    (∀ τ θ, C'.Γ (rimPoint (graftPortSeam Q T n a).delta τ θ) ∈ U) ∧
    ∃ f : C(U, Stage Q (m+1)),
      IsEmbedding f ∧
      (∀ τ θ (x : sourceDomain C' C τ θ r 1) (h : x.val ∈ U),
        f ⟨x.val,h⟩ = localMap C' C τ θ r 1 x) ∧
      (∀ x, f x ∉ physicalBoundary Q (m+1))

end Poincare4D.B7FullRim
