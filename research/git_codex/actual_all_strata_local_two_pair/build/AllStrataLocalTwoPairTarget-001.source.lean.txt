import AllStrataAdjunction
import TwoCoreRelativeReadTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut HCCommonEndCutContract
open ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

def cellDegree (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℕ
  | .inl p => F.interior.k p.val
  | .inr (.inl p) => F.bottom.k p.val
  | .inr (.inr p) => F.top.k p.val

def cellFace (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c) :
    Set (cellSpace F c j) := {q | onFace F c j q}

/-- Only the actual equality of the negative dimension is transported. -/
def closedCellIndexHomeomorph (k : ℕ) (h : k=2) : ClosedCell 2 ≃ₜ ClosedCell k := by
  subst k
  exact Homeomorph.refl _

theorem closedCellIndexHomeomorph_norm (k : ℕ) (h : k=2) (q : ClosedCell 2) :
    ‖(closedCellIndexHomeomorph k h q).val‖=‖q.val‖ := by
  subst k
  rfl

/-- Canonical SAME-cell core: (q,0) for interior and ((q,0),0) for BOTH
physical boundary strata. No original cell or chart is replaced. -/
def allCellCore2 (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=2) : C(ClosedCell 2,cellSpace F c j) := by
  rcases j with p | (p | p)
  · change F.interior.k p.val=2 at hj
    let e := closedCellIndexHomeomorph (F.interior.k p.val) hj
    exact ⟨fun q => (e q,⟨0,by simp⟩),e.continuous.prodMk continuous_const⟩
  · change F.bottom.k p.val=2 at hj
    let e := closedCellIndexHomeomorph (F.bottom.k p.val) hj
    exact ⟨fun q => ((e q,⟨0,by simp⟩),0),
      (e.continuous.prodMk continuous_const).prodMk continuous_const⟩
  · change F.top.k p.val=2 at hj
    let e := closedCellIndexHomeomorph (F.top.k p.val) hj
    exact ⟨fun q => ((e q,⟨0,by simp⟩),0),
      (e.continuous.prodMk continuous_const).prodMk continuous_const⟩

theorem allCellCore2_maps (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=2) :
    MapsTo (allCellCore2 F c j hj) sourceBoundary (cellFace F c j) := by
  intro q hq
  rcases j with p | (p | p)
  all_goals
    change ‖(closedCellIndexHomeomorph _ hj q).val‖=1
    rw [closedCellIndexHomeomorph_norm]
    exact hq

/-- ALL original strata, all Morse degrees, and empty/mixed index families.
The negative face is literal; no successful pair-map or generator is an input. -/
def allStrataLocalTwoPairTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c),
    (cellDegree F c j≠2 → Subsingleton (integralRelativeHomology 2 (cellFace F c j))) ∧
    ∀ hj : cellDegree F c j=2,
      Function.Bijective (integralRelativeHomologyMap 2
        (allCellCore2 F c j hj) (allCellCore2_maps F c j hj))

#print axioms allCellCore2
#print axioms allCellCore2_maps
#print axioms allStrataLocalTwoPairTarget
end Poincare4D.ActualAllStrataLocalTwoPair
