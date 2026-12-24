import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The closed current nonincident disc obstacle used when preparing
one active Whitney disc for the stationary F branch pushes. It is a
union of actual current disc cores over the complement of the fixed
original carrier-incidence set. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  (V : Stage2BalancedDETData P δ)

def stage3NonincidentDiscObstacle (I : Set ι) : Set M :=
  ⋃ i : {j : ι // j∉I}, Set.range (V.F₁ i.1).core

theorem stage3NonincidentDiscObstacle_closed (I : Set ι) :
    IsClosed (stage3NonincidentDiscObstacle V I) := by
  have hLF : LocallyFinite (fun i => Set.range (V.F₁ i).core) :=
    V.FG_lf.subset fun i => (V.F₁ i).range_core_subset.trans Set.subset_union_left
  exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun i => (isCompact_range (V.F₁ i.1).core.continuous).isClosed)

theorem stage3NonincidentDiscObstacle_captures {I : Set ι} {i : ι}
    (x : ClosedD2) (h : (V.F₁ i).core x∉stage3NonincidentDiscObstacle V I) :
    i∈I := by
  by_contra hi
  exact h (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,⟨x,rfl⟩⟩)

/-- The current active Whitney core is disjoint from the closed
nonincident F obstacle exactly when every actual current disc hit
has its original carrier incidence. -/
theorem stage3NonincidentDiscObstacle_disjoint {I : Set ι} {α : Euc 2 → M}
    (hInc : ∀ p∈parabLens2D, ∀ i (x : ClosedD2), α p=(V.F₁ i).core x → i∈I) :
    Disjoint (α '' parabLens2D) (stage3NonincidentDiscObstacle V I) := by
  rw [Set.disjoint_left]
  rintro z ⟨p,hp,rfl⟩ hz
  obtain ⟨i,x,he⟩ := Set.mem_iUnion.mp hz
  exact i.2 (hInc p hp i.1 x he.symm)

/-- Supported changes only on incident discs leave the nonincident
obstacle exactly unchanged, even while the active F-hit set shrinks. -/
theorem stage3NonincidentDiscObstacle_eq_of_incident_edits
    {δ' : ControlRadius} (V' : Stage2BalancedDETData P δ') {I : Set ι}
    (heq : ∀ i, i∉I → (V'.F₁ i).core=(V.F₁ i).core) :
    stage3NonincidentDiscObstacle V' I = stage3NonincidentDiscObstacle V I := by
  unfold stage3NonincidentDiscObstacle
  congr 1
  funext i
  rw [heq i.1 i.2]

end
#print axioms stage3NonincidentDiscObstacle_closed
#print axioms stage3NonincidentDiscObstacle_captures
#print axioms stage3NonincidentDiscObstacle_disjoint
#print axioms stage3NonincidentDiscObstacle_eq_of_incident_edits
end Poincare4DModern.Core
