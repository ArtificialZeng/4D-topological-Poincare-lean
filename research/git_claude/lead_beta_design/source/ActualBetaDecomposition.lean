import PlacementGeometry
import CommonQuotientTarget
import FlatCellStar
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! Phase-1 geometric input and explicit component relations. No actual design
producer, quotient recognition, or shrinkability theorem is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped OnePoint
namespace Poincare4D.ActualBetaDesign
open FiniteBranchingPlumbingTower
open PlacementContract

abbrev Disk := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Image-level geometry only. The missing producer must identify `design` with
Φ(S(T)), not merely inhabit this interface using an arbitrary closed subset. -/
structure BetaPresentation {T : LevelTree} (D : SBDefiningData T) where
  design : Set D.K
  design_closed : IsClosed design
  frontier_in_design : D.positiveFrontier ⊆ design
  negative_in_design : range D.closedAttaching ⊆ design
  disk : ℕ → C(Disk,D.Retained)
  disk_embedding : ∀ n, IsEmbedding (disk n)
  disk_flat : ∀ n, BingShrinking.IsFlatTwoCell (range (disk n))
  disk_disjoint : Pairwise (fun n m => Disjoint (range (disk n)) (range (disk m)))
  disk_in_design : ∀ n z, (disk n z).val ∈ design
  cut : ℝ
  cut_pos : 0 < cut
  cut_lt : cut < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)
  collar : C(ThreadingContract.OpenCollar T cut,D.Retained)
  collar_embedding : IsEmbedding collar
  collar_root : ∀ (a : CoreCassonTarget.OpenAttachingRegion T)
    (x : ThreadingContract.OpenCollar T cut),
    x.val = CoreCassonTarget.standardAttachingMap T a → (collar x).val = D.openAttaching a
  collar_in_design : ∀ x, (collar x).val ∈ design

namespace BetaPresentation
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentation D)

def openDesign : Set D.Retained := {x | x.val ∈ B.design}
abbrev Unexplored := B.openDesignᶜ

/-- Closure is computed in the retained open CH, not in the ambient tower or K. -/
def bareGap (x : B.Unexplored) : Set D.Retained :=
  closure (connectedComponentIn B.openDesignᶜ x.val)

/-- Frontier points of bare gaps are included before components are taken. -/
def support : Set D.Retained :=
  (⋃ x : B.Unexplored, B.bareGap x) ∪ ⋃ n : ℕ, range (B.disk n)

/-- Actual components of the whole augmented support, including possible
infinite-component phenomena; no finite-chain surrogate is used. -/
def gapPlus (x : B.support) : Set D.Retained :=
  connectedComponentIn B.support x.val

/-- Component labels on support; individual point labels everywhere else. -/
def betaLabel (x : D.Retained) : ConnectedComponents B.support ⊕ D.Retained :=
  by
  classical
  exact if hx : x ∈ B.support then Sum.inl (ConnectedComponents.mk ⟨x,hx⟩) else Sum.inr x

def betaSetoid : Setoid D.Retained := Setoid.ker B.betaLabel
abbrev Space := Quotient B.betaSetoid

def q : C(D.Retained,B.Space) := ⟨Quotient.mk _,continuous_quotient_mk'⟩

/-- Extend the open relation to K by SINGLETON positive-frontier points.
No Hausdorffness/closedness or identification of this compact quotient is proved. -/
def compactBetaLabel (x : D.K) : B.Space ⊕ D.K :=
  by
  classical
  exact if hx : x ∈ D.positiveFrontierᶜ then Sum.inl (B.q ⟨x,hx⟩) else Sum.inr x

def compactBetaSetoid : Setoid D.K := Setoid.ker B.compactBetaLabel
abbrev CompactQuotient := Quotient B.compactBetaSetoid

def compactQ : C(D.K,B.CompactQuotient) := ⟨Quotient.mk _,continuous_quotient_mk'⟩

def negativeFace (_B : BetaPresentation D) : Set D.Retained := {x | x.val ∈ range D.openAttaching}
abbrev Interior := B.negativeFaceᶜ

/-- The recognition compactification is instead the ONE-POINT compactification
of the interior. Its new point stays singleton, regardless of end behavior in K. -/
def sphereBetaLabel : OnePoint B.Interior → OnePoint B.Space :=
  OnePoint.rec ∞ (fun x => ↑(B.q x.val))

def sphereBetaSetoid : Setoid (OnePoint B.Interior) := Setoid.ker B.sphereBetaLabel
abbrev SphereQuotient := Quotient B.sphereBetaSetoid

def sphereQ : C(OnePoint B.Interior,B.SphereQuotient) :=
  ⟨Quotient.mk _,continuous_quotient_mk'⟩

/-- Elementary quotient certificate only; no metric realization is supplied. -/
theorem quotient_q : IsQuotientMap B.q := isQuotientMap_quotient_mk'

theorem q_eq_iff (x y : D.Retained) : B.q x = B.q y ↔ B.betaLabel x = B.betaLabel y :=
  Quotient.eq

/-- The complement of the augmented support is never silently collapsed. -/
theorem singleton_off_support {x y : D.Retained} (hx : x ∉ B.support)
    (h : B.q x = B.q y) : x = y := by
  have he := (B.q_eq_iff x y).mp h
  by_cases hy : y ∈ B.support
  · simp [betaLabel,hx,hy] at he
  · simpa [betaLabel,hx,hy] using he

/-- On support the relation is exactly component equality in its subspace topology. -/
theorem q_eq_iff_of_mem_support {x y : D.Retained} (hx : x ∈ B.support)
    (hy : y ∈ B.support) : B.q x = B.q y ↔
      ConnectedComponents.mk (⟨x,hx⟩ : B.support) = ConnectedComponents.mk ⟨y,hy⟩ := by
  simpa [betaLabel,hx,hy] using B.q_eq_iff x y

/-- Positive-frontier points are not merged with retained points or each other. -/
theorem compact_frontier_singleton {x y : D.K} (hx : x ∈ D.positiveFrontier)
    (h : B.compactQ x = B.compactQ y) : x = y := by
  have he : B.compactBetaLabel x = B.compactBetaLabel y := Quotient.exact h
  by_cases hy : y ∈ D.positiveFrontierᶜ
  · simp [compactBetaLabel,hx,hy] at he
  · simpa [compactBetaLabel,hx,hy] using he

/-- The added point of the sphere compactification has a singleton fiber. -/
theorem sphere_infty_singleton {z : OnePoint B.Interior}
    (h : B.sphereQ z = B.sphereQ ∞) : z = ∞ := by
  have he : B.sphereBetaLabel z = B.sphereBetaLabel ∞ := Quotient.exact h
  cases z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change (↑(B.q x.val) : OnePoint B.Space) = ∞ at he
    exact (OnePoint.coe_ne_infty _ he).elim

end BetaPresentation
end Poincare4D.ActualBetaDesign
