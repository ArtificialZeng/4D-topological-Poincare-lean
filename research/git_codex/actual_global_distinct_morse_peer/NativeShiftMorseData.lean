import CompactPerturbation
import ActualCompactMorseSlab

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeCriticalValueShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g g' : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual compact interior support cannot meet either whole original physical end. -/
theorem interior_support_avoids_ends {K : Set (CappedCylinder (U:Set P))}
    (hKi : ∀x∈K,nativeModel.IsInteriorPoint x) (x : CappedCylinder (U:Set P))
    (hx : x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) : x∉K := by
  intro hxK
  have hb : x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hx
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hKi x hxK) hb

/-- Rebuild every original global Morse/proper/physical-end field from a real
compact-supported perturbation with proved germ control. The end product
neighborhoods are lawfully shrunk by the actual compact interior support. -/
def originalMorseDataOfLocalShift (D₀ : OriginalMorseData U g f₀ f₁)
    {ε : ℝ} {K : Set (CappedCylinder (U:Set P))} (hK : IsCompact K)
    (hKi : ∀x∈K,nativeModel.IsInteriorPoint x)
    (heq : EqOn g' g Kᶜ) (hg' : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g')
    (hshape : ∀x,LocalShiftShape (I:=nativeModel) g g' ε x) :
    OriginalMorseData U g' f₀ f₁ where
  smooth := hg'
  proper := proper_of_eqOn_compl_compact D₀.proper hg'.continuous hK heq
  sublevels := compact_sublevels_of_eqOn_compl_compact D₀.sublevels hg'.continuous hK heq
  morse := fun x hc=> ((hshape x).nondegenerate_iff D₀.smooth).mpr
    (D₀.morse x (((hshape x).critical_iff D₀.smooth).mp hc))
  finite := fun L hL=> (D₀.finite L hL).subset
    (fun x hx=>⟨hx.1,((hshape x).critical_iff D₀.smooth).mp hx.2⟩)
  bottom_smooth := D₀.bottom_smooth
  bottom_proper := D₀.bottom_proper
  bottom_morse := D₀.bottom_morse
  top_smooth := D₀.top_smooth
  top_proper := D₀.top_proper
  top_morse := D₀.top_morse
  neighborhood := D₀.neighborhood
  neighborhood_open := D₀.neighborhood_open
  boundary_in := D₀.boundary_in
  noncritical := fun x hx hc=> D₀.noncritical x hx
    (((hshape x).critical_iff D₀.smooth).mp hc)
  bottom_neighborhood := D₀.bottom_neighborhood \ K
  top_neighborhood := D₀.top_neighborhood \ K
  bottom_open := D₀.bottom_open.inter hK.isClosed.isOpen_compl
  top_open := D₀.top_open.inter hK.isClosed.isOpen_compl
  bottom_in := fun x hx=>⟨D₀.bottom_in hx,interior_support_avoids_ends hKi x (Or.inl hx)⟩
  top_in := fun x hx=>⟨D₀.top_in hx,interior_support_avoids_ends hKi x (Or.inr hx)⟩
  bottom_form := fun _x hx=> (heq hx.2).trans (D₀.bottom_form hx.1)
  top_form := fun _x hx=> (heq hx.2).trans (D₀.top_form hx.1)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem originalMorseDataOfLocalShift_neighborhoods (D₀ : OriginalMorseData U g f₀ f₁)
    {ε : ℝ} {K : Set (CappedCylinder (U:Set P))} (hK : IsCompact K)
    (hKi : ∀x∈K,nativeModel.IsInteriorPoint x)
    (heq : EqOn g' g Kᶜ) (hg' : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g')
    (hshape : ∀x,LocalShiftShape (I:=nativeModel) g g' ε x) :
    let D' := originalMorseDataOfLocalShift D₀ hK hKi heq hg' hshape
    D'.neighborhood=D₀.neighborhood ∧
    D'.bottom_neighborhood=D₀.bottom_neighborhood \ K ∧
    D'.top_neighborhood=D₀.top_neighborhood \ K := ⟨rfl,rfl,rfl⟩

end Poincare4D.ActualNativeCriticalValueShift
