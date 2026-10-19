import SmoothPatchFacts
import RealBandControl
import NativeShiftMorseData

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualLocallyFiniteMorsePerturbation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {ι : Type*} {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
variable (D₀ : OriginalMorseData U g f₀ f₁)
  (piece : ι→CappedCylinder (U:Set P)→ℝ)
  (DP : ∀i,OriginalMorseData U (piece i) f₀ f₁)
  (K : ι→Set (CappedCylinder (U:Set P))) (a b : ι→ℝ)
  (hK : ∀i,IsCompact (K i)) (hLF : LocallyFinite K)
  (hband : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
  (hsub : ∀i,K i⊆g ⁻¹' Ioo (a i) (b i))
  (hKi : ∀i x,x∈K i → nativeModel.IsInteriorPoint x)
  (heq : ∀i,EqOn (piece i) g (K i)ᶜ)
  (hmod : ∀i,ModifiedWithin g (a i) (b i) (piece i))
  (hcrit : ∀i x,IsCriticalPointAt nativeModel (piece i) x ↔ IsCriticalPointAt nativeModel g x)
  (hupper : ∀r:ℝ,∃B:ℝ,∀i,a i≤r → b i≤B)

include D₀ DP hK hLF hband hsub hKi heq hmod hcrit hupper

/-- All fields of the actual global native Morse data are proved from real
local pieces and real same-band escape control. This generic constructor's
piece parameters are discharged by the original finite producers downstream. -/
def nativePatchMorseData : OriginalMorseData U (patchFunction g piece K) f₀ f₁ := by
  have hclosed : ∀i,IsClosed (K i) := fun i=>(hK i).isClosed
  have hdis := supports_disjoint_of_value_bands g K a b hsub hband
  have hs := patchFunction_contMDiff g piece K hLF hclosed hdis heq D₀.smooth
    (fun i=>(DP i).smooth)
  have hcc := patchFunction_critical_iff g piece K hLF hclosed hdis heq hcrit
  have hcomp := patch_compact_sublevels g piece K a b hdis hsub hmod hupper
    D₀.sublevels hs.continuous
  have hUclosed := supportUnion_closed K hLF hclosed
  have hUinterior : ∀x∈⋃i,K i,nativeModel.IsInteriorPoint x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hKi i x hi
  have hfix : EqOn (patchFunction g piece K) g (⋃i,K i)ᶜ := by
    intro x hx
    exact patchFunction_of_not_mem g piece K (fun i hi=>hx (mem_iUnion.mpr ⟨i,hi⟩))
  refine {
    smooth := hs
    proper := proper_of_compact_sublevels hs.continuous hcomp
    sublevels := hcomp
    morse := patchFunction_morse g piece K hLF hclosed hdis heq D₀.morse
      (fun i=>(DP i).morse)
    finite := fun L hL=>(D₀.finite L hL).subset (fun x hx=>⟨hx.1,(hcc x).mp hx.2⟩)
    bottom_smooth := D₀.bottom_smooth
    bottom_proper := D₀.bottom_proper
    bottom_morse := D₀.bottom_morse
    top_smooth := D₀.top_smooth
    top_proper := D₀.top_proper
    top_morse := D₀.top_morse
    neighborhood := D₀.neighborhood
    neighborhood_open := D₀.neighborhood_open
    boundary_in := D₀.boundary_in
    noncritical := fun x hx hc=>D₀.noncritical x hx ((hcc x).mp hc)
    bottom_neighborhood := D₀.bottom_neighborhood \ ⋃i,K i
    top_neighborhood := D₀.top_neighborhood \ ⋃i,K i
    bottom_open := D₀.bottom_open.inter hUclosed.isOpen_compl
    top_open := D₀.top_open.inter hUclosed.isOpen_compl
    bottom_in := fun x hx=>⟨D₀.bottom_in hx,
      ActualNativeCriticalValueShift.interior_support_avoids_ends hUinterior x (Or.inl hx)⟩
    top_in := fun x hx=>⟨D₀.top_in hx,
      ActualNativeCriticalValueShift.interior_support_avoids_ends hUinterior x (Or.inr hx)⟩
    bottom_form := fun _x hx=>(hfix hx.2).trans (D₀.bottom_form hx.1)
    top_form := fun _x hx=>(hfix hx.2).trans (D₀.top_form hx.1) }

end Poincare4D.ActualLocallyFiniteMorsePerturbation
