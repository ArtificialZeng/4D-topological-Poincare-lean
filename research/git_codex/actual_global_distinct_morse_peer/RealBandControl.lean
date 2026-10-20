import LocallyFiniteRealPasting
import DifferentialGeometry.Topology.Morse.Strip.Defs
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology

namespace Poincare4D.ActualLocallyFiniteMorsePerturbation
open DifferentialGeometry.Topology

variable {ι X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem supports_disjoint_of_value_bands (f : X→ℝ) (K : ι→Set X) (a b : ι→ℝ)
    (hsub : ∀i,K i⊆f ⁻¹' Ioo (a i) (b i))
    (hband : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) :
    Pairwise (fun i j=>Disjoint (K i) (K j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  exact disjoint_left.mp (hband hij) (hsub i hxi) (hsub j hxj)

omit [TopologicalSpace X] in
/-- Actual same-band value control bounds every new sublevel by one original sublevel. -/
theorem patch_sublevel_bound (f : X→ℝ) (piece : ι→X→ℝ) (K : ι→Set X)
    (a b : ι→ℝ) (hdis : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (hsub : ∀i,K i⊆f ⁻¹' Ioo (a i) (b i))
    (hmod : ∀i,ModifiedWithin f (a i) (b i) (piece i))
    (hupper : ∀r:ℝ,∃B:ℝ,∀i,a i≤r → b i≤B) (r : ℝ) :
    ∃B:ℝ,∀x,patchFunction f piece K x≤r → f x≤B := by
  classical
  obtain ⟨B,hB⟩ := hupper r
  refine ⟨max r B,?_⟩
  intro x hx
  by_cases hm : ∃i,x∈K i
  · obtain ⟨i,hi⟩ := hm
    have hv : piece i x∈Ioo (a i) (b i) := (hmod i).mapsTo (hsub i hi)
    have hpx := patchFunction_of_mem f piece K hdis hi
    have halow : a i≤r := by rw [hpx] at hx; exact hv.1.le.trans hx
    exact (hsub i hi).2.le.trans ((hB i halow).trans (le_max_right r B))
  · have hpx := patchFunction_of_not_mem f piece K (fun i hi=>hm ⟨i,hi⟩)
    rw [hpx] at hx
    exact hx.trans (le_max_left r B)

/-- Properness is proved from real compact sublevels, not supplied as a certificate. -/
theorem proper_of_compact_sublevels {f : X→ℝ} (hf : Continuous f)
    (hsub : ∀r:ℝ,IsCompact {x | f x≤r}) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf,?_⟩
  intro L hL
  obtain ⟨B,hB⟩ := hL.bddAbove
  apply (hsub B).of_isClosed_subset (hL.isClosed.preimage hf)
  intro x hx
  exact hB hx

/-- The infinite actual patch has compact sublevels by the cofinal band escape bound. -/
theorem patch_compact_sublevels (f : X→ℝ) (piece : ι→X→ℝ) (K : ι→Set X)
    (a b : ι→ℝ) (hdis : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (hsub : ∀i,K i⊆f ⁻¹' Ioo (a i) (b i))
    (hmod : ∀i,ModifiedWithin f (a i) (b i) (piece i))
    (hupper : ∀r:ℝ,∃B:ℝ,∀i,a i≤r → b i≤B)
    (hf : ∀r:ℝ,IsCompact {x | f x≤r})
    (hp : Continuous (patchFunction f piece K)) :
    ∀r:ℝ,IsCompact {x | patchFunction f piece K x≤r} := by
  intro r
  obtain ⟨B,hB⟩ := patch_sublevel_bound f piece K a b hdis hsub hmod hupper r
  exact (hf B).of_isClosed_subset (isClosed_Iic.preimage hp) (fun x hx=>hB x hx)

end Poincare4D.ActualLocallyFiniteMorsePerturbation
