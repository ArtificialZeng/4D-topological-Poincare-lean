import RealBandControl

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology

namespace Poincare4D.ActualLocallyFiniteMorsePerturbation
open DifferentialGeometry.Topology

variable {ι X : Type*}

/-- Every point in an original value band reads the corresponding whole piece,
including points outside that piece's compact support. -/
theorem patchFunction_of_value_band (f : X→ℝ) (piece : ι→X→ℝ) (K : ι→Set X)
    (a b : ι→ℝ) (hsub : ∀i,K i⊆f ⁻¹' Ioo (a i) (b i))
    (hband : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (heq : ∀i,EqOn (piece i) f (K i)ᶜ) {i : ι} {x : X}
    (hx : f x∈Ioo (a i) (b i)) : patchFunction f piece K x=piece i x := by
  classical
  by_cases hm : ∃j,x∈K j
  · obtain ⟨j,hj⟩ := hm
    have hji : j=i := by
      by_contra hne
      exact disjoint_left.mp (hband hne) (hsub j hj) hx
    subst j
    exact patchFunction_of_mem f piece K (supports_disjoint_of_value_bands f K a b hsub hband) hj
  · exact (patchFunction_of_not_mem f piece K (fun j hj=>hm ⟨j,hj⟩)).trans
      (heq i (fun hi=>hm ⟨i,hi⟩)).symm

/-- Actual original-band coverage and each actual finite separation give
injectivity across the entire critical set; different bands cannot collide. -/
theorem patchFunction_injOn_of_bandwise (f : X→ℝ) (piece : ι→X→ℝ) (K : ι→Set X)
    (a b : ι→ℝ) (hsub : ∀i,K i⊆f ⁻¹' Ioo (a i) (b i))
    (hband : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (heq : ∀i,EqOn (piece i) f (K i)ᶜ)
    (hmod : ∀i,ModifiedWithin f (a i) (b i) (piece i))
    (C : Set X) (hcover : ∀x∈C,∃i,f x∈Ioo (a i) (b i))
    (hinj : ∀i,Set.InjOn (piece i) {x | f x∈Ioo (a i) (b i) ∧ x∈C}) :
    Set.InjOn (patchFunction f piece K) C := by
  intro x hx y hy hxy
  obtain ⟨i,hxi⟩ := hcover x hx
  obtain ⟨j,hyj⟩ := hcover y hy
  have hpx := patchFunction_of_value_band f piece K a b hsub hband heq hxi
  have hpy := patchFunction_of_value_band f piece K a b hsub hband heq hyj
  have hvalues : piece i x=piece j y := hpx.symm.trans (hxy.trans hpy)
  have hij : i=j := by
    by_contra hne
    apply disjoint_left.mp (hband hne) ((hmod i).mapsTo hxi)
    exact hvalues.symm ▸ (hmod j).mapsTo hyj
  subst j
  exact hinj i ⟨hxi,hx⟩ ⟨hyj,hy⟩ hvalues

end Poincare4D.ActualLocallyFiniteMorsePerturbation
