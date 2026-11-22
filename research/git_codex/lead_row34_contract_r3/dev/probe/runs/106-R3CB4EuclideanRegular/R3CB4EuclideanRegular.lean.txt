import R3CB4ClearedStep
import ContinuousWhitneyFilling

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.Row34R3
open Thm51Rows34.R2 (Plane FourSpace)

/-- In an ambient coordinate patch, regularize a continuous endpoint inside
any prescribed open set containing the working image. The protected germ
outside the compact support is retained. Choosing the open set in the
cleared complement preserves the absence of incidences there. -/
theorem euclidean_regularization_inside_open
    (δ : Plane → FourSpace) (hδ : Continuous δ)
    {S U N : Set Plane} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hN : IsCompact N) (hNU : N ⊆ U) (hsmooth : ContDiffOn ℝ ∞ δ Nᶜ)
    (himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
    {O : Set FourSpace} (hO : IsOpen O) (hδO : MapsTo δ S O) :
    ∃ g : Plane → FourSpace, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧ MapsTo g S O ∧
      ∃ C : Set Plane, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨ε,hε,hroom⟩ := (hS.image hδ).exists_cthickening_subset_open hO
    (image_subset_iff.mpr hδO)
  obtain ⟨g,hg,himmg,hclose,_,_,C,hC,hCU,hfix⟩ :=
    CoreReembedding.ContinuousWhitneyFilling.exists_relative_patch_filling
      (ι := Empty) δ (fun i => i.elim) hδ (fun i => i.elim) hS hU hUS hN hNU hsmooth
      himm isCompact_empty (empty_subset U) (fun i => i.elim) (fun i => i.elim) hε
  refine ⟨g,hg,himmg,fun z hz => hroom ?_,C,hC,hCU,hfix⟩
  exact mem_cthickening_of_dist_le _ (δ z) ε (δ '' S) ⟨z,hz,rfl⟩
    (by simpa only [dist_eq_norm] using (hclose z).le)

end Poincare4D.Row34R3
