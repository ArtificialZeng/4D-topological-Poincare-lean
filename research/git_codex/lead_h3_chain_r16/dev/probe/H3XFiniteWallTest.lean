import H3XMiddleConnected
import H3XBandTopology
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! A finite intersection set cannot serve as the separating inverse
image of a wall on a marked two-sphere. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.H3X
open Section10Skeleton

theorem sphere2_complement_finite_connected {F : Set Sphere2} (hF : F.Finite) :
    IsPathConnected Fᶜ := by
  by_cases hf : F.Nonempty
  · obtain ⟨p,hp⟩ := hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let e := stereographic' 2 p
    have hs : e.source = {p}ᶜ := stereographic'_source p
    have ht : e.target = univ := stereographic'_target p
    let K := e '' (F ∩ e.source)
    have hK : K.Countable := ((hF.subset inter_subset_left).image e).countable
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (show 1 < (2 : ℕ) by decide)
    have hc := hK.isPathConnected_compl_of_one_lt_rank hr
    have he : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.symm.continuousOn)
    have hx : e.symm '' Kᶜ = Fᶜ := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩ hmem
        have hv' : v ∈ e.target := ht.symm ▸ trivial
        exact hv ⟨e.symm v,⟨hmem,e.map_target hv'⟩,e.right_inv hv'⟩
      · intro hz
        have hz' : z ∈ e.source := by
          rw [hs]
          intro heq
          exact hz (mem_singleton_iff.mp heq ▸ hp)
        refine ⟨e z,?_,e.left_inv hz'⟩
        rintro ⟨y,hy,hEq⟩
        exact hz (e.injOn hy.2 hz' hEq ▸ hy.1)
    rw [← hx]
    exact hc.image he
  · have he : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hf
    rw [he,compl_empty]
    letI : PathConnectedSpace Sphere2 :=
      isPathConnected_iff_pathConnectedSpace.mp (unitSphere_pathConnected (n := 3) (by decide))
    exact isPathConnected_univ

theorem no_sphere_crosses_with_finite_wall_preimage {Y : Type*} [TopologicalSpace Y]
    (Upos Uneg : Set Y) (hpos : IsOpen Upos) (hneg : IsOpen Uneg)
    (hdisj : Disjoint Upos Uneg) (f : C(Sphere2,Y))
    (hF : (f ⁻¹' (Upos ∪ Uneg)ᶜ).Finite)
    (hp : ∃ x, f x ∈ Upos) (hn : ∃ x, f x ∈ Uneg) : False :=
  no_sphere_crosses_wall_with_finite_hits Upos Uneg hpos hneg hdisj f
    (sphere2_complement_finite_connected hF).isConnected.isPreconnected hp hn

#print axioms sphere2_complement_finite_connected
#print axioms no_sphere_crosses_with_finite_wall_preimage
end Poincare4D.H3X
