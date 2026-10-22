import FiniteGermAssemblyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold Classical
namespace Poincare4D.ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy

/-- Direct consumer of the existing fold and its exact forward/inverse room law.
No new finite-composition proof and no pre-supplied global diffeomorphism. -/
theorem finiteGermAssemblyTarget_holds : finiteGermAssemblyTarget := by
  intro ι _ F R Q S D hs h0 hQ hQR hRD hdisj hout haxis
  let l : List ι := (Finset.univ : Finset ι).toList
  let K := compose F l
  have hcomp : IsCompact (⋃ j,Q j) := isCompact_iUnion hQ
  have hsub : (⋃ j,Q j)⊆D ∩ (interior S ×ˢ (univ : Set ℂ)) := by
    intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact hRD j (hQR j hj)
  have hfixed : ∀ t p,p∉⋃ j,Q j → K t p=p ∧ (K t).symm p=p := by
    intro t p hp
    exact compose_fixed F l t p (fun j _ => hout j t p (fun hj=>hp (mem_iUnion.mpr ⟨j,hj⟩)))
  have hpres : ∀ j t,MapsTo (F j t) (R j) (R j) ∧
      MapsTo (F j t).symm (R j) (R j) := by
    intro j t
    exact ⟨mapsTo_of_fixed_compl _ _ _ (hQR j) (fun p hp=>(hout j t p hp).1),
      mapsTo_of_fixed_compl _ _ _ (hQR j) (fun p hp=>(hout j t p hp).2)⟩
  have hother : ∀ j k,j≠k → ∀ t p,p∈R k → F j t p=p ∧ (F j t).symm p=p := by
    intro j k hjk t p hp
    exact hout j t p (fun hq=>Set.disjoint_left.mp (hdisj hjk) (hQR j hq) hp)
  have hh := compose_smooth F hs l
  refine ⟨{
    K := K
    smooth := hh.1
    smooth_inv := hh.2
    initial := compose_initial F h0 l
    room := ?_
    compact_support := hcomp
    support_sub := hsub
    outside := hfixed
    axis := ?_
    frontier_fixed := ?_
    preserves := ?_ }⟩
  · intro j t p hp
    exact compose_room F R hpres hother l (Finset.nodup_toList _) j (by simp [l]) t p hp
  · intro t z
    exact compose_fixed F l t (z,0) (fun j _ =>haxis j t z)
  · intro t z hz w
    apply hfixed
    intro hq
    exact Set.disjoint_left.mp disjoint_interior_frontier (hsub hq).2.1 hz
  · intro t
    exact ⟨mapsTo_of_fixed_compl _ D (⋃ j,Q j) (fun p hp=>(hsub hp).1)
        (fun p hp=>(hfixed t p hp).1),
      mapsTo_of_fixed_compl _ D (⋃ j,Q j) (fun p hp=>(hsub hp).1)
        (fun p hp=>(hfixed t p hp).2)⟩

/-- Pointwise whole-frontier equality is for H composed with the genuine K. -/
theorem moved_frontier {ι X:Type*} {F : ι→ℝ→Diff} {R Q : ι→Set (ℂ × ℂ)}
    {S:Set ℂ} {D:Set (ℂ × ℂ)} (A : FiniteAssembly F R Q S D)
    (H : (ℂ × ℂ)→X) (t:ℝ) (z:ℂ) (hz:z∈frontier S) (w:ℂ) :
    H (A.K t (z,w))=H (z,w) := by rw [(A.frontier_fixed t z hz w).1]

/-- Every parameter retains the original core map. This asserts no equality of
normal derivatives away from the finitely many actual normalization centers. -/
theorem moved_axis {ι X:Type*} {F : ι→ℝ→Diff} {R Q : ι→Set (ℂ × ℂ)}
    {S:Set ℂ} {D:Set (ℂ × ℂ)} (A : FiniteAssembly F R Q S D)
    (H : (ℂ × ℂ)→X) (t:ℝ) (z:ℂ) :
    H (A.K t (z,0))=H (z,0) := by rw [(A.axis t z).1]

end Poincare4D.ActualRelativeGermFinite
#print axioms Poincare4D.ActualRelativeGermFinite.finiteGermAssemblyTarget_holds
