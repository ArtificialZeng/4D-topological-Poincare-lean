import Submission.P4D.Port436
import Submission.P4D.CompactConvexBoundary
import Submission.P4D.StrictDiskPointRLP
import Submission.P4D.BoundaryRLPInverse

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
open CategoryTheory.SemiCartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofRegularDiskBoundary LashofBoundaryCylinder
open LashofBoundaryIdentification LashofCompactConvexBoundary

namespace LashofCompactConvexPointRLP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {p : E}

theorem exists_positive_boundary_lift
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hpK : p ∈ K) (m : ℕ)
    (f : (SSet.boundary (m+1) : SSet) ⟶ regular E E K)
    (g : Δ[m+1] ⟶ regular E E ({p}:Set E))
    (sq : CommSq f (SSet.boundary (m+1)).ι (restriction (point_subset hpK)) g) :
    ∃ v : Δ[m+1] ⟶ regular E E K,
      (SSet.boundary (m+1)).ι ≫ v = f ∧ v ≫ restriction (point_subset hpK) = g := by
  let := DS035.point_restriction_fibration h4 K p (point_subset hpK)
  have hbasefaces (j : Fin (m+2)) :
      LashofLocalGermRestriction.restrict (point_subset hpK)
        (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)) =
      reparam (SSet.yonedaEquiv g) (LashofHornGermRepresentatives.cofaceMap j) := by
    change SSet.yonedaEquiv ((SSet.boundary.ι j ≫ f) ≫ restriction (point_subset hpK)) = _
    rw [Category.assoc,sq.w,← Category.assoc,SSet.boundary.ι_ι]
    exact SSet.stdSimplex.yonedaEquiv_δ_comp g j
  obtain ⟨G,H,hG,hstart,hend,hbase⟩ :=
    LashofCompactConvexBoundary.exists_boundary_homotopy_filler hK hconv hpK m
      (fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f))
      (original_boundary_faces_compatible f) (SSet.yonedaEquiv g) hbasefaces
  have hstart' : boundaryMap (reparam H (atTime 0)) = f :=
    boundaryMap_of_faces _ f hstart
  have hend' : boundaryMap (reparam H (atTime 1)) =
      (SSet.boundary (m+1)).ι ≫ SSet.yonedaEquiv.symm G := by
    rw [hend]
    exact boundaryMap_reparam_inclusion G
  let H' : SSet.Homotopy f ((SSet.boundary (m+1)).ι ≫ SSet.yonedaEquiv.symm G) := {
    h := (boundaryHomotopy H).h
    h₀ := (boundaryHomotopy H).h₀.trans hstart'
    h₁ := (boundaryHomotopy H).h₁.trans hend'
    rel := (boundaryHomotopy H).rel }
  have hbase' : H'.h ≫ restriction (point_subset hpK) =
      fst (SSet.boundary (m+1) : SSet) Δ[1] ≫ (SSet.boundary (m+1)).ι ≫ g := by
    change (boundaryHomotopy H).h ≫ restriction (point_subset hpK) = _
    rw [boundaryHomotopy_over_constant (point_subset hpK) H _ hbase]
    erw [boundaryMap_reparam_inclusion,Equiv.symm_apply_apply]
  have hG' : SSet.yonedaEquiv.symm G ≫ restriction (point_subset hpK) = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact hG
  obtain ⟨v,hv,hvp,_⟩ := LashofRelativeCylinder.exists_relative_cylinder_lift
    (SSet.boundary (m+1)) (restriction (point_subset hpK)) f
    (SSet.yonedaEquiv.symm G) g hG' H' hbase'
  exact ⟨v,hv,hvp⟩

/-- Every original boundary square, including zero dimension, is filled on
the same original K and over the same original center p. -/
theorem exists_boundary_lift
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hpK : p ∈ K) (n : ℕ)
    (f : (SSet.boundary n : SSet) ⟶ regular E E K)
    (g : Δ[n] ⟶ regular E E ({p}:Set E))
    (sq : CommSq f (SSet.boundary n).ι (restriction (point_subset hpK)) g) :
    ∃ v : Δ[n] ⟶ regular E E K,
      (SSet.boundary n).ι ≫ v = f ∧ v ≫ restriction (point_subset hpK) = g := by
  cases n with
  | zero =>
    obtain ⟨G,hG⟩ := exists_germ_extension hK hconv hpK (SSet.yonedaEquiv g)
    refine ⟨SSet.yonedaEquiv.symm G,SSet.boundary.hom_ext₀,?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact hG
  | succ m => exact exists_positive_boundary_lift h4 hK hconv hpK m f g sq

theorem compact_convex_point_restriction_boundary_rlp
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hpK : p ∈ K) :
    SSet.modelCategoryQuillen.I.rlp (restriction (Q := E) (point_subset hpK)) := by
  rintro A B i ⟨n⟩
  constructor
  intro f g sq
  obtain ⟨v,hv,hvp⟩ := exists_boundary_lift h4 hK hconv hpK n f g sq
  exact ⟨⟨⟨v,hv,hvp⟩⟩⟩

theorem exists_point_restriction_homotopy_equivalence
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hpK : p ∈ K) :
    ∃ r : regular E E ({p}:Set E) ⟶ regular E E K,
      Nonempty (SSet.Homotopy (restriction (point_subset hpK) ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (r ≫ restriction (point_subset hpK)) (𝟙 _)) :=
  LashofBoundaryRLPInverse.exists_homotopy_equivalence _
    (compact_convex_point_restriction_boundary_rlp h4 hK hconv hpK)

end LashofCompactConvexPointRLP
#print axioms LashofCompactConvexPointRLP.exists_positive_boundary_lift
#print axioms LashofCompactConvexPointRLP.exists_boundary_lift
#print axioms LashofCompactConvexPointRLP.compact_convex_point_restriction_boundary_rlp
#print axioms LashofCompactConvexPointRLP.exists_point_restriction_homotopy_equivalence
