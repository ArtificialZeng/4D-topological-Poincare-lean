import ColevelFiniteSigmaPair

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]
  (U : ι → Set X) (L : Set X)

def disjointPairInclusion (i : ι) : C(U i,X) := ⟨Subtype.val,continuous_subtype_val⟩

omit [Fintype ι] [DecidableEq ι] in
theorem disjointPairInclusion_maps (i : ι) :
    MapsTo (disjointPairInclusion U i) {x : U i | x.val∈L} L := fun _ h => h

/-- Literal finite sum of the genuine open component inclusion maps. -/
def finiteDisjointPairSum (n : ℕ) :
    (∀i,integralRelativeHomology n {x : U i | x.val∈L}) →ₗ[ℤ]
      integralRelativeHomology n L := by
  let f : (∀i,integralRelativeHomology n {x : U i | x.val∈L}) →+
      integralRelativeHomology n L := {
    toFun := fun x => ∑i,integralRelativeHomologyMap n
      (disjointPairInclusion U i) (disjointPairInclusion_maps U L i) (x i)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib] }
  exact { f with map_smul' := fun n x => map_intCast_smul f ℤ ℤ n x }

private def disjointPairObjects (n : ℕ) : ι → ModuleCat ℤ :=
  fun i => integralRelativeHomology n {x : U i | x.val∈L}

private def disjointModuleIsoAddEquiv {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := fun x => e.hom.hom x
  invFun := fun y => e.inv.hom y
  left_inv x := congrArg (fun f : M ⟶ M => f.hom x) e.hom_inv_id
  right_inv y := congrArg (fun f : N ⟶ N => f.hom y) e.inv_hom_id
  map_add' x y := e.hom.hom.map_add x y

variable (hU : ∀i,IsOpen (U i)) (hd : Pairwise (Disjoint on U))
  (hL : IsOpen L) (hcover : (⋃i,U i) ∪ L=univ)

/-- Genuine disjoint open excision, using the proved original relative complexes
and their actual inclusion cofan. These cover conditions will be produced on the
SAME adjunction; they are not premises of the frozen original R1 target. -/
def finiteDisjointPairEquiv (n : ℕ) :
    (∀i,integralRelativeHomology n {x : U i | x.val∈L}) ≃ₗ[ℤ]
      integralRelativeHomology n L := by
  let p := DirectSum.addEquivProd
    (fun i => integralRelativeHomology n {x : U i | x.val∈L})
  let d := ModuleCat.coprodIsoDirectSum (disjointPairObjects U L n)
  let s := DifferentialGeometry.Homology.disjointRelativeHomologyIso
    (TopCat.of X) U L integralSingularCoefficients hU hd hL hcover n
  let e : (∀i,integralRelativeHomology n {x : U i | x.val∈L}) ≃+
      integralRelativeHomology n L :=
    p.symm.trans ((disjointModuleIsoAddEquiv d.symm).trans (disjointModuleIsoAddEquiv s))
  exact { e with map_smul' := fun n x => map_intCast_smul e ℤ ℤ n x }

theorem finiteDisjointPairEquiv_single (n : ℕ) (i : ι)
    (x : integralRelativeHomology n {x : U i | x.val∈L}) :
    finiteDisjointPairEquiv U L hU hd hL hcover n (Pi.single i x)=
      integralRelativeHomologyMap n (disjointPairInclusion U i)
        (disjointPairInclusion_maps U L i) x := by
  change (DifferentialGeometry.Homology.disjointRelativeHomologyIso
    (TopCat.of X) U L integralSingularCoefficients hU hd hL hcover n).hom
      ((ModuleCat.coprodIsoDirectSum (disjointPairObjects U L n)).inv
        ((DirectSum.linearEquivFunOnFintype ℤ ι
          (fun i => integralRelativeHomology n {x : U i | x.val∈L})).symm (Pi.single i x)))=_
  rw [DirectSum.linearEquivFunOnFintype_symm_single]
  have h₁ := ModuleCat.lof_coprodIsoDirectSum_inv (disjointPairObjects U L n) i
  have h₂ := DifferentialGeometry.Homology.disjointRelativeHomologyIso_ι_hom
    (TopCat.of X) U L integralSingularCoefficients hU hd hL hcover n i
  have h := (congrArg (fun f => f ≫
    (DifferentialGeometry.Homology.disjointRelativeHomologyIso
      (TopCat.of X) U L integralSingularCoefficients hU hd hL hcover n).hom) h₁).trans h₂
  exact congrArg (fun f => f x) h

/-- The actual isomorphism has the exact requested finite inclusion-sum value. -/
theorem finiteDisjointPairEquiv_apply (n : ℕ)
    (x : ∀i,integralRelativeHomology n {x : U i | x.val∈L}) :
    finiteDisjointPairEquiv U L hU hd hL hcover n x=finiteDisjointPairSum U L n x := by
  have hx : (∑i,Pi.single i (x i))=x := by
    ext i
    simp
  calc
    finiteDisjointPairEquiv U L hU hd hL hcover n x=
        finiteDisjointPairEquiv U L hU hd hL hcover n (∑i,Pi.single i (x i)) := congrArg _ hx.symm
    _=∑i,finiteDisjointPairEquiv U L hU hd hL hcover n (Pi.single i (x i)) := map_sum _ _ _
    _=∑i,integralRelativeHomologyMap n (disjointPairInclusion U i)
        (disjointPairInclusion_maps U L i) (x i) :=
      Finset.sum_congr rfl (fun i _ => finiteDisjointPairEquiv_single U L hU hd hL hcover n i (x i))
    _=finiteDisjointPairSum U L n x := rfl

include hU hd hL hcover in
theorem finiteDisjointPairSum_bijective (n : ℕ) :
    Function.Bijective (finiteDisjointPairSum U L n) := by
  have hf : (finiteDisjointPairSum U L n : _ → _)=finiteDisjointPairEquiv U L hU hd hL hcover n :=
    funext (fun x => (finiteDisjointPairEquiv_apply U L hU hd hL hcover n x).symm)
  rw [hf]
  exact (finiteDisjointPairEquiv U L hU hd hL hcover n).bijective

#print axioms finiteDisjointPairSum_bijective
#print axioms finiteDisjointPairEquiv_apply
end Poincare4D.ActualColevelCellPairExcision
