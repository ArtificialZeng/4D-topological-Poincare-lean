import ColevelCellPairTarget
import DifferentialGeometry.Topology.Homology.Relative.Coproduct
import DifferentialGeometry.Topology.Homology.Relative.DisjointExcision
import Mathlib.Algebra.Category.ModuleCat.Products

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (X : ι → Type) [∀i,TopologicalSpace (X i)] (A : ∀i,Set (X i))

/-- The genuine disjoint union pair, retaining every component. -/
def sigmaPairFace : Set (Σi,X i) := {q | q.2∈A q.1}

def sigmaPairInclusion (i : ι) : C(X i,Σj,X j) :=
  ⟨Sigma.mk i,continuous_sigmaMk⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sigmaPairInclusion_maps (i : ι) :
    MapsTo (sigmaPairInclusion X i) (A i) (sigmaPairFace X A) := fun _ h => h

/-- Literal finite sum of the actual pair-inclusion maps. -/
def finiteSigmaPairSum (n : ℕ) :
    (∀i,integralRelativeHomology n (A i)) →ₗ[ℤ]
      integralRelativeHomology n (sigmaPairFace X A) := by
  let f : (∀i,integralRelativeHomology n (A i)) →+
      integralRelativeHomology n (sigmaPairFace X A) := {
    toFun := fun x => ∑i,integralRelativeHomologyMap n
      (sigmaPairInclusion X i) (sigmaPairInclusion_maps X A i) (x i)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib] }
  exact { f with map_smul' := fun n x => map_intCast_smul f ℤ ℤ n x }

private def sigmaPairObjects (n : ℕ) : ι → ModuleCat ℤ :=
  fun i => integralRelativeHomology n (A i)

private def moduleIsoAddEquiv {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := fun x => e.hom.hom x
  invFun := fun y => e.inv.hom y
  left_inv x := congrArg (fun f : M ⟶ M => f.hom x) e.hom_inv_id
  right_inv y := congrArg (fun f : N ⟶ N => f.hom y) e.inv_hom_id
  map_add' x y := e.hom.hom.map_add x y

/-- Actual coproduct homology isomorphism, transferred through the explicit
finite direct-sum/function equivalence. Integer-linearity uses its uniqueness,
so no Pi/ModuleCat scalar-action diamond is silently identified. -/
def finiteSigmaPairEquiv (n : ℕ) :
    (∀i,integralRelativeHomology n (A i)) ≃ₗ[ℤ]
      integralRelativeHomology n (sigmaPairFace X A) := by
  let p := DirectSum.addEquivProd (fun i => integralRelativeHomology n (A i))
  let d := ModuleCat.coprodIsoDirectSum (sigmaPairObjects X A n)
  let s := DifferentialGeometry.Homology.relativeHomologySigmaIso
    (fun i => TopCat.of (X i)) A integralSingularCoefficients n
  let e : (∀i,integralRelativeHomology n (A i)) ≃+
      integralRelativeHomology n (sigmaPairFace X A) :=
    p.symm.trans ((moduleIsoAddEquiv d.symm).trans (moduleIsoAddEquiv s))
  exact { e with map_smul' := fun n x => map_intCast_smul e ℤ ℤ n x }

/-- Exact original inclusion law at each component, not merely abstract
isomorphism of the two groups. -/
theorem finiteSigmaPairEquiv_single (n : ℕ) (i : ι)
    (x : integralRelativeHomology n (A i)) :
    finiteSigmaPairEquiv X A n (Pi.single i x)=
      integralRelativeHomologyMap n (sigmaPairInclusion X i)
        (sigmaPairInclusion_maps X A i) x := by
  change (DifferentialGeometry.Homology.relativeHomologySigmaIso
    (fun i => TopCat.of (X i)) A integralSingularCoefficients n).hom
      ((ModuleCat.coprodIsoDirectSum (sigmaPairObjects X A n)).inv
        ((DirectSum.linearEquivFunOnFintype ℤ ι
          (fun i => integralRelativeHomology n (A i))).symm (Pi.single i x)))=_
  rw [DirectSum.linearEquivFunOnFintype_symm_single]
  have h₁ := ModuleCat.lof_coprodIsoDirectSum_inv (sigmaPairObjects X A n) i
  have h₂ := DifferentialGeometry.Homology.relativeHomologySigmaIso_ι_hom
    (fun i => TopCat.of (X i)) A integralSingularCoefficients n i
  have h := (congrArg (fun f => f ≫
    (DifferentialGeometry.Homology.relativeHomologySigmaIso
      (fun i => TopCat.of (X i)) A integralSingularCoefficients n).hom) h₁).trans h₂
  exact congrArg (fun f => f x) h

/-- The isomorphism's forward value is exactly the literal finite inclusion sum. -/
theorem finiteSigmaPairEquiv_apply (n : ℕ)
    (x : ∀i,integralRelativeHomology n (A i)) :
    finiteSigmaPairEquiv X A n x=finiteSigmaPairSum X A n x := by
  have hx : (∑i,Pi.single i (x i))=x := by
    ext i
    simp
  calc
    finiteSigmaPairEquiv X A n x=
        finiteSigmaPairEquiv X A n (∑i,Pi.single i (x i)) := congrArg _ hx.symm
    _=∑i,finiteSigmaPairEquiv X A n (Pi.single i (x i)) := map_sum _ _ _
    _=∑i,integralRelativeHomologyMap n (sigmaPairInclusion X i)
        (sigmaPairInclusion_maps X A i) (x i) :=
      Finset.sum_congr rfl (fun i _ => finiteSigmaPairEquiv_single X A n i (x i))
    _=finiteSigmaPairSum X A n x := rfl

theorem finiteSigmaPairSum_bijective (n : ℕ) :
    Function.Bijective (finiteSigmaPairSum X A n) := by
  have hf : (finiteSigmaPairSum X A n : _ → _)=finiteSigmaPairEquiv X A n :=
    funext (fun x => (finiteSigmaPairEquiv_apply X A n x).symm)
  rw [hf]
  exact (finiteSigmaPairEquiv X A n).bijective

/-- Actual inverse-component maps of the proved coproduct decomposition. -/
def finiteSigmaPairComponent (n : ℕ) (i : ι) :
    integralRelativeHomology n (sigmaPairFace X A) →ₗ[ℤ]
      integralRelativeHomology n (A i) := by
  let f : integralRelativeHomology n (sigmaPairFace X A) →+
      integralRelativeHomology n (A i) := {
    toFun := fun y => (finiteSigmaPairEquiv X A n).symm y i
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [map_add,Pi.add_apply] }
  exact { f with map_smul' := fun n x => map_intCast_smul f ℤ ℤ n x }

theorem finiteSigmaPairComponent_sum (n : ℕ) (i : ι)
    (x : ∀i,integralRelativeHomology n (A i)) :
    finiteSigmaPairComponent X A n i (finiteSigmaPairSum X A n x)=x i := by
  change (finiteSigmaPairEquiv X A n).symm (finiteSigmaPairSum X A n x) i=x i
  rw [←finiteSigmaPairEquiv_apply,(finiteSigmaPairEquiv X A n).symm_apply_apply]

theorem finiteSigmaPairSum_components (n : ℕ)
    (y : integralRelativeHomology n (sigmaPairFace X A)) :
    finiteSigmaPairSum X A n (fun i => finiteSigmaPairComponent X A n i y)=y := by
  change finiteSigmaPairSum X A n ((finiteSigmaPairEquiv X A n).symm y)=y
  rw [←finiteSigmaPairEquiv_apply,(finiteSigmaPairEquiv X A n).apply_symm_apply]

#print axioms finiteSigmaPairSum_bijective
#print axioms finiteSigmaPairComponent_sum
#print axioms finiteSigmaPairSum_components
end Poincare4D.ActualColevelCellPairExcision
