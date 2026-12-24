import Submission.P4D.Port436
import Submission.P4D.CylinderAPIStarter
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra Opposite SSet
open SemiCartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace LashofRelativeCylinder

private theorem horn_value {m : ℕ} (z : (SSet.horn.{u} 1 1).obj (op ⦋m⦌))
    (k : Fin (m+1)) : (z.val : Δ[1] _⦋m⦌) k = 1 := by
  obtain ⟨j,hj,hr⟩ := (SSet.mem_horn_iff_notMem_range z.val 1).mp z.property
  have hj0 : j = 0 := by fin_cases j <;> simp_all
  have hne : z.val k ≠ 0 := by
    intro he
    apply hr
    exact ⟨k,he.trans hj0.symm⟩
  exact Fin.eq_one_of_ne_zero _ hne

private theorem horn_endpoint (X : SSet.{u}) :
    X ◁ (SSet.horn 1 1).ι = fst X (SSet.horn 1 1) ≫ SSet.ι₁ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro z
  apply Prod.ext
  · rfl
  · apply SSet.stdSimplex.ext
    intro k
    exact (horn_value z.2 k).trans (SSet.ι₁_app_snd_apply z.1 k).symm

private def horn_vertex : (SSet.horn.{u} 1 1) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 1, by
    apply (SSet.mem_horn_iff_notMem_range _ 1).mpr
    refine ⟨0,by decide,?_⟩
    rintro ⟨k,hk⟩
    change (1 : Fin 2) = 0 at hk
    exact (by decide : (1 : Fin 2) ≠ 0) hk⟩

private def endpointSection (X : SSet.{u}) : X ⟶ X ⊗ (SSet.horn 1 1 : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 X) (SSet.const horn_vertex)

private theorem endpointSection_fst (X : SSet.{u}) :
    endpointSection X ≫ fst X (SSet.horn 1 1) = 𝟙 X := by
  simp [endpointSection]

private theorem endpointSection_endpoint (X : SSet.{u}) :
    endpointSection X ≫ (X ◁ (SSet.horn 1 1).ι) = SSet.ι₁ := by
  rw [horn_endpoint,← Category.assoc,endpointSection_fst,Category.id_comp]

variable {X Y Z : SSet.{u}}
/-- Actual relative cylinder lifting, with the entire prescribed boundary homotopy
and literal constant-base equality retained. No new Kan or model-category premise. -/
theorem exists_relative_cylinder_lift
    (A : X.Subcomplex) (p : Y ⟶ Z) [Fibration p]
    (f : (A : SSet.{u}) ⟶ Y) (u : X ⟶ Y) (g : X ⟶ Z) (hu : u ≫ p = g)
    (H : SSet.Homotopy f (A.ι ≫ u))
    (hH : H.h ≫ p = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ g) :
    ∃ v : X ⟶ Y, A.ι ≫ v = f ∧ v ≫ p = g ∧
      ∃ Ht : SSet.Homotopy v u,
        (A.ι ▷ (Δ[1] : SSet)) ≫ Ht.h = H.h ∧
        Ht.h ≫ p = fst X Δ[1] ≫ g := by
  let B := SSet.horn.{u} 1 1
  have hc : (A.ι ▷ (B : SSet)) ≫ (fst X B ≫ u) =
      (A : SSet) ◁ B.ι ≫ H.h := by
    rw [horn_endpoint,Category.assoc,H.h₁]
    simp [B]
  let a := (SSet.Subcomplex.unionProd.isPushout A B).desc (fst X B ≫ u) H.h hc
  have ha₁ : SSet.Subcomplex.unionProd.ι₁ A B ≫ a = fst X B ≫ u := by simp [a]
  have ha₂ : SSet.Subcomplex.unionProd.ι₂ A B ≫ a = H.h := by simp [a]
  have sq : CommSq a (A.unionProd B).ι p (fst X Δ[1] ≫ g) := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout A B).hom_ext
    · calc
        SSet.Subcomplex.unionProd.ι₁ A B ≫ (a ≫ p) = fst X B ≫ g := by
          rw [← Category.assoc,ha₁,Category.assoc,hu]
        _ = SSet.Subcomplex.unionProd.ι₁ A B ≫ ((A.unionProd B).ι ≫ fst X Δ[1] ≫ g) := by
          simp [← Category.assoc]
    · calc
        SSet.Subcomplex.unionProd.ι₂ A B ≫ (a ≫ p) = fst (A : SSet) Δ[1] ≫ A.ι ≫ g := by
          rw [← Category.assoc,ha₂,hH]
        _ = SSet.Subcomplex.unionProd.ι₂ A B ≫ ((A.unionProd B).ι ≫ fst X Δ[1] ≫ g) := by
          simp [← Category.assoc]
  obtain ⟨t,hta,htp⟩ := RelativeCylinderGuidance.exists_union_lift A p a (fst X Δ[1] ≫ g) sq
  have htH : (A.ι ▷ (Δ[1] : SSet)) ≫ t = H.h := by
    rw [← SSet.Subcomplex.unionProd.ι₂_ι,Category.assoc,hta,ha₂]
  have ht1 : SSet.ι₁ ≫ t = u := by
    rw [← endpointSection_endpoint X,Category.assoc,
      ← SSet.Subcomplex.unionProd.ι₁_ι A B,Category.assoc,hta,ha₁,
      ← Category.assoc,endpointSection_fst,Category.id_comp]
  let v := SSet.ι₀ ≫ t
  have hv : A.ι ≫ v = f := by
    change A.ι ≫ SSet.ι₀ ≫ t = f
    rw [← SSet.ι₀_comp_assoc,htH,H.h₀]
  have hvp : v ≫ p = g := by
    dsimp [v]
    rw [Category.assoc,htp,← Category.assoc,SSet.ι₀_fst,Category.id_comp]
  let Ht : SSet.Homotopy v u := {
    h := t
    h₀ := rfl
    h₁ := ht1
    rel := by
      ext n x
      exact (show False from x.1.property).elim }
  exact ⟨v,hv,hvp,Ht,htH,htp⟩

#print axioms exists_relative_cylinder_lift
end LashofRelativeCylinder
