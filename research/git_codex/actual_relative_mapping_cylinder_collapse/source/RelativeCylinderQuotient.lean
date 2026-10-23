import RelativeCylinderContinuity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.RelativeMappingCylinderCollapse
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

universe u v
variable {B : Type u} {X : Type v} [TopologicalSpace B] [TopologicalSpace X] {A : Set B}

def relativeRep (D : NDRData B A) (f : C(B,X)) (s : I) :
    (B × I) ⊕ X → MappingCylinder f :=
  Sum.elim (fun p => mappingCylinderProduct f (cylinderMotion D (s,p)))
    (mappingCylinderOriginal f)

theorem relativeRep_rel (D : NDRData B A) (f : C(B,X)) (s : I)
    (p q : (B × I) ⊕ X) (h : adjunctionRel (fun b : B => (b,(0:I))) f p q) :
    relativeRep D f s p = relativeRep D f s q := by
  have hs (b : B) : relativeRep D f s (Sum.inl (b,0)) =
      relativeRep D f s (Sum.inr (f b)) := by
    change mappingCylinderProduct f (cylinderMotion D (s,(b,0))) = mappingCylinderOriginal f (f b)
    rw [cylinderMotion_bottom]
    exact mappingCylinder_seam f b
  rcases h with ⟨b,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hs b
  · exact (hs b).symm

def relativeMotion (D : NDRData B A) (f : C(B,X))
    (p : I × MappingCylinder f) : MappingCylinder f :=
  Quot.lift (relativeRep D f p.1) (relativeRep_rel D f p.1) p.2

theorem relativeMotion_product (D : NDRData B A) (f : C(B,X)) (s : I) (p : B × I) :
    relativeMotion D f (s,mappingCylinderProduct f p) =
      mappingCylinderProduct f (cylinderMotion D (s,p)) := rfl

theorem relativeMotion_original (D : NDRData B A) (f : C(B,X)) (s : I) (x : X) :
    relativeMotion D f (s,mappingCylinderOriginal f x) = mappingCylinderOriginal f x := rfl

theorem continuous_relativeMotion (D : NDRData B A) (f : C(B,X)) :
    Continuous (relativeMotion D f) := by
  apply (isQuotientMap_adjunctionMk (fun b : B => (b,(0:I))) f).continuous_lift_prod_right
  have he : (fun p : I × ((B × I) ⊕ X) => relativeMotion D f
      (p.1,adjunctionMk (fun b : B => (b,(0:I))) f p.2)) =
      (Sum.elim
        (fun p : I × (B × I) => mappingCylinderProduct f (cylinderMotion D p))
        (fun p : I × X => mappingCylinderOriginal f p.2)) ∘
          Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨s,p | x⟩ <;> rfl
  rw [he]
  exact (((mappingCylinderProduct f).continuous.comp (continuous_cylinderMotion D)).sumElim
    ((mappingCylinderOriginal f).continuous.comp continuous_snd)).comp
      Homeomorph.prodSumDistrib.continuous

def relativeHomotopy (D : NDRData B A) (f : C(B,X)) :
    C(I × MappingCylinder f,MappingCylinder f) :=
  ⟨relativeMotion D f,continuous_relativeMotion D f⟩

theorem relativeMotion_start (D : NDRData B A) (f : C(B,X)) (p : MappingCylinder f) :
    relativeMotion D f (0,p) = p := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change mappingCylinderProduct f (cylinderMotion D (0,p)) = mappingCylinderProduct f p
      rw [cylinderMotion_start]
    | inr x => rfl

theorem relativeMotion_ray_fixed (D : NDRData B A) (f : C(B,X)) (s : I)
    (b : B) (hb : b ∈ A) (t : I) :
    relativeMotion D f (s,mappingCylinderProduct f (b,t)) = mappingCylinderProduct f (b,t) := by
  rw [relativeMotion_product, cylinderMotion_fixed D s (b,t) (Or.inr hb)]

def relativeCore (f : C(B,X)) (A : Set B) : Set (MappingCylinder f) :=
  range (mappingCylinderOriginal f) ∪ mappingCylinderProduct f '' (A ×ˢ (univ : Set I))

theorem relativeMotion_finish (D : NDRData B A) (f : C(B,X)) (p : MappingCylinder f) :
    relativeMotion D f (1,p) ∈ relativeCore f A := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inr x => exact Or.inl ⟨x,rfl⟩
    | inl p =>
      change mappingCylinderProduct f (cylinderMotion D (1,p)) ∈ relativeCore f A
      rcases cylinderMotion_finish D p with ht | hb
      · apply Or.inl
        refine ⟨f (cylinderMotion D (1,p)).1,?_⟩
        have hp : cylinderMotion D (1,p) = ((cylinderMotion D (1,p)).1,0) :=
          Prod.ext rfl ht
        rw [hp]
        exact (mappingCylinder_seam f _).symm
      · exact Or.inr ⟨cylinderMotion D (1,p),⟨hb,mem_univ _⟩,rfl⟩

theorem relativeMappingCylinderTarget_holds : relativeMappingCylinderTarget.{u,v} := by
  intro B X _ _ A D f
  exact ⟨relativeHomotopy D f,relativeMotion_start D f,relativeMotion_original D f,
    relativeMotion_ray_fixed D f,relativeMotion_finish D f,fun s b t => rfl⟩

end Poincare4D.RelativeMappingCylinderCollapse
