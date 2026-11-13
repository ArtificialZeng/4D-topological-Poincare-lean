import TriadContractR5Target
import InstanceNoHandles

/-! Actual product topology, empty handle adjunctions and singular (homology (P := P)),
for an arbitrary base P. Smooth corner geometry is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.ProductTopology
open DifferentialGeometry.Topology CompactTriadInterface CompactTriadInterfaceR2 TriadContractR3
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
local notation "X" => P × unitInterval

def lower : Set X := {x | x.2 = 0}
def upper : Set X := {x | x.2 = 1}
def height : C(X,ℝ) := ⟨fun x => (x.2 : ℝ), by fun_prop⟩
def bottom : C(P,X) := ⟨fun p => (p,0), by fun_prop⟩
def top : C(P,X) := ⟨fun p => (p,1), by fun_prop⟩

theorem lower_closed : IsClosed ((lower (P := P))) := isClosed_eq continuous_snd continuous_const
theorem upper_closed : IsClosed ((upper (P := P))) := isClosed_eq continuous_snd continuous_const
theorem horizontal_disjoint : Disjoint ((lower (P := P))) upper := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact zero_ne_one (hx.symm.trans hy)

def footInclusion (k : ℕ) (q : Fin 0 × Foot k) : Fin 0 × Handle k := (q.1,q.2.val)
def attaching (k : ℕ) : Fin 0 × Foot k → X := fun q => q.1.elim0
def cells (k : ℕ) : Fin 0 × Handle k → X := fun q => q.1.elim0

def emptyRealization (k : ℕ) : AdjunctionSpace (footInclusion k) ((attaching (P := P)) k) ≃ₜ X where
  toFun := Quot.lift (Sum.elim ((cells (P := P)) k) id) (by rintro _ _ ⟨q,_⟩; exact q.1.elim0)
  invFun := adjunctionLower ((attaching (P := P)) k)
  left_inv := by
    intro q
    induction q using Quot.inductionOn with
    | h a => cases a with
      | inl a => exact a.1.elim0
      | inr x => rfl
  right_inv := by intro x; rfl
  continuous_toFun := continuous_adjunction_lift _ _ _
    (continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_id⟩)
  continuous_invFun := continuous_adjunctionLower _ _

theorem emptyRealization_lower (k : ℕ) (x : X) :
    (emptyRealization (P := P)) k (adjunctionLower ((attaching (P := P)) k) x) = x := rfl

def retractLower : C(X,(lower (P := P))) := ⟨fun x => ⟨(x.1,0),rfl⟩,by fun_prop⟩
def lowerEquiv : (lower (P := P)) ≃ₕ X where
  toFun := singularSubspaceInclusion (lower (P := P))
  invFun := (retractLower (P := P))
  left_inv := ⟨{
    toFun := fun z => z.2
    continuous_toFun := continuous_snd
    map_zero_left := by
      intro a
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact a.property
    map_one_left := by intro a; rfl }⟩
  right_inv := ⟨{
    toFun := fun z => (z.2.1,⟨(z.1 : ℝ)*(z.2.2 : ℝ),by
      constructor
      · exact mul_nonneg z.1.property.1 z.2.2.property.1
      · nlinarith [z.1.property.1,z.1.property.2,z.2.2.property.1,z.2.2.property.2]⟩)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x; apply Prod.ext; rfl; apply Subtype.ext
      simp [singularSubspaceInclusion,retractLower]
    map_one_left := by intro x; apply Prod.ext; rfl; apply Subtype.ext; simp }⟩

theorem relative_lower_subsingleton (n : ℕ) :
    Subsingleton (integralRelativeHomology (n+1) (lower (P := P))) := by
  have hi : Injective (integralSingularHomologyMap n (singularSubspaceInclusion (lower (P := P)))) :=
    (integralSingularHomologyHomotopyEquiv n (lowerEquiv (P := P))).injective
  have hs : Surjective (integralSingularHomologyMap (n+1) (singularSubspaceInclusion (lower (P := P)))) :=
    (integralSingularHomologyHomotopyEquiv (n+1) (lowerEquiv (P := P))).surjective
  have hz (z : integralRelativeHomology (n+1) (lower (P := P))) : z = 0 := by
    have hd : integralRelativeConnecting n (lower (P := P)) z = 0 := by
      apply hi
      simpa using (integralRelative_exact_subspace n (lower (P := P))).apply_apply_eq_zero z
    obtain ⟨a,rfl⟩ := (integralRelative_exact_relative n (lower (P := P)) z).mp hd
    obtain ⟨b,rfl⟩ := hs a
    exact (integralRelative_exact_absolute (n+1) (lower (P := P))).apply_apply_eq_zero b
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

def faces : Faces X := ⟨(lower (P := P)),(upper (P := P)),(lower_closed (P := P)),(upper_closed (P := P)),(horizontal_disjoint (P := P))⟩

def layer (k : ℕ) : Layer (faces (P := P)) (faces (P := P)) k 0 where
  inclusion := ContinuousMap.id X
  inclusion_embedding := continuous_id.isClosedEmbedding (fun _ _ h => h)
  attach := ⟨(attaching (P := P)) k,continuous_of_discreteTopology⟩
  attach_embedding := by
    apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    · exact continuous_of_discreteTopology
    · intro a; exact a.1.elim0
    · intro s hs
      have he : ((attaching (P := P)) k) '' s = ∅ := by ext x; simp [attaching]
      change IsClosed (((attaching (P := P)) k) '' s)
      rw [he]; exact isClosed_empty
  attach_upper := by intro q; exact q.1.elim0
  cells := ⟨(cells (P := P)) k,continuous_of_discreteTopology⟩
  cells_embedding := by
    apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    · exact continuous_of_discreteTopology
    · intro a; exact a.1.elim0
    · intro s hs
      have he : ((cells (P := P)) k) '' s = ∅ := by ext x; simp [cells]
      change IsClosed (((cells (P := P)) k) '' s)
      rw [he]; exact isClosed_empty
  quotient := (emptyRealization (P := P)) k
  old_eq := by intro x; rfl
  cell_eq := by intro q; exact q.1.elim0
  seam := by intro q; exact q.1.elim0
  lower_eq := by simp [faces]
  upper_eq := by
    have ha : ((attaching (P := P)) k) '' {q | ‖q.2.val.2.val‖ < 1} = ∅ := by
      ext x; simp [attaching]
    have hc : ((cells (P := P)) k) '' {q | q.2 ∈ FreeFace k} = ∅ := by
      ext x; simp [cells]
    simp [ha,hc,faces]

theorem old_eq_univ (k : ℕ) : ((layer (P := P)) k).old = (univ : Set X) := by
  ext x; exact ⟨fun _ => trivial,fun _ => ⟨x,rfl⟩⟩

def initialProduct : X ≃ₜ (faces (P := P)).lower × unitInterval where
  toFun := fun x => (⟨(x.1,0),rfl⟩,x.2)
  invFun := fun x => (x.1.val.1,x.2)
  left_inv := by intro x; rfl
  right_inv := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact x.1.property.symm
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def filtration : Filtration (A := X) (B := X) (faces (P := P)) where
  initialFaces := (faces (P := P))
  middleFaces := (faces (P := P))
  two := 0
  three := 0
  twoLayer := (layer (P := P)) 2
  threeLayer := (layer (P := P)) 3
  initialProduct := (initialProduct (P := P))
  initial_lower := by intro x; rfl
  initial_upper := by intro x; rfl
  initial_bottom := by
    intro x hx
    apply Prod.ext
    · rfl
    · exact hx

instance pair_subsingleton (n : ℕ) :
    Subsingleton (integralRelativeHomology n (univ : Set X)) :=
  integralRelativeHomology_univ_subsingleton n

def homology : Homology (filtration (P := P)) where
  orientationTwo := fun j => j.elim0
  orientationThree := fun j => j.elim0
  twoBasis := by
    change (Fin 0 → ℤ) ≃ₗ[ℤ] integralRelativeHomology 2 ((layer (P := P)) 2).old
    rw [old_eq_univ]
    exact LinearEquiv.ofSubsingleton _ _
  threeBasis := by
    change (Fin 0 → ℤ) ≃ₗ[ℤ] integralRelativeHomology 3 ((layer (P := P)) 3).old
    rw [old_eq_univ]
    exact LinearEquiv.ofSubsingleton _ _
  two_generator := by intro j; exact j.elim0
  three_generator := by intro j; exact j.elim0

instance (k n : ℕ) : Subsingleton (integralRelativeHomology n ((layer (P := P)) k).old) := by
  rw [old_eq_univ]; infer_instance

def classes : Classes (homology (P := P)) where
  map := 0
  square := by
    intro c
    let : Subsingleton (integralRelativeHomology 3 (filtration (P := P)).threeLayer.old) := by
      change Subsingleton (integralRelativeHomology 3 ((layer (P := P)) 3).old)
      infer_instance
    exact Subsingleton.elim _ _
  faithful := by
    intro a b h
    let : Subsingleton (integralRelativeHomology 3 (faces (P := P)).lower) :=
      (relative_lower_subsingleton (P := P)) 2
    exact Subsingleton.elim a b

def marks : Marks (filtration (P := P)) where
  ascending := fun j => j.elim0
  descending := fun j => j.elim0
  ascending_embedding := by intro j; exact j.elim0
  descending_embedding := by intro j; exact j.elim0
  belt_eq := by intro j; exact j.elim0
  foot_eq := by intro j; exact j.elim0


/-- The incidence map is derived from actual singular (homology (P := P)), and vanishes. -/
theorem boundary_zero : incidence ((homology (P := P))) = 0 := by
  apply LinearMap.ext
  intro c
  funext j
  exact j.elim0

/-- The intended side is the vertical product over a specified base boundary. -/
def side (S : Set P) : Set X := {x | x.1 ∈ S}

def sideProduct (S : Set P) : side S ≃ₜ (side S ∩ lower : Set X) × unitInterval where
  toFun := fun x => (⟨(x.val.1,0),x.property,rfl⟩,x.val.2)
  invFun := fun x => ⟨(x.1.val.1,x.2),x.1.property.1⟩
  left_inv := by intro x; rfl
  right_inv := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact x.1.property.2.symm
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem side_nonempty (S : Set P) (h : S.Nonempty) : (side S).Nonempty := by
  obtain ⟨p,hp⟩ := h
  exact ⟨(p,0),hp⟩

end Poincare4D.TriadContractR5.ProductTopology
