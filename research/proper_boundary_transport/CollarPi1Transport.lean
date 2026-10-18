import PairedCollarPush

/-! Fundamental-group transport through the same actual paired collar.
This does not posit a collar's existence or any complement-group theorem. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.ProperBoundaryTransport
variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]

def ambientInclusion (e : C(B × Time,M)) : C(↥((collarBoundary e)ᶜ : Set M),M) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def ambientHomotopyEquiv (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) : ↥((collarBoundary e)ᶜ : Set M) ≃ₕ M := by
  let E := complementHomotopyEquiv e he ho ∅ ∅ (by simp)
  let a : ↥(innerComplement e ∅) ≃ₜ ↥((collarBoundary e)ᶜ : Set M) :=
    Homeomorph.setCongr (by simp [innerComplement])
  let b : ↥((∅ : Set M)ᶜ) ≃ₜ M :=
    (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ M)
  exact (a.symm.toHomotopyEquiv.trans E).trans b.toHomotopyEquiv

theorem ambientHomotopyEquiv_apply (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (x : ↥((collarBoundary e)ᶜ : Set M)) :
    ambientHomotopyEquiv e he ho x = x.val := rfl

theorem ambientInclusion_bijective (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (x : ↥((collarBoundary e)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (ambientInclusion e) x) := by
  let E := ambientHomotopyEquiv e he ho
  have hb := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    E x (E x) rfl
  have hm : FundamentalGroup.mapOfEq E.toFun (rfl : E x = E x) =
      FundamentalGroup.map (ambientInclusion e) x := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hm] at hb
  exact hb

def complementInclusion (S : Set M) : C(↥(Sᶜ : Set M),M) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def innerAmbientInclusion (e : C(B × Time,M)) (S : Set M) :
    C(↥(innerComplement e S),↥((collarBoundary e)ᶜ : Set M)) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

private theorem group_map_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext p
  exact Path.Homotopic.Quotient.map_comp

/-- The original complement inclusion is an isomorphism whenever its
boundaryless interior inclusion is. Both vertical arrows of the actual
commuting square are proved isomorphisms by the same paired collar. -/
theorem complement_bijective_of_interior (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (S : Set M) (A : Set B)
    (hproduct : ∀ p : B × Time, e p ∈ S ↔ p.1 ∈ A)
    (x : ↥(innerComplement e S))
    (hi : Function.Bijective (FundamentalGroup.map (innerAmbientInclusion e S) x)) :
    Function.Bijective (FundamentalGroup.map (complementInclusion S) (innerInclusion e S x)) := by
  have ha := ambientInclusion_bijective e he ho (innerAmbientInclusion e S x)
  have hc := innerInclusion_bijective e he ho S A hproduct x
  have hcomp : Function.Bijective
      ((FundamentalGroup.map (complementInclusion S) (innerInclusion e S x)) ∘
        (FundamentalGroup.map (innerInclusion e S) x)) := by
    have h := ha.comp hi
    change Function.Bijective
      ((FundamentalGroup.map (ambientInclusion e) (innerAmbientInclusion e S x)).comp
        (FundamentalGroup.map (innerAmbientInclusion e S) x)) at h
    rw [← group_map_comp] at h
    change Function.Bijective (FundamentalGroup.map
      ((complementInclusion S).comp (innerInclusion e S)) x) at h
    rw [group_map_comp] at h
    exact h
  exact (Function.Bijective.of_comp_iff _ hc).mp hcomp


private theorem basepoint_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x g) := by
  apply End.ext
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  let F := FundamentalGroupoid.map f
  change F.map (Groupoid.inv a ≫ g.asHom ≫ a) =
    Groupoid.inv (F.map a) ≫ F.map g.asHom ≫ F.map a
  simp

private theorem bijective_at_other_basepoint {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) {x y : X} (p : Path x y)
    (h : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let d := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  constructor
  · intro a b hab
    apply e.symm.injective
    apply h.injective
    apply d.injective
    have ha := basepoint_naturality f p (e.symm a)
    have hb := basepoint_naturality f p (e.symm b)
    exact ha.symm.trans (by simpa only [e, MulEquiv.apply_symm_apply] using hab) |>.trans hb
  · intro g
    obtain ⟨a,ha⟩ := h.surjective (d.symm g)
    refine ⟨e a,?_⟩
    rw [basepoint_naturality,ha]
    exact d.apply_symm_apply g

/-- No component or global path-connectedness premise is needed for the
basepoint transport: the actual collar homotopy supplies its own path. -/
theorem complement_bijective_all (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (S : Set M) (A : Set B)
    (hproduct : ∀ p : B × Time, e p ∈ S ↔ p.1 ∈ A)
    (hi : ∀ z : ↥(innerComplement e S),
      Function.Bijective (FundamentalGroup.map (innerAmbientInclusion e S) z))
    (x : ↥(Sᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (complementInclusion S) x) := by
  let y : ↥(innerComplement e S) := ⟨push e he 1 x.val,
    push_avoids_boundary e he 1 x.val (by norm_num),
    fun h => x.property ((push_mem_iff e he S A hproduct 1 x.val).mp h)⟩
  let p : Path x (innerInclusion e S y) :=
    { toFun := fun t => ⟨push e he t x.val,
        fun h => x.property ((push_mem_iff e he S A hproduct t x.val).mp h)⟩
      continuous_toFun := ((continuous_push e he ho).comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := by apply Subtype.ext; exact push_zero e he x.val
      target' := rfl }
  exact bijective_at_other_basepoint (complementInclusion S) p.symm
    (complement_bijective_of_interior e he ho S A hproduct y (hi y))

end Poincare4D.ProperBoundaryTransport
