import I4CPathCoverFG
import I3CLocalPathNull

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.H1.Handle.I4S

variable {A : Type*} [TopologicalSpace A]

abbrev Q {A : Type*} [TopologicalSpace A] (x y : A) := Path.Homotopic.Quotient x y
abbrev pmk {x y : A} (p : Path x y) : Q x y := Path.Homotopic.Quotient.mk p

def subMap {B C : Set A} (h : B ⊆ C) : C(B,C) :=
  ⟨fun x => ⟨x.val,h x.property⟩, continuous_subtype_val.subtype_mk _⟩

def subVal (B : Set A) : C(B,A) := ⟨Subtype.val,continuous_subtype_val⟩

def restrictPath {B : Set A} {x y : A} {hx : x ∈ B} {hy : y ∈ B}
    (p : Path x y) (hp : ∀ t, p t ∈ B) : Path (⟨x,hx⟩ : B) ⟨y,hy⟩ :=
  ⟨⟨fun t => ⟨p t,hp t⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩

/-- A homotopy with image in the chosen subset is a homotopy in its subtype.
The two supplied paths only need to agree after forgetting the subtype. -/
theorem confined_homotopy {B : Set A} {x y : B} (p q : Path x y)
    (H : (p.map continuous_subtype_val).Homotopy (q.map continuous_subtype_val))
    (hH : ∀ z, H z ∈ B) : p.Homotopic q := by
  refine ⟨{
    toFun := fun z => ⟨H z,hH z⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext (H.apply_zero t)
    map_one_left := fun t => Subtype.ext (H.apply_one t)
    prop' := fun t u hu => Subtype.ext (H.prop' t u hu) }⟩

/-- A path ending at the side through a controlled homotopy can be straightened
inside the controlled set, with its side path also inside that set. -/
theorem confined_side_path {S B K : Set A} (hKB : K ⊆ B) {x y : K}
    {hx : x.val ∈ S} {hy : y.val ∈ S} (p : Path x y)
    (q : Path (⟨x.val,hx⟩ : S) ⟨y.val,hy⟩)
    (H : (p.map continuous_subtype_val).Homotopy (q.map continuous_subtype_val))
    (hH : ∀ z, H z ∈ B) :
    ∃ d : Path (⟨x.val,hx,hKB x.property⟩ : (S ∩ B : Set A))
        ⟨y.val,hy,hKB y.property⟩,
      (p.map (subMap hKB).continuous).Homotopic
        (d.map (subMap (inter_subset_right : S ∩ B ⊆ B)).continuous) := by
  have hq : ∀ t, (q t).val ∈ S ∩ B := fun t => ⟨(q t).property,by
    have h := hH (1,t)
    rwa [H.apply_one] at h⟩
  have hxs : x.val ∈ S ∩ B := ⟨hx,hKB x.property⟩
  have hys : y.val ∈ S ∩ B := ⟨hy,hKB y.property⟩
  let d := restrictPath (B := S ∩ B) (hx := hxs) (hy := hys)
    (q.map continuous_subtype_val) hq
  refine ⟨d, ?_⟩
  exact confined_homotopy _ _ H hH

/-- Passing from a smaller controlled subtype to a larger one preserves an
already constructed side path and its homotopy. -/
theorem confined_side_path_mono {S V B K : Set A} (hKV : K ⊆ V) (hVB : V ⊆ B)
    {x y : K} {hx : x.val ∈ S} {hy : y.val ∈ S} (p : Path x y)
    (d : Path (⟨x.val,hx,hKV x.property⟩ : (S ∩ V : Set A)) ⟨y.val,hy,hKV y.property⟩)
    (h : (p.map (subMap hKV).continuous).Homotopic
      (d.map (subMap (inter_subset_right : S ∩ V ⊆ V)).continuous)) :
    ∃ d' : Path (⟨x.val,hx,hVB (hKV x.property)⟩ : (S ∩ B : Set A))
          ⟨y.val,hy,hVB (hKV y.property)⟩,
      (p.map (subMap (hKV.trans hVB)).continuous).Homotopic
        (d'.map (subMap (inter_subset_right : S ∩ B ⊆ B)).continuous) := by
  let i : C(↥(S ∩ V),↥(S ∩ B)) := subMap (fun _ hx => ⟨hx.1,hVB hx.2⟩)
  let d' := d.map i.continuous
  refine ⟨d', ?_⟩
  exact h.map (subMap hVB)

/-- A compact, locally path connected space has finitely many components. -/
theorem finite_components_of_compact (A : Type*) [TopologicalSpace A]
    [LocallyPathConnectedSpace A] [CompactSpace A] : Finite (ConnectedComponents A) := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x : A => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  refine Finite.of_surjective (fun x : s => ConnectedComponents.mk x.val) fun c => ?_
  obtain ⟨y,rfl⟩ := Quot.exists_rep c
  have hy := hs (mem_univ y)
  simp only [mem_iUnion] at hy
  obtain ⟨x,hx,hyx⟩ := hy
  exact ⟨⟨x,hx⟩,ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hyx)⟩

/-- A path stays in the connected component of its initial point. -/
theorem path_in_connectedComponent {x y : A} (p : Path x y) :
    ∀ t, p t ∈ connectedComponent x := by
  intro t
  exact (isPreconnected_range p.continuous).subset_connectedComponent
    ⟨0,p.source⟩ (mem_range_self t)

end Poincare4D.H1.Handle.I4S
