import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Lattice

/-! A genuine global collar push. The only geometric input is an actual
closed collar with an open initial strip. A product subset is preserved
throughout, so the same construction works on its complement. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.ProperBoundaryTransport
variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]

abbrev Time := unitInterval

def height (t s : Time) : Time :=
  ⟨max ((t : ℝ)/2) (s : ℝ),
    le_trans s.property.1 (le_max_right _ _),
    max_le (by linarith [t.property.2]) s.property.2⟩

theorem continuous_height : Continuous (fun p : Time × Time => height p.1 p.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).div_const 2).sup
    (continuous_subtype_val.comp continuous_snd)

theorem height_zero (s : Time) : height 0 s = s := by
  apply Subtype.ext
  change max ((0:ℝ)/2) (s:ℝ) = (s:ℝ)
  simpa only [zero_div] using max_eq_right s.property.1

theorem height_pos (t s : Time) (ht : 0 < (t:ℝ)) : 0 < (height t s:ℝ) := by
  exact lt_of_lt_of_le (half_pos ht) (le_max_left _ _)

def collarBoundary (e : C(B × Time,M)) : Set M := range (fun b => e (b,0))
def initialStrip (e : C(B × Time,M)) : Set M := e '' {p | (p.2:ℝ) < 1/2}

def collarCoordinates (e : C(B × Time,M)) (he : IsClosedEmbedding e) :
    B × Time ≃ₜ range e := he.isEmbedding.toHomeomorph

def push (e : C(B × Time,M)) (he : IsClosedEmbedding e) (t : Time) (x : M) : M := by
  classical
  exact if hx : x ∈ range e then
    let p := (collarCoordinates e he).symm ⟨x,hx⟩
    e (p.1,height t p.2)
  else x

theorem push_on_collar (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (t : Time) (p : B × Time) : push e he t (e p) = e (p.1,height t p.2) := by
  have hp : (collarCoordinates e he).symm ⟨e p,mem_range_self p⟩ = p :=
    (collarCoordinates e he).symm_apply_apply p
  simp only [push, dite_eq_left (mem_range_self p), hp]

theorem push_off_strip (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (t : Time) (x : M) (hx : x ∉ initialStrip e) : push e he t x = x := by
  classical
  by_cases hr : x ∈ range e
  · obtain ⟨p,rfl⟩ := hr
    rw [push_on_collar]
    have hs : (1/2:ℝ) ≤ (p.2:ℝ) := by
      by_contra h
      exact hx ⟨p,lt_of_not_ge h,rfl⟩
    have hh : height t p.2 = p.2 := by
      apply Subtype.ext
      exact max_eq_right (le_trans (by linarith [t.property.2]) hs)
    rw [hh]
  · simp only [push,dite_eq_right hr]

theorem continuous_push (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) : Continuous (fun p : Time × M => push e he p.1 p.2) := by
  let K : Set (Time × M) := {p | p.2 ∈ range e}
  let C : Set (Time × M) := {p | p.2 ∉ initialStrip e}
  have hK : IsClosed K := he.isClosed_range.preimage continuous_snd
  have hC : IsClosed C := ho.isClosed_compl.preimage continuous_snd
  have hcover : K ∪ C = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hx : p.2 ∈ initialStrip e
    · obtain ⟨q,_,heq⟩ := hx
      exact Or.inl ⟨q,heq⟩
    · exact Or.inr hx
  rw [← continuousOn_univ,← hcover,continuousOn_union_iff_of_isClosed hK hC]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : K → range e := fun p => ⟨p.val.2,p.property⟩
    have hj : Continuous j := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hp := (collarCoordinates e he).symm.continuous.comp hj
    have ht : Continuous (fun p : K => p.val.1) := continuous_fst.comp continuous_subtype_val
    have hf : Continuous (fun p : K => e
        (((collarCoordinates e he).symm (j p)).1,
          height p.val.1 ((collarCoordinates e he).symm (j p)).2)) :=
      e.continuous.comp ((continuous_fst.comp hp).prodMk
        (continuous_height.comp (ht.prodMk (continuous_snd.comp hp))))
    apply hf.congr
    intro p
    have hr : p.val.2 ∈ range e := p.property
    simp only [Set.domRestrict, push, dite_eq_left hr]
    rfl
  · exact continuous_snd.continuousOn.congr (fun p hp => push_off_strip e he p.1 p.2 hp)

theorem push_zero (e : C(B × Time,M)) (he : IsClosedEmbedding e) (x : M) :
    push e he 0 x = x := by
  classical
  by_cases hr : x ∈ range e
  · obtain ⟨p,rfl⟩ := hr
    rw [push_on_collar,height_zero]
  · simp only [push,dite_eq_right hr]

theorem push_avoids_boundary (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (t : Time) (x : M) (ht : 0 < (t:ℝ)) : push e he t x ∉ collarBoundary e := by
  classical
  by_cases hr : x ∈ range e
  · obtain ⟨p,rfl⟩ := hr
    rw [push_on_collar]
    rintro ⟨b,hb⟩
    have hh := congrArg (fun q : B × Time => (q.2:ℝ)) (he.injective hb)
    exact (height_pos t p.2 ht).ne' hh.symm
  · rw [show push e he t x = x by simp only [push,dite_eq_right hr]]
    rintro ⟨b,hb⟩
    exact hr ⟨(b,0),hb⟩

theorem push_preserves_interior (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (t : Time) (x : M) (hx : x ∉ collarBoundary e) : push e he t x ∉ collarBoundary e := by
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · have heq : t = 0 := Subtype.ext ht.symm
    rw [heq,push_zero]
    exact hx
  · exact push_avoids_boundary e he t x ht

theorem push_mem_iff (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (S : Set M) (A : Set B) (hproduct : ∀ p : B × Time, e p ∈ S ↔ p.1 ∈ A)
    (t : Time) (x : M) : push e he t x ∈ S ↔ x ∈ S := by
  classical
  by_cases hr : x ∈ range e
  · obtain ⟨p,rfl⟩ := hr
    rw [push_on_collar,hproduct,hproduct]
  · simp only [push,dite_eq_right hr]


/-- The literal interior part of a complement, relative to the collar's
actual zero boundary. -/
def innerComplement (e : C(B × Time,M)) (S : Set M) : Set M :=
  (collarBoundary e)ᶜ ∩ Sᶜ

def innerInclusion (e : C(B × Time,M)) (S : Set M) :
    C(↥(innerComplement e S),↥(Sᶜ : Set M)) :=
  ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩

/-- One actual collar simultaneously internalizes the ambient space and
the complement of every subset that is a product throughout that collar.
The forward map is the literal inclusion. -/
def complementHomotopyEquiv (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (S : Set M) (A : Set B)
    (hproduct : ∀ p : B × Time, e p ∈ S ↔ p.1 ∈ A) :
    ↥(innerComplement e S) ≃ₕ ↥(Sᶜ : Set M) := by
  let j := innerInclusion e S
  let r : C(↥(Sᶜ : Set M),↥(innerComplement e S)) :=
    ⟨fun x => ⟨push e he 1 x.val,
      push_avoids_boundary e he 1 x.val (by norm_num),
      fun h => x.property ((push_mem_iff e he S A hproduct 1 x.val).mp h)⟩,
      ((continuous_push e he ho).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hleft : (ContinuousMap.id ↥(innerComplement e S)).Homotopic (r.comp j) := by
    refine ⟨{
      toFun := fun p => ⟨push e he p.1 p.2.val,
        push_preserves_interior e he p.1 p.2.val p.2.property.1,
        fun h => p.2.property.2 ((push_mem_iff e he S A hproduct p.1 p.2.val).mp h)⟩
      continuous_toFun := ((continuous_push e he ho).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      exact push_zero e he x.val
    · intro x
      rfl
  have hright : (ContinuousMap.id ↥(Sᶜ : Set M)).Homotopic (j.comp r) := by
    refine ⟨{
      toFun := fun p => ⟨push e he p.1 p.2.val,
        fun h => p.2.property ((push_mem_iff e he S A hproduct p.1 p.2.val).mp h)⟩
      continuous_toFun := ((continuous_push e he ho).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      exact push_zero e he x.val
    · intro x
      rfl
  exact { toFun := j, invFun := r, left_inv := hleft.symm, right_inv := hright.symm }

theorem complementHomotopyEquiv_apply (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (S : Set M) (A : Set B)
    (hproduct : ∀ p : B × Time, e p ∈ S ↔ p.1 ∈ A)
    (x : ↥(innerComplement e S)) :
    (complementHomotopyEquiv e he ho S A hproduct x : M) = x.val := rfl

/-- The induced homomorphism is that of the actual interior inclusion,
including its original basepoint, rather than an unspecified isomorphism. -/
theorem innerInclusion_bijective (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) (S : Set M) (A : Set B)
    (hproduct : ∀ p : B × Time, e p ∈ S ↔ p.1 ∈ A)
    (x : ↥(innerComplement e S)) :
    Function.Bijective (FundamentalGroup.map (innerInclusion e S) x) := by
  let E := complementHomotopyEquiv e he ho S A hproduct
  have hb := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    E x (E x) rfl
  have hm : FundamentalGroup.mapOfEq E.toFun (rfl : E x = E x) =
      FundamentalGroup.map (innerInclusion e S) x := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hm] at hb
  exact hb

end Poincare4D.ProperBoundaryTransport
