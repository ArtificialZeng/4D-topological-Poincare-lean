import Poincare4D.FiberGraphPush
import DifferentialGeometry.Topology.ClosedCover
import Mathlib.Topology.Compactness.Compact

/-! The closed two-piece pasting used by a Connelly graph push.
Both directions of overlap agreement are checked, so the resulting map
is an actual homeomorphism of the full unions, not just a continuous map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]

private def replacementPieces (K L : Set Y) (b : Bool) : Set ↥(K∪L) :=
  if b then Subtype.val ⁻¹' L else Subtype.val ⁻¹' K

private def replacementBranch {K K' L : Set Y} (e : K ≃ₜ K') (b : Bool) :
    C(replacementPieces K L b,Y) := by
  cases b
  · exact ⟨fun p=>(e ⟨p.val.val,p.property⟩:Y),
      continuous_subtype_val.comp (e.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun p=>p.property)))⟩
  · exact ⟨fun p=>p.val.val,continuous_subtype_val.comp continuous_subtype_val⟩

private theorem replacementBranch_agree {K K' L : Set Y} (e : K ≃ₜ K')
    (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val)
    (i j : Bool) (x : ↥(K∪L)) (hi:x∈replacementPieces K L i)
    (hj:x∈replacementPieces K L j) :
    replacementBranch e i ⟨x,hi⟩=replacementBranch e j ⟨x,hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact hfix ⟨x.val,hi⟩ hj
  · exact (hfix ⟨x.val,hj⟩ hi).symm
  · rfl

omit [TopologicalSpace Y] in
private theorem replacement_cover (K L : Set Y) : ⋃b,replacementPieces K L b=univ := by
  apply eq_univ_of_forall
  rintro ⟨x,hx⟩
  rcases hx with hx|hx
  · exact mem_iUnion.mpr ⟨false,hx⟩
  · exact mem_iUnion.mpr ⟨true,hx⟩

private theorem replacement_closed {K L : Set Y} (hK:IsClosed K) (hL:IsClosed L)
    (b:Bool) : IsClosed (replacementPieces K L b) := by
  cases b
  · exact hK.preimage continuous_subtype_val
  · exact hL.preimage continuous_subtype_val

/-- The actual continuous replacement on K ∪ L, equal to e on K and to
identity on L. This does not assume injectivity of the glued map. -/
def replacementMap {K K' L : Set Y} (hK:IsClosed K) (hL:IsClosed L)
    (e : K ≃ₜ K') (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val) : C(↥(K∪L),Y) :=
  ContinuousMap.liftClosedCover (replacementPieces K L) (replacementBranch e)
    (replacementBranch_agree e hfix) (replacement_cover K L)
    (replacement_closed hK hL) (locallyFinite_of_finite _)

theorem replacementMap_on_left {K K' L : Set Y} (hK:IsClosed K) (hL:IsClosed L)
    (e : K ≃ₜ K') (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val) (x:↥(K∪L)) (hx:x.val∈K) :
    replacementMap hK hL e hfix x=e ⟨x.val,hx⟩ := by
  exact ContinuousMap.liftClosedCover_coe (i:=false) ⟨x,hx⟩

theorem replacementMap_on_right {K K' L : Set Y} (hK:IsClosed K) (hL:IsClosed L)
    (e : K ≃ₜ K') (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val) (x:↥(K∪L)) (hx:x.val∈L) :
    replacementMap hK hL e hfix x=x.val := by
  exact ContinuousMap.liftClosedCover_coe (i:=true) ⟨x,hx⟩

theorem replacementMap_mem {K K' L : Set Y} (hK:IsClosed K) (hL:IsClosed L)
    (e : K ≃ₜ K') (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val) (x:↥(K∪L)) :
    replacementMap hK hL e hfix x∈K'∪L := by
  rcases x.property with hx|hx
  · rw [replacementMap_on_left hK hL e hfix x hx]
    exact Or.inl (e ⟨x.val,hx⟩).property
  · rw [replacementMap_on_right hK hL e hfix x hx]
    exact Or.inr hx

/-- Both actual overlap identities are sufficient to glue the two
homeomorphisms on the full closed unions. No compactness is needed. -/
def closedReplacementHomeomorph {K K' L : Set Y}
    (hK:IsClosed K) (hK':IsClosed K') (hL:IsClosed L) (e : K ≃ₜ K')
    (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val)
    (hinvfix : ∀x:K',x.val∈L→(e.symm x:Y)=x.val) : ↥(K∪L) ≃ₜ ↥(K'∪L) where
  toFun x:=⟨replacementMap hK hL e hfix x,replacementMap_mem hK hL e hfix x⟩
  invFun y:=⟨replacementMap hK' hL e.symm hinvfix y,
    replacementMap_mem hK' hL e.symm hinvfix y⟩
  left_inv x:=by
    apply Subtype.ext
    change replacementMap hK' hL e.symm hinvfix
      ⟨replacementMap hK hL e hfix x,replacementMap_mem hK hL e hfix x⟩=x.val
    rcases x.property with hx|hx
    · have hearg : (⟨replacementMap hK hL e hfix x,replacementMap_mem hK hL e hfix x⟩:↥(K'∪L))=
          ⟨e ⟨x.val,hx⟩,Or.inl (e ⟨x.val,hx⟩).property⟩ :=
        Subtype.ext (replacementMap_on_left hK hL e hfix x hx)
      rw [hearg,replacementMap_on_left hK' hL e.symm hinvfix
        ⟨(e ⟨x.val,hx⟩:Y),Or.inl (e ⟨x.val,hx⟩).property⟩ (e ⟨x.val,hx⟩).property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x.val,hx⟩)
    · have hearg : (⟨replacementMap hK hL e hfix x,replacementMap_mem hK hL e hfix x⟩:↥(K'∪L))=
          ⟨x.val,Or.inr hx⟩ := Subtype.ext (replacementMap_on_right hK hL e hfix x hx)
      rw [hearg]
      exact replacementMap_on_right hK' hL e.symm hinvfix ⟨x.val,Or.inr hx⟩ hx
  right_inv y:=by
    apply Subtype.ext
    change replacementMap hK hL e hfix
      ⟨replacementMap hK' hL e.symm hinvfix y,replacementMap_mem hK' hL e.symm hinvfix y⟩=y.val
    rcases y.property with hy|hy
    · have hearg : (⟨replacementMap hK' hL e.symm hinvfix y,replacementMap_mem hK' hL e.symm hinvfix y⟩:↥(K∪L))=
          ⟨e.symm ⟨y.val,hy⟩,Or.inl (e.symm ⟨y.val,hy⟩).property⟩ :=
        Subtype.ext (replacementMap_on_left hK' hL e.symm hinvfix y hy)
      rw [hearg,replacementMap_on_left hK hL e hfix
        ⟨(e.symm ⟨y.val,hy⟩:Y),Or.inl (e.symm ⟨y.val,hy⟩).property⟩
          (e.symm ⟨y.val,hy⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y.val,hy⟩)
    · have hearg : (⟨replacementMap hK' hL e.symm hinvfix y,replacementMap_mem hK' hL e.symm hinvfix y⟩:↥(K∪L))=
          ⟨y.val,Or.inr hy⟩ := Subtype.ext (replacementMap_on_right hK' hL e.symm hinvfix y hy)
      rw [hearg]
      exact replacementMap_on_right hK hL e hfix ⟨y.val,Or.inr hy⟩ hy
  continuous_toFun:=(replacementMap hK hL e hfix).continuous.subtype_mk _
  continuous_invFun:=(replacementMap hK' hL e.symm hinvfix).continuous.subtype_mk _

@[simp] theorem closedReplacementHomeomorph_on_left {K K' L : Set Y}
    (hK:IsClosed K) (hK':IsClosed K') (hL:IsClosed L) (e : K ≃ₜ K')
    (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val)
    (hinvfix : ∀x:K',x.val∈L→(e.symm x:Y)=x.val) (x:↥(K∪L)) (hx:x.val∈K) :
    (closedReplacementHomeomorph hK hK' hL e hfix hinvfix x:Y)=e ⟨x.val,hx⟩ :=
  replacementMap_on_left hK hL e hfix x hx

@[simp] theorem closedReplacementHomeomorph_on_right {K K' L : Set Y}
    (hK:IsClosed K) (hK':IsClosed K') (hL:IsClosed L) (e : K ≃ₜ K')
    (hfix : ∀x:K,x.val∈L→(e x:Y)=x.val)
    (hinvfix : ∀x:K',x.val∈L→(e.symm x:Y)=x.val) (x:↥(K∪L)) (hx:x.val∈L) :
    (closedReplacementHomeomorph hK hK' hL e hfix hinvfix x:Y)=x.val :=
  replacementMap_on_right hK hL e hfix x hx

end Poincare4D.ConnellyCollaring
