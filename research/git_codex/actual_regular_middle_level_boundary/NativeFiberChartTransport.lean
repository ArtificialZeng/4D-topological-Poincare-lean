import NativeProductHalfSpaceChart
import LevelRestriction

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport NativeLevelRestriction

section Transfer
variable {S W : Type} [TopologicalSpace S] [TopologicalSpace W]

/-- Fiber restriction and an actual product-level halfspace chart give a
chart on the original full level. Physical depth is transported exactly. -/
theorem exists_fiber_chart_from_native_product
    (e : OpenPartialHomeomorph (S × unitInterval) W) (g : W → ℝ)
    (c : ℝ) (p : S) (hp : (p,0)∈e.source) (hc : g (e (p,0))=c)
    (depth : W → ℝ)
    (hd : ∀ q∈e.source, depth (e q)=(q.2 : ℝ))
    (C : OpenPartialHomeomorph (NativeProductLevel (g ∘ e) c) (EuclideanHalfSpace 4))
    (hC : (⟨(p,0),hc⟩ : NativeProductLevel (g ∘ e) c)∈C.source)
    (hread : ∀ q∈C.source, (q.val.2 : ℝ)<1/2 ∧ (C q).val 0=(q.val.2 : ℝ)) :
    ∃ E : OpenPartialHomeomorph {w : W // g w=c} (EuclideanHalfSpace 4),
      (⟨e (p,0),hc⟩ : {w : W // g w=c})∈E.source ∧
      ∀ w∈E.source, depth w.val<1/2 ∧ (E w).val 0=depth w.val := by
  let L := levelRestriction e (g ∘ e) g c (fun _ _ => rfl) (p,0) hp hc
  let q₀ : NativeProductLevel (g ∘ e) c := ⟨(p,0),hc⟩
  let w₀ : {w : W // g w=c} := ⟨e (p,0),hc⟩
  have hL₀ : L q₀=w₀ := Subtype.ext
    (levelRestriction_apply_val e (g ∘ e) g c (fun _ _ => rfl) (p,0) hp hc q₀ hp)
  have hw₀ : w₀∈L.target := by
    rw [← hL₀]
    exact L.map_source hp
  have hinv₀ : L.symm w₀=q₀ := by
    rw [← hL₀]
    exact L.left_inv hp
  let E := L.symm.trans C
  refine ⟨E,⟨hw₀,by change L.symm w₀∈C.source; rw [hinv₀]; exact hC⟩,?_⟩
  intro w hw
  let q := L.symm w
  have hq : q.val∈e.source := L.map_target hw.1
  have hval : e q.val=w.val := by
    rw [show q.val=e.symm w.val from
      levelRestriction_symm_apply_val e (g ∘ e) g c (fun _ _ => rfl) (p,0) hp hc w hw.1]
    exact e.right_inv hw.1
  have hdepth : depth w.val=(q.val.2 : ℝ) := by
    rw [← hval]
    exact hd q.val hq
  have hh := hread q hw.2
  exact ⟨hdepth ▸ hh.1,hh.2.trans hdepth.symm⟩
end Transfer

section ActualEnds
variable {P : Type} [TopologicalSpace P]

/-- The target remains the literal complete original level, including ends. -/
abbrev FullLevel (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :=
  {w : CappedCylinder (U : Set P) // g w=c}

theorem actual_mem_bottom_iff (U : Opens P) (w : CappedCylinder (U : Set P)) :
    w∈range (bottom (U : Set P)) ↔ (w.val.2 : ℝ)=0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨w.val.1,Subtype.ext (Prod.ext rfl (Subtype.ext h.symm))⟩

theorem actual_mem_top_iff (U : Opens P) (w : CappedCylinder (U : Set P)) :
    w∈range (top (U : Set P)) ↔ (w.val.2 : ℝ)=1 := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    have ht : w.val.2=1 := Subtype.ext h
    have hp : w.val.1∈U := w.property.resolve_left (by rw [ht]; exact lt_irrefl _)
    exact ⟨⟨w.val.1,hp⟩,Subtype.ext (Prod.ext rfl ht.symm)⟩

theorem actual_mem_ends_iff (U : Opens P) (w : CappedCylinder (U : Set P)) :
    w∈range (bottom (U : Set P)) ∪ range (top (U : Set P)) ↔
      (w.val.2 : ℝ)=0 ∨ (w.val.2 : ℝ)=1 := by
  rw [mem_union,actual_mem_bottom_iff,actual_mem_top_iff]
end ActualEnds

end Poincare4D.ActualRegularMiddleLevelBoundary
