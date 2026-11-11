import ScalarLayers
import StarLikeSubtype
import Mathlib.Topology.LocalAtTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D (LargeFiberValues)
open Poincare4D.BingShrinking

/-- Remove a redundant inner subtype while retaining the topology and metric. -/
def nestedHomeo {X : Type} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) :
    ↥(Subtype.val ⁻¹' B : Set ↥A) ≃ₜ ↥B where
  toFun x := ⟨x.1.1,x.2⟩
  invFun y := ⟨⟨y,h y.2⟩,y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem restricted_nontrivial {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : X → Y) (S : Set Y) {y : ↥S}
    (h : ((S.restrictPreimage q) ⁻¹' {y}).Nontrivial) : (q ⁻¹' {(y : Y)}).Nontrivial := by
  obtain ⟨x,hx,z,hz,hxz⟩ := h
  exact ⟨x,congrArg Subtype.val hx,z,congrArg Subtype.val hz,fun he => hxz (Subtype.ext he)⟩

theorem compact_layer_approx {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (q : X → Y) (hc : Continuous q)
    (hs : Function.Surjective q)
    (hn : ∀ δ : ℝ, 0 < δ → (LargeFiberValues q δ).Finite)
    (hst : ∀ y, (q ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (q ⁻¹' {y})))
    (S W : Set Y) (hS : IsClosed S) (hW : IsClosed W)
    (inner : ∀ y ∈ S, (q ⁻¹' {y}).Nontrivial → y ∈ interior S)
    (avoidW : ∀ y ∈ W, ¬ (q ⁻¹' {y}).Nontrivial)
    (A : Set X) (hA : IsClosed A)
    (avoidA : ∀ y, (q ⁻¹' {y}).Nontrivial → Disjoint (q ⁻¹' {y}) A) :
    NearHomeomorphismRel (S.restrictPreimage q) (Subtype.val ⁻¹' (A ∪ q ⁻¹' W)) := by
  letI : CompactSpace ↥(q ⁻¹' S) := isCompact_iff_compactSpace.1 (hS.preimage hc).isCompact
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS.isCompact
  apply nearHomeomorphismRel_of_countableNull_of_starLike (S.restrictPreimage q)
    hc.restrictPreimage (hs.restrictPreimage S)
  · intro δ hδ
    have hf : (Subtype.val ⁻¹' LargeFiberValues q δ : Set ↥S).Finite :=
      (hn δ hδ).preimage Subtype.val_injective.injOn
    apply hf.subset
    rintro y ⟨x,z,hx,hz,hd⟩
    exact ⟨x,z,congrArg Subtype.val hx,congrArg Subtype.val hz,hd⟩
  · intro y hy
    have hnt := restricted_nontrivial q S hy
    have hin := inner y y.2 hnt
    have hh : Nonempty (StarLikeChart (Subtype.val ⁻¹' (q ⁻¹' {(y : Y)}) : Set ↥(q ⁻¹' S))) :=
      Poincare4D.StarLikeSubtype.starLikeSubtype_holds.1
        (isOpen_interior.preimage hc)
        (fun x hx => by change q x ∈ interior S; exact hx ▸ hin)
        (fun (x : X) (hx : q x ∈ interior S) => (interior_subset hx : q x ∈ S)) hnt.nonempty (hst _ hnt)
    have heq : (Subtype.val ⁻¹' (q ⁻¹' {(y : Y)}) : Set ↥(q ⁻¹' S)) =
        (S.restrictPreimage q) ⁻¹' {y} := by
      ext x
      change q x = (y : Y) ↔ S.restrictPreimage q x = y
      exact ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩
    rwa [← heq]
  · exact (hA.union (hW.preimage hc)).preimage continuous_subtype_val
  · intro y hy
    rw [Set.disjoint_left]
    intro x hx hxA
    have hnt := restricted_nontrivial q S hy
    have hxq : q x = (y : Y) := congrArg Subtype.val hx
    rcases hxA with ha | hw
    · exact Set.disjoint_left.1 (avoidA _ hnt) hxq ha
    · exact avoidW y (hxq ▸ hw) hnt
end Poincare4D.AnnularLayers
