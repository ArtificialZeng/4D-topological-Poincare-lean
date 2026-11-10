import StarLikeSubtypeTarget

/-!
# Star-like charts in subspaces and under homeomorphisms (proof)

Proof of the frozen `starLikeSubtypeTarget`: the chart is restricted to the open set `U` and read on the subspace
(`starLikeChart_subtype`), respectively precomposed with the inverse homeomorphism (`starLikeChart_image`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.StarLikeSubtype

open Set Topology
open Poincare4D.BingShrinking (StarLikeChart Cone)

/-- A star-like chart of `T ⊆ U ⊆ K`, `U` open, gives a star-like chart in the subspace `↥K`. -/
theorem starLikeChart_subtype {X : Type} [TopologicalSpace X] {T U K : Set X} (hU : IsOpen U) (hTU : T ⊆ U)
    (hUK : U ⊆ K) (hT : T.Nonempty) (c : StarLikeChart T) :
    Nonempty (StarLikeChart (Subtype.val ⁻¹' T : Set ↥K)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hT
  let d : ↥K := ⟨x₀, hUK (hTU hx₀)⟩
  let k' : PartialHomeomorph ↥K (Cone c.Z) :=
    { toFun := fun x => c.k x.1
      invFun := fun w => if h : c.k.symm w ∈ K then ⟨c.k.symm w, h⟩ else d
      source := Subtype.val ⁻¹' (c.k.source ∩ U)
      target := c.k.target ∩ c.k.symm ⁻¹' U
      map_source' := fun x hx => ⟨c.k.map_source hx.1, by
        show c.k.symm (c.k x.1) ∈ U
        rw [c.k.left_inv hx.1]
        exact hx.2⟩
      map_target' := fun w hw => by
        have hK : c.k.symm w ∈ K := hUK hw.2
        show (if h : c.k.symm w ∈ K then (⟨c.k.symm w, h⟩ : ↥K) else d).1 ∈ c.k.source ∩ U
        simp only [hK, ↓reduceDIte]
        exact ⟨c.k.map_target hw.1, hw.2⟩
      left_inv' := fun x hx => by
        have e := c.k.left_inv hx.1
        have hK : c.k.symm (c.k x.1) ∈ K := by
          rw [e]
          exact x.2
        show (if h : c.k.symm (c.k x.1) ∈ K then (⟨c.k.symm (c.k x.1), h⟩ : ↥K) else d) = x
        simp only [hK, ↓reduceDIte]
        exact Subtype.ext e
      right_inv' := fun w hw => by
        have hK : c.k.symm w ∈ K := hUK hw.2
        show c.k (if h : c.k.symm w ∈ K then (⟨c.k.symm w, h⟩ : ↥K) else d).1 = w
        simp only [hK, ↓reduceDIte]
        exact c.k.right_inv hw.1
      continuousOn_toFun := c.k.continuousOn.comp continuous_subtype_val.continuousOn (fun x hx => hx.1)
      continuousOn_invFun := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        refine (c.k.continuousOn_symm.mono inter_subset_left).congr ?_
        intro w hw
        have hK : c.k.symm w ∈ K := hUK hw.2
        show (if h : c.k.symm w ∈ K then (⟨c.k.symm w, h⟩ : ↥K) else d).1 = c.k.symm w
        simp only [hK, ↓reduceDIte] }
  refine ⟨{ Z := c.Z
            k := k'
            isOpen_source := (c.isOpen_source.inter hU).preimage continuous_subtype_val
            isOpen_target := c.k.continuousOn_symm.isOpen_inter_preimage c.isOpen_target hU
            q := c.q
            usc_q := c.usc_q
            nonneg_q := c.nonneg_q
            subset_source := ?_
            image_eq := ?_ }⟩
  · intro x hx
    exact ⟨c.subset_source hx, hTU hx⟩
  · rw [← c.image_eq]
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hUK (hTU hx)⟩, hx, rfl⟩

/-- The image of a star-like charted set under a homeomorphism has a star-like chart. -/
theorem starLikeChart_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {T : Set X}
    (c : StarLikeChart T) : Nonempty (StarLikeChart (e '' T)) := by
  let k' : PartialHomeomorph Y (Cone c.Z) :=
    { toFun := fun y => c.k (e.symm y)
      invFun := fun w => e (c.k.symm w)
      source := e.symm ⁻¹' c.k.source
      target := c.k.target
      map_source' := fun y hy => c.k.map_source hy
      map_target' := fun w hw => by
        show e.symm (e (c.k.symm w)) ∈ c.k.source
        rw [e.symm_apply_apply]
        exact c.k.map_target hw
      left_inv' := fun y hy => by
        show e (c.k.symm (c.k (e.symm y))) = y
        rw [c.k.left_inv hy, e.apply_symm_apply]
      right_inv' := fun w hw => by
        show c.k (e.symm (e (c.k.symm w))) = w
        rw [e.symm_apply_apply, c.k.right_inv hw]
      continuousOn_toFun := c.k.continuousOn.comp e.symm.continuous.continuousOn (fun y hy => hy)
      continuousOn_invFun := e.continuous.comp_continuousOn c.k.continuousOn_symm }
  refine ⟨{ Z := c.Z
            k := k'
            isOpen_source := c.isOpen_source.preimage e.symm.continuous
            isOpen_target := c.isOpen_target
            q := c.q
            usc_q := c.usc_q
            nonneg_q := c.nonneg_q
            subset_source := ?_
            image_eq := ?_ }⟩
  · rintro _ ⟨x, hx, rfl⟩
    show e.symm (e x) ∈ c.k.source
    rw [e.symm_apply_apply]
    exact c.subset_source hx
  · rw [← c.image_eq]
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      show c.k x = c.k (e.symm (e x))
      rw [e.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      show c.k (e.symm (e x)) = c.k x
      rw [e.symm_apply_apply]

/-- **Star-like charts in subspaces and under homeomorphisms.** -/
theorem starLikeSubtype_holds : starLikeSubtypeTarget :=
  ⟨fun hU hTU hUK hT ⟨c⟩ => starLikeChart_subtype hU hTU hUK hT c, fun e _ ⟨c⟩ => starLikeChart_image e c⟩

end Poincare4D.StarLikeSubtype
