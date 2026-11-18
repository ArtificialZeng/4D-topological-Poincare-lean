import ActualPrototypeSupportedCollapse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier

open Set Topology Function
open scoped Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDepthDesign (stdPath interiorP isOpen_image_interiorP stdPath_interior)
open ActualDesignDatum (exists_supported_prototype_collapse childChart_interior zeroTubeParam)

private theorem selectedHost_interior_parameters (T : LevelTree) (n : ℕ)
    (v : Vertex T n) (k : Fin (T.kinkCount n v)) :
    selectedHostPlacement T n v k '' interiorP ⊆
      interior (range (selectedHostPlacement T n v k)) := by
  exact interior_maximal (image_subset_range _ _)
    (isOpen_image_interiorP (continuous_selectedHostPlacement T n v k)
      (injective_selectedHostPlacement T n v k) (fun p _ =>
        stdPath_interior T n v _ (childChart_interior (T.sign n v) k p)))

/-- Transport the prototype collapse through the actual signed host.
The ambient map keeps the complement of the given neighborhood fixed,
and the entire original selected child has a single literal output. -/
theorem exists_supported_portChild_collapse (T : LevelTree) (n : ℕ)
    (v : Vertex T n) (k : Fin (T.kinkCount n v)) {U : Set Parameters}
    (hU : IsOpen U) (hchild : portChildTube T n v k ⊆ U) :
    ∃ (R : C(Parameters,Parameters)) (K : Set Parameters),
      IsCompact K ∧ K ⊆ U ∩ interior (range (selectedHostPlacement T n v k)) ∧
      portChildTube T n v k ⊆ K ∧
      EqOn R (fun _ => selectedHostPlacement T n v k (zeroTubeParam 0))
        (portChildTube T n v k) ∧
      EqOn R id Kᶜ ∧
      ∀ x, R x ≠ x → R x ∈ interior (range (stdPath T n v)) := by
  let H := selectedHostPlacement T n v k
  let A := range H
  let e : Parameters ≃ₜ A := selectedHostCoordinates T n v k
  have Hc : Continuous H := continuous_selectedHostPlacement T n v k
  have hA : IsClosed A := (isCompact_range Hc).isClosed
  let V := H ⁻¹' U
  have hV : IsOpen V := hU.preimage Hc
  let s := xor (T.sign n v k) true
  have hsub : range (signedTubeParam₀ s) ⊆ V := by
    intro q hq
    apply hchild
    rw [portChildTube_eq_placement_image]
    exact mem_image_of_mem H hq
  obtain ⟨f,K,hK,hKV,hSK,hcore,hout,_,_⟩ := exists_supported_prototype_collapse s hV hsub
  let J := H '' K
  have hJi : J ⊆ interior A :=
    (image_mono (fun _ hp => (hKV hp).2)).trans (selectedHost_interior_parameters T n v k)
  have hJU : J ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hKV hp).1
  let g : A → Parameters := H ∘ f ∘ e.symm
  have hgc : Continuous g := Hc.comp (f.continuous.comp e.symm.continuous)
  have hge (a : A) (ha : a.val ∉ J) : g a = a.val := by
    have hn : e.symm a ∉ K := by
      intro hk
      exact ha ⟨e.symm a,hk,congrArg Subtype.val (e.apply_symm_apply a)⟩
    change H (f (e.symm a)) = a.val
    rw [hout hn]
    exact congrArg Subtype.val (e.apply_symm_apply a)
  let F (x : Parameters) := if hx : x ∈ A then g ⟨x,hx⟩ else x
  have hFcA : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : A => F x.val)
    apply hgc.congr
    intro x
    change g x = (if hx : x.val ∈ A then g ⟨x.val,hx⟩ else x.val)
    rw [dite_eq_left x.property]
  have hFcOut : ContinuousOn F (interior A)ᶜ := by
    apply continuous_id.continuousOn.congr
    intro x hx
    by_cases h : x ∈ A
    · exact (dite_eq_left h).trans (hge ⟨x,h⟩ fun hJ => hx (hJi hJ))
    · exact dite_eq_right h
  have hFc : Continuous F := by
    rw [← continuousOn_univ]
    have he : A ∪ (interior A)ᶜ = univ := by
      ext x
      by_cases hx : x ∈ interior A
      · simp [interior_subset hx,mem_univ]
      · simp [hx]
    rw [← he]
    exact hFcA.union_of_isClosed hFcOut hA isOpen_interior.isClosed_compl
  refine ⟨⟨F,hFc⟩,J,hK.image Hc,fun _ hx => ⟨hJU hx,hJi hx⟩,?_,?_,?_,?_⟩
  · rw [portChildTube_eq_placement_image]
    exact image_mono hSK
  · intro x hx
    rw [portChildTube_eq_placement_image] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    have he : (⟨H p,mem_range_self p⟩ : A) = e p := rfl
    change (if hx : H p ∈ A then g ⟨H p,hx⟩ else H p) = H (zeroTubeParam 0)
    rw [dite_eq_left (mem_range_self p),he]
    change H (f (e.symm (e p))) = _
    rw [e.symm_apply_apply,hcore hp]
  · intro x hx
    change F x = x
    by_cases h : x ∈ A
    · exact (dite_eq_left h).trans (hge ⟨x,h⟩ hx)
    · exact dite_eq_right h
  · intro x hx
    have ha : x ∈ A := by
      by_contra h
      exact hx (dite_eq_right h)
    change F x ∈ interior (range (stdPath T n v))
    change (if hh : x ∈ A then g ⟨x,hh⟩ else x) ∈ _
    rw [dite_eq_left ha]
    exact selectedHostPlacement_into_parentInterior T n v k (f (e.symm ⟨x,ha⟩))

end Poincare4D.ActualFrontier
