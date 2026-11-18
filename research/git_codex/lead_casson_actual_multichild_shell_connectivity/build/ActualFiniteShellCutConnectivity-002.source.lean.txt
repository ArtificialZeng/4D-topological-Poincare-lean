import ActualUnaryShellPathConnected

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function

/-- A closed obstruction wholly inside the reference set keeps the same
ambient interior when read in the reference subtype. -/
private theorem interior_preimage_of_subset_interior {X : Type*} [TopologicalSpace X] {A K : Set X}
    (h : K ⊆ interior A) :
    interior ((Subtype.val : A → X) ⁻¹' K) = (Subtype.val : A → X) ⁻¹' interior K := by
  let i : A → X := Subtype.val
  apply le_antisymm _ (preimage_interior_subset_interior_preimage continuous_subtype_val)
  intro z hz
  obtain ⟨U,hU,hEq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := i ⁻¹' K))
  have hzK : z.val ∈ K := show z ∈ i ⁻¹' K from interior_subset hz
  have hzU : z.val ∈ U := by
    change z ∈ i ⁻¹' U
    rw [hEq]
    exact hz
  have hSub : U ∩ interior A ⊆ K := by
    intro x hx
    let w : A := ⟨x,interior_subset hx.2⟩
    have hw : w ∈ i ⁻¹' U := hx.1
    rw [hEq] at hw
    exact show w ∈ i ⁻¹' K from interior_subset hw
  exact interior_maximal hSub (hU.inter isOpen_interior) ⟨hzU,h hzK⟩

/-- The first-contact exterior argument on the literal containing subtype.
The entire closed obstacle lies in its ambient interior. -/
theorem isPathConnected_sdiff_interior_of_inside {X : Type*} [TopologicalSpace X] {A K : Set X}
    (hA : IsPathConnected A) (hK : IsClosed K) (hInside : K ⊆ interior A)
    (hInt : (interior K).Nonempty) (hF : IsPathConnected (frontier K)) :
    IsPathConnected (A \ interior K) := by
  let i : A → X := Subtype.val
  let P : Set A := i ⁻¹' K
  have hP : IsClosed P := hK.preimage continuous_subtype_val
  have hPi : interior P = i ⁻¹' interior K := interior_preimage_of_subset_interior hInside
  have hFactor : frontier P = i ⁻¹' frontier K := by
    rw [frontier,hP.closure_eq,hPi,frontier,hK.closure_eq]
    rfl
  have hIntP : (interior P).Nonempty := by
    obtain ⟨x,hx⟩ := hInt
    let y : A := ⟨x,interior_subset (hInside (interior_subset hx))⟩
    refine ⟨y,?_⟩
    rw [hPi]
    exact hx
  have hClosure : closure K ⊆ K := le_of_eq hK.closure_eq
  let rim : frontier K → A := fun x =>
    ⟨x.val,interior_subset (hInside (hClosure x.property.1))⟩
  have hRim : Continuous rim := continuous_subtype_val.subtype_mk _
  have hRimRange : range rim = frontier P := by
    rw [hFactor]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  let : PathConnectedSpace (frontier K) := isPathConnected_iff_pathConnectedSpace.mp hF
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  have hFp : IsPathConnected (frontier P) := by
    rw [← hRimRange]
    exact isPathConnected_range hRim
  have hExt := closedExterior_pathConnected_of_frontier hP hIntP hFp
  have hImage : i '' (interior P)ᶜ = A \ interior K := by
    rw [hPi]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hn⟩
      exact ⟨⟨x,hx⟩,hn,rfl⟩
  rw [← hImage]
  exact hExt.image continuous_subtype_val

/-- Cut out the interiors of a finite disjoint family while leaving all of
their actual frontiers. The induction also covers the empty family. -/
theorem isPathConnected_sdiff_finset_interiors {X ι : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsPathConnected A) (J : Finset ι) (K : ι → Set X)
    (hclosed : ∀ j ∈ J, IsClosed (K j))
    (hinside : ∀ j ∈ J, K j ⊆ interior A)
    (hdisjoint : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (K i) (K j))
    (hnonempty : ∀ j ∈ J, (interior (K j)).Nonempty)
    (hrim : ∀ j ∈ J, IsPathConnected (frontier (K j))) :
    IsPathConnected (A \ ⋃ j ∈ J, interior (K j)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using hA
  | @insert j S hj ih =>
    have hsub : S ⊆ insert j S := Finset.subset_insert j S
    have hjJ : j ∈ insert j S := Finset.mem_insert_self _ _
    let V := A \ ⋃ i ∈ S, interior (K i)
    have hV : IsPathConnected V := ih
      (fun i hi => hclosed i (hsub hi)) (fun i hi => hinside i (hsub hi))
      (fun i hi l hl hne => hdisjoint i (hsub hi) l (hsub hl) hne)
      (fun i hi => hnonempty i (hsub hi)) (fun i hi => hrim i (hsub hi))
    let O := interior A \ ⋃ i ∈ S, K i
    have hOpen : IsOpen O := isOpen_interior.sdiff
      (isClosed_biUnion_finset (fun i hi => hclosed i (hsub hi)))
    have hOV : O ⊆ V := by
      intro x hx
      refine ⟨interior_subset hx.1,?_⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨hiS,hxK⟩ := mem_iUnion.mp hi
      exact hx.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hiS,interior_subset hxK⟩⟩)
    have hKO : K j ⊆ O := by
      intro x hx
      refine ⟨hinside j hjJ hx,?_⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨hiS,hxK⟩ := mem_iUnion.mp hi
      have hne : j ≠ i := fun he => hj (he.symm ▸ hiS)
      exact disjoint_left.mp (hdisjoint j hjJ i (hsub hiS) hne) hx hxK
    have hcut := isPathConnected_sdiff_interior_of_inside hV (hclosed j hjJ)
      (hKO.trans (interior_maximal hOV hOpen)) (hnonempty j hjJ) (hrim j hjJ)
    have he : V \ interior (K j) = A \ ⋃ i ∈ insert j S, interior (K i) := by
      ext x
      simp [V]
      tauto
    rwa [he] at hcut

end Poincare4D.ActualFrontier
