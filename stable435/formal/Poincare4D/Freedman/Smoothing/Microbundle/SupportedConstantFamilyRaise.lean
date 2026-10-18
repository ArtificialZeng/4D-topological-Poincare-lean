import Poincare4D.Freedman.Smoothing.Microbundle.ConstantFamilyRaise

/-! A supported ambient raising stage from a genuine constant-family
equivalence on V × I. The actual local transport is retained on the entire
closed support, and is pasted with identity outside the raising region. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T₀ T : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace T₀] [TopologicalSpace T]

/-- The actual point of the restriction to V × I lying over an ambient point
whose base lies in V. It retains the entire original total-space point. -/
def localFamilyPoint (η : Microbundle E (A × unitInterval) T) (V : Opens A)
    (z : T) (hz : (η.projection z).1 ∈ V) :
    PullbackTotal η (intervalNeighbourhoodInclusion V) :=
  ⟨((⟨(η.projection z).1, hz⟩, (η.projection z).2), z), rfl⟩

private def localFamilyHomeomorph (η : Microbundle E (A × unitInterval) T)
    (V : Opens A) : PullbackTotal η (intervalNeighbourhoodInclusion V) ≃ₜ
      {z : T | (η.projection z).1 ∈ V} := by
  let f : PullbackTotal η (intervalNeighbourhoodInclusion V) →
      {z : T | (η.projection z).1 ∈ V} := fun z ↦ ⟨z.val.2, by
    have hp := congrArg Prod.fst z.property
    change (z.val.1.1 : A) = (η.projection z.val.2).1 at hp
    change (η.projection z.val.2).1 ∈ V
    rw [← hp]
    exact z.val.1.1.property⟩
  let g : {z : T | (η.projection z).1 ∈ V} →
      PullbackTotal η (intervalNeighbourhoodInclusion V) :=
    fun z ↦ localFamilyPoint η V z.val z.property
  have hf : Continuous f := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact ((((continuous_fst.comp η.projection.continuous).comp
      continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp η.projection.continuous).comp continuous_subtype_val)).prodMk
      continuous_subtype_val
  refine { toFun := f
           invFun := g
           continuous_toFun := hf
           continuous_invFun := hg
           right_inv := fun _ ↦ rfl
           left_inv := ?_ }
  intro z
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst z.property).symm
    · exact (congrArg Prod.snd z.property).symm
  · rfl

private theorem exists_localRaise_values
    (η : Microbundle E (A × unitInterval) T) (lam : C(A, unitInterval))
    (V : Opens A) (ξ : Microbundle E V T₀)
    (e : GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V))) :
    let lamV : C(V, unitInterval) := lam.comp ⟨Subtype.val, continuous_subtype_val⟩
    let L := e.intervalRaiseLift lamV
    ∃ (O : Set T) (G : T → T), IsOpen O ∧
      (∀ p : A × unitInterval, p.1 ∈ V → η.sectionMap p ∈ O) ∧
      ContinuousOn G ({z : T | (η.projection z).1 ∈ V} ∩ O) ∧
      (∀ p : A × unitInterval, p.1 ∈ V → G (η.sectionMap p) =
        η.sectionMap (intervalRaise lam p)) ∧
      (∀ z (hz : (η.projection z).1 ∈ V), z ∈ O →
        localFamilyPoint η V z hz ∈ L.source ∧
        G z = (L.toFun (localFamilyPoint η V z hz)).val.2) ∧
      (∀ z, (η.projection z).1 ∈ V → z ∈ O →
        η.projection (G z) = intervalRaise lam (η.projection z)) ∧
      (∀ p : A × unitInterval, p.1 ∈ V →
        InjOn G (O ∩ η.projection ⁻¹' {p})) ∧
      (∀ z, (η.projection z).1 ∈ V → z ∈ O →
        lam (η.projection z).1 ≤ (η.projection z).2 → G z = z) := by
  classical
  dsimp only
  let lamV : C(V, unitInterval) := lam.comp ⟨Subtype.val, continuous_subtype_val⟩
  let L := e.intervalRaiseLift lamV
  let h := localFamilyHomeomorph η V
  have ho : IsOpen (h.symm ⁻¹' L.source) := L.open_source.preimage h.symm.continuous
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp ho
  have hm (z : {z : T | (η.projection z).1 ∈ V}) :
      z.val ∈ O ↔ h.symm z ∈ L.source := by
    change z ∈ Subtype.val ⁻¹' O ↔ z ∈ h.symm ⁻¹' L.source
    rw [hOeq]
  let G : T → T := fun z ↦ if hz : (η.projection z).1 ∈ V then
    (L.toFun (localFamilyPoint η V z hz)).val.2 else z
  have hG (z : T) (hz : (η.projection z).1 ∈ V) :
      G z = (L.toFun (localFamilyPoint η V z hz)).val.2 := by
    simp only [G, dite_eq_left hz]
  have hsec (p : A × unitInterval) (hp : p.1 ∈ V) :
      localFamilyPoint η V (η.sectionMap p)
        (by rw [η.projection_section]; exact hp) =
      (pullback η (intervalNeighbourhoodInclusion V)).sectionMap (⟨p.1, hp⟩, p.2) := by
    apply Subtype.ext
    apply Prod.ext
    · change ((⟨(η.projection (η.sectionMap p)).1, _⟩ : V),
          (η.projection (η.sectionMap p)).2) = (⟨p.1, hp⟩, p.2)
      exact Prod.ext (Subtype.ext (congrArg (fun p : A × unitInterval ↦ p.1) (η.projection_section p)))
        (congrArg (fun p : A × unitInterval ↦ p.2) (η.projection_section p))
    · rfl
  refine ⟨O, G, hO, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply (hm ⟨η.sectionMap p, by
      change (η.projection (η.sectionMap p)).1 ∈ V
      rw [η.projection_section]
      exact hp⟩).mpr
    change localFamilyPoint η V (η.sectionMap p) _ ∈ L.source
    rw [hsec p hp]
    exact L.section_mem_source _
  · rw [continuousOn_iff_continuous_domRestrict]
    let S : Set T := {z | (η.projection z).1 ∈ V} ∩ O
    let j : S → PullbackTotal η (intervalNeighbourhoodInclusion V) :=
      fun z ↦ h.symm ⟨z.val, z.property.1⟩
    have hj : Continuous j := h.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hjs (z : S) : j z ∈ L.source := (hm ⟨z.val, z.property.1⟩).mp z.property.2
    have hc := (continuous_snd.comp continuous_subtype_val).comp
      (L.continuousOn_toFun.domRestrict.comp (hj.subtype_mk hjs))
    exact hc.congr (fun z ↦ (hG z.val z.property.1).symm)
  · intro p hp
    rw [hG _ (by rw [η.projection_section]; exact hp), hsec p hp]
    exact congrArg (fun z : PullbackTotal η (intervalNeighbourhoodInclusion V) ↦ z.val.2)
      (L.map_section (⟨p.1, hp⟩, p.2))
  · intro z hz hOz
    exact ⟨(hm ⟨z, hz⟩).mp hOz, hG z hz⟩
  · intro z hz hOz
    rw [hG z hz]
    have hp := L.projection_eq (localFamilyPoint η V z hz) ((hm ⟨z, hz⟩).mp hOz)
    exact (L.toFun (localFamilyPoint η V z hz)).property.symm.trans
      (congrArg (intervalNeighbourhoodInclusion V) hp)
  · intro p hp z hz w hw heq
    have hVz : (η.projection z).1 ∈ V := (congrArg Prod.fst hz.2) ▸ hp
    have hVw : (η.projection w).1 ∈ V := (congrArg Prod.fst hw.2) ▸ hp
    let Z := localFamilyPoint η V z hVz
    let W := localFamilyPoint η V w hVw
    have hZ : Z ∈ L.source := (hm ⟨z, hVz⟩).mp hz.1
    have hW : W ∈ L.source := (hm ⟨w, hVw⟩).mp hw.1
    have hZp : (pullback η (intervalNeighbourhoodInclusion V)).projection Z =
        (⟨p.1, hp⟩, p.2) := by
      change ((⟨(η.projection z).1, hVz⟩ : V), (η.projection z).2) = (⟨p.1, hp⟩, p.2)
      have hz2 : η.projection z = p := hz.2
      exact Prod.ext (Subtype.ext (congrArg (fun p : A × unitInterval ↦ p.1) hz2)) (congrArg (fun p : A × unitInterval ↦ p.2) hz2)
    have hWp : (pullback η (intervalNeighbourhoodInclusion V)).projection W =
        (⟨p.1, hp⟩, p.2) := by
      change ((⟨(η.projection w).1, hVw⟩ : V), (η.projection w).2) = (⟨p.1, hp⟩, p.2)
      have hw2 : η.projection w = p := hw.2
      exact Prod.ext (Subtype.ext (congrArg (fun p : A × unitInterval ↦ p.1) hw2)) (congrArg (fun p : A × unitInterval ↦ p.2) hw2)
    have he : L.toFun Z = L.toFun W := by
      apply Subtype.ext
      apply Prod.ext
      · exact (L.projection_eq Z hZ).trans
          ((congrArg (intervalRaise lamV) (hZp.trans hWp.symm)).trans
            (L.projection_eq W hW).symm)
      · exact (hG z hVz).symm.trans (heq.trans (hG w hVw))
    exact congrArg (fun z : PullbackTotal η (intervalNeighbourhoodInclusion V) ↦ z.val.2)
      (L.fibre_injective (⟨p.1, hp⟩, p.2) ⟨hZ, hZp⟩ ⟨hW, hWp⟩ he)
  · intro z hz hOz ht
    rw [hG z hz]
    exact congrArg (fun z : PullbackTotal η (intervalNeighbourhoodInclusion V) ↦ z.val.2)
      (e.intervalRaiseLift_eq_self lamV ((hm ⟨z, hz⟩).mp hOz) ht)

/-- Ambient supported transport from a possibly nontrivial constant reference
family on V. The full closed-support formula retains actual local domains;
the remaining closed region is glued with the identity. -/
theorem exists_supported_constantFamily_raise
    (η : Microbundle E (A × unitInterval) T) (lam : C(A, unitInterval))
    (V : Opens A) (hsupp : tsupport (fun a ↦ (lam a : ℝ)) ⊆ V)
    (ξ : Microbundle E V T₀)
    (e : GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V))) :
    let lamV : C(V, unitInterval) := lam.comp ⟨Subtype.val, continuous_subtype_val⟩
    ∃ R : BundleMapRepresentative η η (intervalRaise lam),
      (∀ z ∈ R.source, lam (η.projection z).1 ≤ (η.projection z).2 → R.toFun z = z) ∧
      ∀ z ∈ R.source, ∀ hz : (η.projection z).1 ∈ tsupport (fun a ↦ (lam a : ℝ)),
        localFamilyPoint η V z (hsupp hz) ∈ (e.intervalRaiseLift lamV).source ∧
        R.toFun z = ((e.intervalRaiseLift lamV).toFun
          (localFamilyPoint η V z (hsupp hz))).val.2 := by
  classical
  dsimp only
  let lamV : C(V, unitInterval) := lam.comp ⟨Subtype.val, continuous_subtype_val⟩
  let C0 : Set (A × unitInterval) := {p | lam p.1 ≤ p.2}
  let C1 : Set (A × unitInterval) := Prod.fst ⁻¹' tsupport (fun a ↦ (lam a : ℝ))
  have hC0 : IsClosed C0 := isClosed_le (lam.continuous.comp continuous_fst) continuous_snd
  have hC1 : IsClosed C1 := isClosed_closure.preimage continuous_fst
  have hcover : C0 ∪ C1 = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    by_cases hp : p.1 ∈ tsupport (fun a ↦ (lam a : ℝ))
    · exact Or.inr hp
    · left
      have hz : lam p.1 = 0 := Subtype.ext
        (image_eq_zero_of_notMem_tsupport (f := fun a ↦ (lam a : ℝ)) hp)
      change lam p.1 ≤ p.2
      rw [hz]
      exact unitInterval.nonneg _
  obtain ⟨O, G, hO, hs, hG, hGs, hGval, hGp, hGi, hGfix⟩ :=
    exists_localRaise_values η lam V ξ e
  let C : Bool → Set (A × unitInterval) := fun i ↦ cond i C1 C0
  let P : Bool → Set T := fun i ↦ cond i O univ
  let F : Bool → T → T := fun i ↦ cond i G id
  have hC : ∀ i, IsClosed (C i) := by intro i; cases i; exact hC0; exact hC1
  have hcov : ⋃ i, C i = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    have hp : p ∈ C0 ∪ C1 := by rw [hcover]; exact mem_univ _
    rcases hp with hp | hp
    · exact mem_iUnion.mpr ⟨false, hp⟩
    · exact mem_iUnion.mpr ⟨true, hp⟩
  have hP : ∀ i, IsOpen (P i) := by intro i; cases i; exact isOpen_univ; exact hO
  have hsP : ∀ i p, p ∈ C i → η.sectionMap p ∈ P i := by
    intro i p hp
    cases i
    · exact mem_univ _
    · exact hs p (hsupp hp)
  have hc : ∀ i, ContinuousOn (F i) (η.projection ⁻¹' C i ∩ P i) := by
    intro i
    cases i
    · exact continuous_id.continuousOn
    · exact hG.mono (fun _ hz ↦ ⟨hsupp hz.1, hz.2⟩)
  have hsec : ∀ i p, p ∈ C i → F i (η.sectionMap p) =
      η.sectionMap (intervalRaise lam p) := by
    intro i p hp
    cases i
    · change η.sectionMap p = η.sectionMap (intervalRaise lam p)
      have he : intervalRaise lam p = p :=
        Prod.ext rfl (max_eq_left hp)
      rw [he]
    · exact hGs p (hsupp hp)
  have hproj : ∀ i z, η.projection z ∈ C i → z ∈ P i →
      η.projection (F i z) = intervalRaise lam (η.projection z) := by
    intro i z hz hPz
    cases i
    · change η.projection z =
        ((η.projection z).1, max (η.projection z).2 (lam (η.projection z).1))
      apply Prod.ext
      · rfl
      · exact (max_eq_left hz).symm
    · exact hGp z (hsupp hz) hPz
  have hi : ∀ i p, p ∈ C i → InjOn (F i) (P i ∩ η.projection ⁻¹' {p}) := by
    intro i p hp
    cases i
    · exact Function.injective_id.injOn
    · exact hGi p (hsupp hp)
  have heq : ∀ i j z, η.projection z ∈ C i → η.projection z ∈ C j →
      z ∈ P i → z ∈ P j → z ∈ (univ : Set T) → F i z = F j z := by
    intro i j z hzi hzj hPi hPj _
    cases i <;> cases j
    · rfl
    · exact (hGfix z (hsupp hzj) hPj hzi).symm
    · exact hGfix z (hsupp hzi) hPi hzj
    · rfl
  obtain ⟨R, hR⟩ := BundleMapRepresentative.exists_pasting η η (intervalRaise lam)
    C hC (locallyFinite_of_finite C) hcov P hP hsP (fun _ _ ↦ univ)
    (fun _ _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ mem_univ _) F hc hsec hproj hi heq
  obtain ⟨U, hU, hsU, hUP, _⟩ := MicrobundleHomotopy.exists_common_section_neighborhood
    η.projection η.sectionMap η.projection.continuous η.projection_section C hC
    (locallyFinite_of_finite C) P hP hsP (fun _ _ ↦ univ)
    (fun _ _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ mem_univ _)
  let R' := R.restrict (R.source ∩ U) (R.open_source.inter hU) inter_subset_left
    (fun p ↦ ⟨R.section_mem_source p, hsU p⟩)
  refine ⟨R', ?_, ?_⟩
  · intro z hz ht
    exact hR false z hz.1 ht
  · intro z hz ht
    have hOz : z ∈ O := hUP true z hz.2 ht
    exact ⟨(hGval z (hsupp ht) hOz).1,
      (hR true z hz.1 ht).trans (hGval z (hsupp ht) hOz).2⟩

end PunctureSmoothing.Microbundle
