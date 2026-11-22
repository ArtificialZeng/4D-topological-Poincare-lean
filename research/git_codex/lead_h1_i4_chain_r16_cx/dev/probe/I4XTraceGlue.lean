import I4XCollar

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.H1.Handle.I4X
open DifferentialGeometry.Topology

variable {Z : Type} [TopologicalSpace Z]

/-- Glue a trace retraction to the side. The first homotopy carries the side
buffer into the trace. The cutoff lets the second homotopy agree across the seam. -/
theorem trace_union_homotopyEquiv
    {K D S C : Set Z} (hK : IsClosed K) (hD : IsClosed D) (hCK : C ⊆ K)
    (H : C(unitInterval × Z, Z)) (h0 : ∀ x, H (0, x) = x)
    (hfix : ∀ t, EqOn (fun x => H (t, x)) id K)
    (hside : ∀ t, MapsTo (fun x => H (t, x)) S S)
    (hD1 : MapsTo (fun x => H (1, x)) D K)
    (cutoff : C(Z, unitInterval)) (hcutK : EqOn cutoff 1 K)
    (hcut0 : EqOn cutoff 0 (interior (K ∪ D))ᶜ)
    (F : C(unitInterval × K, Z)) (hF0 : ∀ x : K, F (0, x) = x)
    (hFK : ∀ t (x : K), F (t, x) ∈ K) (hF1 : ∀ x : K, F (1, x) ∈ C)
    (hFC : ∀ t (x : K), x.val ∈ C → F (t, x) = x)
    (hFS : ∀ t (x : K), x.val ∈ S → F (t, x) ∈ S) :
    isHomotopyEquivInclusion (S ∪ C) (S ∪ K) := by
  classical
  let E : Set (unitInterval × Z) := Prod.snd ⁻¹' (K ∪ D)
  let L : Set (unitInterval × Z) := Prod.snd ⁻¹' (interior (K ∪ D))ᶜ
  let ψ : C(Z, Z) :=
    ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hfix_eq (t : unitInterval) (x : Z) (hx : x ∈ K) : H (t, x) = x := hfix t hx
  have hψK : MapsTo ψ (K ∪ D) K := by
    rintro x (hx | hx)
    · change H (1, x) ∈ K
      rw [hfix_eq 1 x hx]
      exact hx
    · exact hD1 hx
  let lift : C(E, K) :=
    ⟨fun p => ⟨ψ p.val.2, hψK p.property⟩,
      (ψ.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let τ (p : unitInterval × Z) : unitInterval := p.1 * cutoff p.2
  have hτ : Continuous τ := continuous_fst.mul (cutoff.continuous.comp continuous_snd)
  let g (p : unitInterval × Z) :=
    if hp : p ∈ E then F (τ p, lift ⟨p, hp⟩) else ψ p.2
  have hgEq (p : E) : g p = F (τ p, lift p) := dite_eq_left p.property
  have hτ0 (p : unitInterval × Z) (hp : p ∈ L) : τ p = 0 := by
    change p.1 * cutoff p.2 = 0
    have hc : cutoff p.2 = 0 := hcut0 hp
    rw [hc, mul_zero]
  have hEL : E ∪ L = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    by_cases hp : p.2 ∈ interior (K ∪ D)
    · exact Or.inl (show p.2 ∈ K ∪ D from interior_subset hp)
    · exact Or.inr hp
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    rw [← hEL]
    apply ContinuousOn.union_of_isClosed _ _
      ((hK.union hD).preimage continuous_snd) (isOpen_interior.isClosed_compl.preimage continuous_snd)
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun p : E => g p)
      simp only [hgEq]
      exact F.continuous.comp ((hτ.comp continuous_subtype_val).prodMk lift.continuous)
    · apply (ψ.continuous.comp continuous_snd).continuousOn.congr
      intro p hp
      by_cases he : p ∈ E
      · change g p = ψ p.2
        rw [hgEq ⟨p, he⟩, hτ0 p hp]
        exact hF0 (lift ⟨p, he⟩)
      · exact dite_eq_right he
  let G : C(unitInterval × Z, Z) := ⟨g, hg⟩
  let χ : C(Z, Z) :=
    ⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hG0 (x : Z) : G (0, x) = ψ x := by
    change g (0, x) = ψ x
    by_cases he : (0, x) ∈ E
    · rw [hgEq ⟨(0, x), he⟩]
      have ht : τ (0, x) = 0 := by simp [τ]
      rw [ht]
      exact hF0 (lift ⟨(0, x), he⟩)
    · exact dite_eq_right he
  let Hstep : (ContinuousMap.id Z).Homotopy ψ :=
    { toContinuousMap := H
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  let Gstep : ψ.Homotopy χ :=
    { toContinuousMap := G
      map_zero_left := hG0
      map_one_left := fun _ => rfl }
  have hHS (t : unitInterval) : MapsTo (fun x => H (t, x)) S S := hside t
  have hGS (t : unitInterval) : MapsTo (fun x => G (t, x)) S S := by
    intro x hx
    by_cases he : (t, x) ∈ E
    · change g (t, x) ∈ S
      rw [hgEq ⟨(t, x), he⟩]
      exact hFS _ _ (hside 1 hx)
    · change g (t, x) ∈ S
      dsimp only [g]
      rw [dite_eq_right he]
      exact hside 1 hx
  have hGC (t : unitInterval) : MapsTo (fun x => G (t, x)) C C := by
    intro x hx
    have he : (t, x) ∈ E := Or.inl (hCK hx)
    have hp : ψ x = x := hfix 1 (hCK hx)
    have hmem : (lift ⟨(t, x), he⟩).val ∈ C := by change ψ x ∈ C; rwa [hp]
    change g (t, x) ∈ C
    rw [hgEq ⟨(t, x), he⟩, hFC _ _ hmem]
    exact hmem
  have hGK (t : unitInterval) : MapsTo (fun x => G (t, x)) K K := by
    intro x hx
    have he : (t, x) ∈ E := Or.inl hx
    change g (t, x) ∈ K
    rw [hgEq ⟨(t, x), he⟩]
    exact hFK _ _
  have hG1K : MapsTo (fun x => G (1, x)) K C := by
    intro x hx
    have he : (1, x) ∈ E := Or.inl hx
    have ht : τ (1, x) = 1 := by
      change 1 * cutoff x = 1
      simpa only [one_mul] using (show cutoff x = 1 from hcutK hx)
    change g (1, x) ∈ C
    rw [hgEq ⟨(1, x), he⟩, ht]
    exact hF1 _
  have hHC (t : unitInterval) : MapsTo (fun x => H (t, x)) C C := by
    intro x hx
    change H (t, x) ∈ C
    rwa [hfix_eq t x (hCK hx)]
  have hHK (t : unitInterval) : MapsTo (fun x => H (t, x)) K K := by
    intro x hx
    change H (t, x) ∈ K
    rwa [hfix_eq t x hx]
  let J := Hstep.trans Gstep
  have hJ1 (x : Z) : J (1, x) = χ x := J.map_one_left x
  refine homotopyEquiv_inclusion_of_push (union_subset_union_right S hCK) J.toContinuousMap
    J.map_zero_left ?_ ?_ ?_
  · rintro t x (hx | hx)
    · change J (t, x) ∈ S ∪ C
      rw [ContinuousMap.Homotopy.trans_apply]
      split
      · exact Or.inl (hHS _ hx)
      · exact Or.inl (hGS _ hx)
    · change J (t, x) ∈ S ∪ C
      rw [ContinuousMap.Homotopy.trans_apply]
      split
      · exact Or.inr (hHC _ hx)
      · exact Or.inr (hGC _ hx)
  · rintro t x (hx | hx)
    · change J (t, x) ∈ S ∪ K
      rw [ContinuousMap.Homotopy.trans_apply]
      split
      · exact Or.inl (hHS _ hx)
      · exact Or.inl (hGS _ hx)
    · change J (t, x) ∈ S ∪ K
      rw [ContinuousMap.Homotopy.trans_apply]
      split
      · exact Or.inr (hHK _ hx)
      · exact Or.inr (hGK _ hx)
  · rintro x (hx | hx)
    · change J (1, x) ∈ S ∪ C
      rw [hJ1]
      exact Or.inl (hGS 1 hx)
    · change J (1, x) ∈ S ∪ C
      rw [hJ1]
      exact Or.inr (hG1K hx)

end Poincare4D.H1.Handle.I4X
