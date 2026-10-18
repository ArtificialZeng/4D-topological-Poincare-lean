import RelativeBing

/-!
# Localization: from a compact saturated piece to the whole space

Freedman's shrinking arguments in §7–§8 (Theorem 7.4 Addenda, Lemma 8.1, Step 1 of §8) take place in
noncompact spaces (`Y = D² × S¹ × (0,1)`), while the shrinking theorems of this library are stated for
compact metric spaces (`BingShrinking`, `RelativeBing`, `DefiningSequence`). The gap is closed by the
usual localization: if all nondegenerate fibres of the quotient map `π : X → Y` lie in a compact
saturated set `K` (`SupportedIn π K`), then an approximation of `π` on `K` by a homeomorphism
`K → π '' K` agreeing with `π` on the frontier of `K` extends by `π` itself to a homeomorphism `X → Y`
(`glue_homeomorph`). Hence relative near-homeomorphism of the compact piece, relative to its frontier,
gives (uniform) near-homeomorphism of `π` on all of `X` (`nearHomeomorphism_of_supportedIn`,
`nearHomeomorphism_of_nearHomeomorphismRel_subtype`). The only global hypothesis is that `π` is a
closed map, which holds for proper maps (`IsProperMap.isClosedMap`). Codex's review of CL-003-RELNULL-2
lists this "compact-to-global extension" among the open obligations for Lemma 8.1; this file supplies it
in the form needed there, where `K` is a compact sub-slab containing the subdecomposition `S`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Topology Function

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The decomposition into fibres of `π` is supported in the compact set `K`: `K` is saturated and all
fibres off `K` are points. -/
structure SupportedIn (π : X → Y) (K : Set X) : Prop where
  isCompact : IsCompact K
  saturated : ∀ x ∈ K, π ⁻¹' {π x} ⊆ K
  singleton_of_notMem : ∀ x, x ∉ K → ∀ x', π x' = π x → x' = x

omit [MetricSpace Y] in
theorem SupportedIn.notMem_image {π : X → Y} {K : Set X} (hK : SupportedIn π K) {x : X} (hx : x ∉ K) :
    π x ∉ π '' K := by
  rintro ⟨k, hk, hkx⟩
  exact hx (hK.saturated k hk (by simpa using hkx.symm))

/-- **Gluing.** If `h` is continuous and injective on `K` with `h '' K = π '' K` and agrees with `π` on
the frontier of `K`, then `h` on `K` and `π` off `K` define a homeomorphism `X ≃ₜ Y`. -/
theorem glue_homeomorph (π : X → Y) (hπ : Continuous π) (hsurj : Surjective π) (hclosed : IsClosedMap π)
    {K : Set X} (hK : SupportedIn π K) (h : X → Y) (hcont : ContinuousOn h K) (hinj : InjOn h K)
    (himg : h '' K = π '' K) (hfr : ∀ x ∈ frontier K, h x = π x) :
    ∃ e : X ≃ₜ Y, (∀ x ∈ K, e x = h x) ∧ ∀ x, x ∉ K → e x = π x := by
  classical
  have hKc : IsClosed K := hK.isCompact.isClosed
  set H : X → Y := K.piecewise h π with hHdef
  have hHK : ∀ x ∈ K, H x = h x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hHc : ∀ x, x ∉ K → H x = π x := fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hcontH : Continuous H := by
    rw [← continuousOn_univ]
    refine ContinuousOn.piecewise (fun a ha => hfr a ha.2) ?_ ?_
    · rwa [univ_inter, hKc.closure_eq]
    · exact hπ.continuousOn
  have hinjH : Injective H := by
    intro x x' hxx'
    by_cases hx : x ∈ K <;> by_cases hx' : x' ∈ K
    · exact hinj hx hx' (by rwa [hHK x hx, hHK x' hx'] at hxx')
    · exfalso
      rw [hHK x hx, hHc x' hx'] at hxx'
      exact hK.notMem_image hx' (himg ▸ ⟨x, hx, hxx'⟩)
    · exfalso
      rw [hHc x hx, hHK x' hx'] at hxx'
      exact hK.notMem_image hx (himg ▸ ⟨x', hx', hxx'.symm⟩)
    · rw [hHc x hx, hHc x' hx'] at hxx'
      exact hK.singleton_of_notMem x' hx' x hxx'
  have hsurjH : Surjective H := by
    intro y
    by_cases hy : y ∈ π '' K
    · rw [← himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hHK x hx⟩
    · obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∉ K := fun hx => hy ⟨x, hx, rfl⟩
      exact ⟨x, hHc x hx⟩
  have hclosedH : IsClosedMap H := by
    intro C hC
    refine isClosed_of_closure_subset fun y hy => ?_
    have hsplit : H '' C = H '' (C ∩ K) ∪ H '' (C \ K) := by rw [← image_union, inter_union_sdiff]
    have hcontCK : ContinuousOn H (C ∩ K) := by
      refine (hcont.mono inter_subset_right).congr ?_
      intro x hx; exact hHK x hx.2
    have h1 : IsClosed (H '' (C ∩ K)) :=
      ((hK.isCompact.inter_left hC).image_of_continuousOn hcontCK).isClosed
    by_cases hy1 : y ∈ H '' (C ∩ K)
    · rw [hsplit]; exact Or.inl hy1
    · have hy2 : y ∈ closure (π '' (C \ K)) := by
        rw [hsplit, closure_union, h1.closure_eq] at hy
        have := hy.resolve_left hy1
        rwa [image_congr (fun x (hx : x ∈ C \ K) => hHc x hx.2)] at this
      have hyC : y ∈ π '' C :=
        (hclosed C hC).closure_subset_iff.2 (image_mono sdiff_subset) hy2
      obtain ⟨c, hcC, rfl⟩ := hyC
      by_cases hcK : c ∈ K
      · by_contra hnot
        have hcD : π c ∉ π '' closure (C \ K) := by
          rintro ⟨x, hxD, hxπ⟩
          have hxK : x ∈ K := hK.saturated c hcK (by simpa using hxπ)
          have hxC : x ∈ C := closure_minimal sdiff_subset hC hxD
          have hxfr : x ∈ frontier K := by
            rw [frontier_eq_closure_inter_closure]
            exact ⟨subset_closure hxK, closure_mono (sdiff_subset_compl C K) hxD⟩
          exact hnot ⟨x, hxC, by rw [hHK x hxK, hfr x hxfr, hxπ]⟩
        exact hcD ((hclosed _ isClosed_closure).closure_subset_iff.2 (image_mono subset_closure) hy2)
      · exact ⟨c, hcC, hHc c hcK⟩
  have hopenH : IsOpenMap H := by
    intro U hU
    have : H '' U = (H '' Uᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
        exact hx' (hinjH hxx' ▸ hx)
      · intro hy
        obtain ⟨x, rfl⟩ := hsurjH y
        exact ⟨x, not_not.1 fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
    rw [this]
    exact (hclosedH _ hU.isClosed_compl).isOpen_compl
  exact ⟨(Equiv.ofBijective H ⟨hinjH, hsurjH⟩).toHomeomorphOfContinuousOpen hcontH hopenH, hHK, hHc⟩

/-- **Localization of near-homeomorphism.** If the decomposition is supported in the compact set `K`
and `π` is approximated on `K` by continuous injections onto `π '' K` agreeing with `π` on the frontier
of `K`, then `π` is a near-homeomorphism (uniformly on all of `X`). -/
theorem nearHomeomorphism_of_supportedIn (π : X → Y) (hπ : Continuous π) (hsurj : Surjective π)
    (hclosed : IsClosedMap π) {K : Set X} (hK : SupportedIn π K)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ h : X → Y, ContinuousOn h K ∧ InjOn h K ∧ h '' K = π '' K ∧
      (∀ x ∈ frontier K, h x = π x) ∧ ∀ x ∈ K, dist (π x) (h x) < ε) :
    NearHomeomorphism π := by
  intro ε hε
  obtain ⟨h, hcont, hinj, himg, hfr, hclose⟩ := happrox ε hε
  obtain ⟨e, heK, hec⟩ := glue_homeomorph π hπ hsurj hclosed hK h hcont hinj himg hfr
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rw [heK x hx]; exact hclose x hx
  · rw [hec x hx, dist_self]; exact hε

/-- The restriction of `π` to the compact piece, as a map of subtypes `K → π '' K`. -/
def restrictPiece (π : X → Y) (K : Set X) (x : K) : π '' K := ⟨π x, mem_image_of_mem π x.2⟩

/-- **Compact relative shrinking ⇒ global near-homeomorphism.** If the restriction `K → π '' K` is a
relative near-homeomorphism relative to the frontier of `K` (the conclusion of the compact relative
criteria of `RelativeBing`, `NullShrinkingRel`, `DefiningSequence` applied to the piece), then `π` is a
near-homeomorphism on all of `X`. -/
theorem nearHomeomorphism_of_nearHomeomorphismRel_subtype (π : X → Y) (hπ : Continuous π)
    (hsurj : Surjective π) (hclosed : IsClosedMap π) {K : Set X} (hK : SupportedIn π K)
    (hrel : NearHomeomorphismRel (restrictPiece π K) {x : K | (x : X) ∈ frontier K}) :
    NearHomeomorphism π := by
  classical
  refine nearHomeomorphism_of_supportedIn π hπ hsurj hclosed hK fun ε hε => ?_
  obtain ⟨e, hclose, hfr⟩ := hrel ε hε
  let h : X → Y := fun x => if hx : x ∈ K then ((e ⟨x, hx⟩ : π '' K) : Y) else π x
  have hh : ∀ x (hx : x ∈ K), h x = ((e ⟨x, hx⟩ : π '' K) : Y) := fun x hx => by simp only [h, hx, ↓reduceDIte]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict h = fun x : K => ((e x : π '' K) : Y) := by
      funext x; exact hh x x.2
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · intro x hx x' hx' hxx'
    rw [hh x hx, hh x' hx'] at hxx'
    exact congrArg Subtype.val (e.injective (Subtype.val_injective hxx'))
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hh x hx]
      exact (e ⟨x, hx⟩).2
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := e.surjective ⟨π x, mem_image_of_mem π hx⟩
      exact ⟨z, z.2, by rw [hh z z.2, hz]⟩
  · intro x hx
    have hxK : x ∈ K := hK.isCompact.isClosed.frontier_subset hx
    rw [hh x hxK, hfr ⟨x, hxK⟩ hx]
    rfl
  · intro x hx
    rw [hh x hx]
    have := hclose ⟨x, hx⟩
    rwa [Subtype.dist_eq] at this

end Poincare4D.BingShrinking

end
