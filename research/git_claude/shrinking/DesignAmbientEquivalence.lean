import DesignProperQuotient

/-!
# CL-003-DESIGNAMBIENT — approximation of the actual quotient by homeomorphisms of the original ambient space

* `exists_homeomorph_glue_rel` (generic, module 3): if `π : X → Y` is continuous, surjective and closed, its
  decomposition is supported in the compact `K`, and the restriction `K → π '' K` is a relative near-homeomorphism
  fixing `frontier K` and `A`, then for every `ε > 0` there is a homeomorphism `h : X ≃ₜ Y` with
  `dist (h x) (π x) < ε` for all `x`, `h = π` off `K`, and `h = π` on `A`. The pieces are glued along the closed
  set `K` by Localization's `glue_homeomorph`, which supplies the continuous inverse.
* **Unconditional, single Whitehead continuum**: `Whitehead.exists_homeomorph_whQuot` and
  `Whitehead.nearHomeomorphism_whQuotMap` for the actual `whQuotMap : Ambient → WhQuot`. Its closedness
  `isClosedMap_whQuotMap` comes from the explicit collapse metric. The fixed sets are `relPlane` and the complement
  of `wStage 0 = solidTorus 2`.
* **Ramified design, unconditional**: `DesignTree.exists_ambient_homeomorph` gives the packet's exact output for the
  actual `π = D.designQuotMap e he`. For every `ε > 0` it provides a homeomorphism `h : X ≃ₜ D.DesignQuot e he`,
  `ε`-close to `π`, equal to `π` off `D.stage e 0` and on the root disk; also
  `DesignTree.nearHomeomorphism_designQuotMap`. It combines `DesignTree.exists_ambient_homeomorph_of_isClosedMap`
  with `DesignTree.isClosedMap_designQuotMap` (`DesignProperQuotient.lean`). Nonvacuity:
  `nearHomeomorphism_designQuotMap_uniformTree_model`.

Not claimed: identification with an arbitrary Casson handle, the remaining parts of Theorem 8.1, DET, the main
theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

section Glue

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **Gluing with support and relative control.** -/
theorem exists_homeomorph_glue_rel {π : X → Y} (hπ : Continuous π) (hsurj : Surjective π)
    (hclosed : IsClosedMap π) {K : Set X} (hK : SupportedIn π K) {A : Set X}
    (hrel : NearHomeomorphismRel (restrictPiece π K) {x : K | (x : X) ∈ frontier K ∨ (x : X) ∈ A})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ Y, (∀ x, dist (h x) (π x) < ε) ∧ (∀ x, x ∉ K → h x = π x) ∧ ∀ x ∈ A, h x = π x := by
  classical
  obtain ⟨c, hclose, hfix⟩ := hrel ε hε
  let g : X → Y := fun x => if hx : x ∈ K then ((c ⟨x, hx⟩ : π '' K) : Y) else π x
  have hg : ∀ x (hx : x ∈ K), g x = ((c ⟨x, hx⟩ : π '' K) : Y) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]
  have hgfix : ∀ x (hx : x ∈ K), (x ∈ frontier K ∨ x ∈ A) → g x = π x := fun x hx hxA => by
    rw [hg x hx, hfix ⟨x, hx⟩ hxA]
    rfl
  have hcont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun x : K => ((c x : π '' K) : Y) := by
      funext x
      exact hg x x.2
    rw [this]
    exact continuous_subtype_val.comp c.continuous
  have hinj : InjOn g K := by
    intro x hx x' hx' hxx'
    rw [hg x hx, hg x' hx'] at hxx'
    exact congrArg Subtype.val (c.injective (Subtype.val_injective hxx'))
  have himg : g '' K = π '' K := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hg x hx]
      exact (c ⟨x, hx⟩).2
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := c.surjective ⟨π x, mem_image_of_mem π hx⟩
      exact ⟨z, z.2, by rw [hg z z.2, hz]⟩
  have hfr : ∀ x ∈ frontier K, g x = π x := fun x hx =>
    hgfix x (hK.isCompact.isClosed.frontier_subset hx) (Or.inl hx)
  obtain ⟨h, hhK, hhc⟩ := glue_homeomorph π hπ hsurj hclosed hK g hcont hinj himg hfr
  refine ⟨h, fun x => ?_, hhc, fun x hxA => ?_⟩
  · by_cases hx : x ∈ K
    · rw [hhK x hx, hg x hx, dist_comm]
      have := hclose ⟨x, hx⟩
      rwa [Subtype.dist_eq] at this
    · rw [hhc x hx, dist_self]
      exact hε
  · by_cases hx : x ∈ K
    · rw [hhK x hx, hgfix x hx (Or.inr hxA)]
    · exact hhc x hx

end Glue

namespace Whitehead

/-! ### The single Whitehead continuum: unconditional -/

theorem wStage_zero : wStage 0 = solidTorus 2 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem wStage_one_subset : wStage 1 ⊆ {q : Ambient | ‖q.2‖ < 2} := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 : ‖(ιW p).2‖ ≤ 1 := relLocalTube_subset (ιW_mem_relLocalTube hp)
  show ‖(ιW p).2‖ < 2
  linarith

theorem wStage_one_subset_interior : wStage 1 ⊆ interior (wStage 0) := by
  rw [wStage_zero]
  exact wStage_one_subset.trans (interior_maximal (fun q (hq : ‖q.2‖ < 2) => show ‖q.2‖ ≤ 2 from hq.le)
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))

theorem notMem_wStage_one_of_mem_frontier {x : Ambient} (hx : x ∈ frontier (wStage 0)) : x ∉ wStage 1 :=
  fun h1 => hx.2 (wStage_one_subset_interior h1)

theorem supportedIn_whQuotMap : SupportedIn whQuotMap (wStage 0) where
  isCompact := isCompact_wStage 0
  saturated x hx x' hx' := by
    rcases (whQuotMap_eq_iff x' x).1 hx' with rfl | ⟨hx'W, -⟩
    · exact hx
    · exact whiteheadContinuum_subset 0 hx'W
  singleton_of_notMem x hx x' hx' := by
    rcases (whQuotMap_eq_iff x' x).1 hx' with h | ⟨-, hxW⟩
    · exact h
    · exact absurd (whiteheadContinuum_subset 0 hxW) hx

/-- The compact core `wStage 0 = solidTorus 2`, fixing its frontier and the plane. -/
theorem nearHomeomorphismRel_wCore :
    NearHomeomorphismRel (restrictPiece whQuotMap (wStage 0))
      {x : wStage 0 | (x : Ambient) ∈ frontier (wStage 0) ∨ (x : Ambient) ∈ relPlane} :=
  (nearHomeomorphismRel_restrictPiece_off continuous_whQuotMap definingSequenceData_whQuotMap
      (fun i => wStage_antitone (Nat.le_succ i)) shrinksInside_rel_wStage (isCompact_wStage 0)
      (fun i => wStage_antitone (Nat.zero_le i)) 1).mono_set fun x hx => by
    rcases hx with hx | hx
    · exact Or.inr (notMem_wStage_one_of_mem_frontier hx)
    · exact Or.inl hx

/-- **The actual Whitehead decomposition of `Ambient` is shrinkable, with support and relative control**: for every
`ε > 0` a homeomorphism `h : Ambient ≃ₜ WhQuot`, `ε`-close to `whQuotMap`, equal to it off `solidTorus 2` and on
`relPlane`. -/
theorem exists_homeomorph_whQuot {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Ambient ≃ₜ WhQuot, (∀ x, dist (h x) (whQuotMap x) < ε) ∧
      (∀ x, x ∉ wStage 0 → h x = whQuotMap x) ∧ ∀ x ∈ relPlane, h x = whQuotMap x :=
  exists_homeomorph_glue_rel continuous_whQuotMap surjective_whQuotMap isClosedMap_whQuotMap
    supportedIn_whQuotMap nearHomeomorphismRel_wCore hε

/-- **`whQuotMap` is a near-homeomorphism** (no compactness of `Ambient`). -/
theorem nearHomeomorphism_whQuotMap : NearHomeomorphism whQuotMap := fun ε hε =>
  let ⟨h, hd, _⟩ := exists_homeomorph_whQuot hε
  ⟨h, fun x => by rw [dist_comm]; exact hd x⟩

/-! ### The ramified design: the packet's output, conditional on closedness -/

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

theorem nearHomeomorphismRel_core_frontier_rel :
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
      {x : D.stage e 0 | (x : X) ∈ frontier (D.stage e 0) ∨ (x : X) ∈ e '' (relPlane ∩ solidTorus 2)} := by
  obtain ⟨U, -, hU, -, hrel⟩ := D.lemma81_root_disk e he
  exact hrel.mono_set fun x hx => by
    rcases hx with hx | hx
    · exact Or.inr (hU hx)
    · exact Or.inl hx

/-- **CL-003-DESIGNAMBIENT, exact output, CONDITIONAL on `IsClosedMap π`.** For every `ε > 0` a homeomorphism
`h : X ≃ₜ D.DesignQuot e he`, `ε`-close to `π` everywhere, equal to `π` off `C = D.stage e 0` and on the root
disk. -/
theorem exists_ambient_homeomorph_of_isClosedMap (hclosed : IsClosedMap (D.designQuotMap e he)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : X ≃ₜ D.DesignQuot e he, (∀ x, dist (h x) (D.designQuotMap e he x) < ε) ∧
      (∀ x, x ∉ D.stage e 0 → h x = D.designQuotMap e he x) ∧
      ∀ x ∈ e '' (relPlane ∩ solidTorus 2), h x = D.designQuotMap e he x :=
  exists_homeomorph_glue_rel (D.continuous_designQuotMap e he) (D.surjective_designQuotMap e he) hclosed
    (D.supportedIn_core e he) (D.nearHomeomorphismRel_core_frontier_rel e he) hε

/-- **CL-003-DESIGNAMBIENT, exact output, unconditional.** For every `ε > 0` a homeomorphism
`h : X ≃ₜ D.DesignQuot e he`, `ε`-close to `π` everywhere, equal to `π` off `C = D.stage e 0` and on the root
disk. -/
theorem exists_ambient_homeomorph {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ D.DesignQuot e he, (∀ x, dist (h x) (D.designQuotMap e he x) < ε) ∧
      (∀ x, x ∉ D.stage e 0 → h x = D.designQuotMap e he x) ∧
      ∀ x ∈ e '' (relPlane ∩ solidTorus 2), h x = D.designQuotMap e he x :=
  D.exists_ambient_homeomorph_of_isClosedMap e he (D.isClosedMap_designQuotMap e he) hε

/-- **The actual design quotient map is a near-homeomorphism** on all of `X` (no compactness of `X`). -/
theorem nearHomeomorphism_designQuotMap : NearHomeomorphism (D.designQuotMap e he) := fun ε hε =>
  let ⟨h, hd, _⟩ := D.exists_ambient_homeomorph e he hε
  ⟨h, fun x => by rw [dist_comm]; exact hd x⟩

end DesignTree

/-- Nonvacuity: the model chart (identity of `Ambient`) and every uniform design tree. -/
theorem nearHomeomorphism_designQuotMap_uniformTree_model (r : ℕ) (s : Fin r → Bool) :
    NearHomeomorphism ((uniformTree r s).designQuotMap (OpenPartialHomeomorph.refl Ambient)
      solidTorus_subset_refl_source) :=
  (uniformTree r s).nearHomeomorphism_designQuotMap _ _

end Whitehead

#print axioms Poincare4D.BingShrinking.exists_homeomorph_glue_rel
#print axioms Poincare4D.BingShrinking.Whitehead.exists_homeomorph_whQuot
#print axioms Poincare4D.BingShrinking.Whitehead.nearHomeomorphism_whQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_ambient_homeomorph_of_isClosedMap
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_ambient_homeomorph
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphism_designQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.nearHomeomorphism_designQuotMap_uniformTree_model

end Poincare4D.BingShrinking
