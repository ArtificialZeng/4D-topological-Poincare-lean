import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Decomposition.BingShrinking
import Submission.P4D.Poincare4DModern.Decomposition.Starlike

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open scoped Topology

namespace Poincare4DModern.Decomposition

/-!
# Recursively Starlike-Equivalent Shrinking Theorem

This module formalizes Meier–Orson–Ray (2023), *Null, recursively starlike-equivalent
decompositions shrink* (and Behrens–Kalmár–Kim–Powell–Ray (2021), Chapter 9):

* **Single-set collapse** `singletonDecomp` and quotient-map homeomorphism utilities.
* **Starlike-equivalent sets** `IsStarlikeEquivAt`, `IsStarlikeEquiv`.
* **Recursively starlike-equivalent sets** `IsRecursivelyStarlikeEquiv` and **MOR Lemma 2.9**
  (`recursivelyStarlikeEquiv_of_saturated_injOn`).
* **MOR Lemma 3.2 / BKKPR Lemma 9.14** (`starlikeEquiv_shrinking_lemma`).
* **MOR Theorem 3.3 / BKKPR Theorem 9.15** (`null_starlikeEquiv_shrinks`).
* **MOR Main Theorem 1.1 / BKKPR Theorem 9.16** (`null_recursivelyStarlikeEquiv_shrinks`).
* **MOR Theorem 3.4 / BKKPR Theorem 9.18** (`exists_homeomorph_quotSpace_rel_closed`,
  `starlike_null_theorem_handle`).
-/

/-! ## Section 1: Quotient Map Utilities and Single-Set Collapse -/

section QuotientUtils

lemma isOpen_iff_preimage_of_isQuotientMap {X Y : Type*} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] {f : X → Y} (hf : Topology.IsQuotientMap f) (s : Set Y) :
    IsOpen s ↔ IsOpen (f ⁻¹' s) := by
  have h : tY = tX.coinduced f := hf.eq_coinduced
  subst h
  exact isOpen_coinduced

lemma isClosed_iff_preimage_of_isQuotientMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsQuotientMap f) (s : Set Y) :
    IsClosed s ↔ IsClosed (f ⁻¹' s) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, ← Set.preimage_compl]
  exact isOpen_iff_preimage_of_isQuotientMap hf sᶜ

/-- Two quotient maps from `X` with identical fibers induce a canonical homeomorphism between
their codomains. -/
noncomputable def homeomorphOfIsQuotientMap {X Z₁ Z₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {f : X → Z₁} {g : X → Z₂}
    (hf : Topology.IsQuotientMap f) (hg : Topology.IsQuotientMap g)
    (hiff : ∀ x₁ x₂ : X, f x₁ = f x₂ ↔ g x₁ = g x₂) : Z₁ ≃ₜ Z₂ :=
  let toFun : Z₁ → Z₂ := fun z₁ => g (Classical.choose (hf.surjective z₁))
  let invFun : Z₂ → Z₁ := fun z₂ => f (Classical.choose (hg.surjective z₂))
  have hto : ∀ x : X, toFun (f x) = g x := fun x =>
    (hiff _ _).mp (Classical.choose_spec (hf.surjective (f x)))
  have hinv : ∀ x : X, invFun (g x) = f x := fun x =>
    (hiff _ _).mpr (Classical.choose_spec (hg.surjective (g x)))
  have hleft : Function.LeftInverse invFun toFun := fun z₁ => by
    obtain ⟨x, rfl⟩ := hf.surjective z₁
    rw [hto x, hinv x]
  have hright : Function.RightInverse invFun toFun := fun z₂ => by
    obtain ⟨x, rfl⟩ := hg.surjective z₂
    rw [hinv x, hto x]
  have hto_cont : Continuous toFun := by
    rw [hf.continuous_iff]
    have heq : toFun ∘ f = g := funext hto
    rw [heq]
    exact hg.continuous
  have hinv_cont : Continuous invFun := by
    rw [hg.continuous_iff]
    have heq : invFun ∘ g = f := funext hinv
    rw [heq]
    exact hf.continuous
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hto_cont
    continuous_invFun := hinv_cont }

lemma homeomorphOfIsQuotientMap_apply {X Z₁ Z₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {f : X → Z₁} {g : X → Z₂}
    (hf : Topology.IsQuotientMap f) (hg : Topology.IsQuotientMap g)
    (hiff : ∀ x₁ x₂ : X, f x₁ = f x₂ ↔ g x₁ = g x₂) (x : X) :
    homeomorphOfIsQuotientMap hf hg hiff (f x) = g x :=
  (hiff _ _).mp (Classical.choose_spec (hf.surjective (f x)))

/-- The decomposition collapsing a single subset `C ⊆ X` to a point (with all points outside `C`
left as singletons). -/
def singletonDecomp {X : Type*} (C : Set X) : Decomposition X where
  elements := {C}
  pairwiseDisjoint := Set.pairwiseDisjoint_singleton C id

lemma singletonDecomp_rel_iff {X : Type*} (C : Set X) {x y : X} :
    (singletonDecomp C).rel x y ↔ x = y ∨ (x ∈ C ∧ y ∈ C) := by
  simp [Decomposition.rel, singletonDecomp]

/-- Collapsing a single closed compact subset yields an upper semicontinuous decomposition. -/
theorem isUSC_singletonDecomp {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC_closed : IsClosed C) (hC_compact : IsCompact C) :
    (singletonDecomp C).IsUSC := by
  refine ⟨?_, ?_⟩
  · rintro Δ hΔ
    rw [Set.mem_singleton_iff.mp hΔ]
    exact ⟨hC_closed, hC_compact⟩
  · intro U hU
    by_cases hCU : C ⊆ U
    · have heq : (singletonDecomp C).saturatedInterior U = U := by
        ext x
        rw [Decomposition.mem_saturatedInterior_iff]
        constructor
        · intro hx
          exact hx rfl
        · intro hx y hy
          have hrel : (singletonDecomp C).rel y x := (singletonDecomp C).proj_eq_iff.mp hy
          rcases (singletonDecomp_rel_iff C).mp hrel with rfl | ⟨hyC, _⟩
          · exact hx
          · exact hCU hyC
      rw [heq]
      exact hU
    · have heq : (singletonDecomp C).saturatedInterior U = U \ C := by
        ext x
        rw [Decomposition.mem_saturatedInterior_iff, Set.mem_sdiff]
        constructor
        · intro hx
          refine ⟨hx rfl, fun hxC => hCU fun y hyC => hx ?_⟩
          exact (singletonDecomp C).proj_eq_iff.mpr
            ((singletonDecomp_rel_iff C).mpr (Or.inr ⟨hyC, hxC⟩))
        · rintro ⟨hxU, hxC⟩ y hy
          have hrel : (singletonDecomp C).rel y x := (singletonDecomp C).proj_eq_iff.mp hy
          rcases (singletonDecomp_rel_iff C).mp hrel with rfl | ⟨_, hxC'⟩
          · exact hxU
          · exact (hxC hxC').elim
      rw [heq]
      exact hU.sdiff hC_closed

/-- Collapsing a singleton `{e}` produces a quotient homeomorphic to `X`. -/
noncomputable def quotSpace_singleton_homeomorph {X : Type*} [TopologicalSpace X] (e : X) :
    X ≃ₜ (singletonDecomp {e}).QuotSpace :=
  homeomorphOfIsQuotientMap (Homeomorph.refl X).isQuotientMap
    (singletonDecomp {e}).proj_isQuotientMap fun x₁ x₂ => by
      rw [Decomposition.proj_eq_iff, singletonDecomp_rel_iff]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h₁, h₂⟩)
        · exact h
        · exact (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm

lemma quotSpace_singleton_homeomorph_apply {X : Type*} [TopologicalSpace X] (e x : X) :
    quotSpace_singleton_homeomorph e x = (singletonDecomp {e}).proj x :=
  homeomorphOfIsQuotientMap_apply (Homeomorph.refl X).isQuotientMap
    (singletonDecomp {e}).proj_isQuotientMap _ x

lemma preimage_image_of_saturated_injOn {X Y : Type*} {h : X → Y} {U W : Set X}
    (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U) (hWU : W ⊆ U) :
    h ⁻¹' (h '' W) = W := by
  ext x
  constructor
  · rintro ⟨w, hwW, hxw⟩
    have hxU : x ∈ U := by
      rw [← hsat]
      exact ⟨w, hWU hwW, hxw⟩
    have heq : x = w := hinj hxU (hWU hwW) hxw.symm
    rwa [heq]
  · intro hxW
    exact ⟨x, hxW, rfl⟩

lemma isOpen_image_of_saturated_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : Topology.IsQuotientMap h) {U W : Set X}
    (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U) (hWU : W ⊆ U) (hW : IsOpen W) :
    IsOpen (h '' W) := by
  rw [isOpen_iff_preimage_of_isQuotientMap hh, preimage_image_of_saturated_injOn hsat hinj hWU]
  exact hW

lemma isClosed_image_of_saturated_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : Topology.IsQuotientMap h) {U W : Set X}
    (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U) (hWU : W ⊆ U) (hW : IsClosed W) :
    IsClosed (h '' W) := by
  rw [isClosed_iff_preimage_of_isQuotientMap hh, preimage_image_of_saturated_injOn hsat hinj hWU]
  exact hW

lemma interior_image_of_saturated_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : Topology.IsQuotientMap h) {U N : Set X}
    (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U) (hNU : N ⊆ U) :
    interior (h '' N) = h '' interior N := by
  apply Set.Subset.antisymm
  · intro y hy
    have hyN : y ∈ h '' N := interior_subset hy
    rcases hyN with ⟨x, hxN, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hpre_open : IsOpen (h ⁻¹' interior (h '' N)) := isOpen_interior.preimage hh.continuous
    have hpre_sub : h ⁻¹' interior (h '' N) ⊆ N := by
      calc
        h ⁻¹' interior (h '' N) ⊆ h ⁻¹' (h '' N) := Set.preimage_mono interior_subset
        _ = N := preimage_image_of_saturated_injOn hsat hinj hNU
    exact interior_maximal hpre_sub hpre_open hy
  · refine interior_maximal (Set.image_mono interior_subset) ?_
    exact isOpen_image_of_saturated_injOn hh hsat hinj (interior_subset.trans hNU) isOpen_interior

/-- On a closed subset `N` contained in a saturated open set `U` where a quotient map `h` is
injective, `h` restricts to a homeomorphism `N ≃ₜ h '' N`. -/
noncomputable def homeomorphSubtypeOfSaturatedInjOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : Topology.IsQuotientMap h) {U N : Set X}
    (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U) (hNU : N ⊆ U) (hN : IsClosed N) :
    N ≃ₜ (h '' N) :=
  let toFun : N → (h '' N) := fun x => ⟨h x.1, ⟨x.1, x.2, rfl⟩⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro x₁ x₂ hx
      apply Subtype.ext
      exact hinj (hNU x₁.2) (hNU x₂.2) (congrArg Subtype.val hx)
    · rintro ⟨y, x, hxN, rfl⟩
      exact ⟨⟨x, hxN⟩, rfl⟩
  let e : N ≃ (h '' N) := Equiv.ofBijective toFun hbij
  have hcont : Continuous e := hh.continuous.comp continuous_subtype_val |>.subtype_mk _
  have hclosed_map : IsClosedMap e := by
    intro K hK
    have hK_amb : IsClosed ((Subtype.val : N → X) '' K) :=
      hN.isClosedMap_subtype_val K hK
    have hK_sub : (Subtype.val : N → X) '' K ⊆ U := by
      rintro x ⟨z, _, rfl⟩
      exact hNU z.2
    have himg_closed : IsClosed (h '' ((Subtype.val : N → X) '' K)) :=
      isClosed_image_of_saturated_injOn hh hsat hinj hK_sub hK_amb
    have heq : e '' K = (Subtype.val : (h '' N) → Y) ⁻¹' (h '' ((Subtype.val : N → X) '' K)) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxK, hx⟩
        exact ⟨x.1, ⟨x, hxK, rfl⟩, congrArg Subtype.val hx⟩
      · rintro ⟨_, ⟨x, hxK, rfl⟩, hxy⟩
        exact ⟨x, hxK, Subtype.ext hxy⟩
    rw [heq]
    exact himg_closed.preimage continuous_subtype_val
  have hinv_cont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro K hK
    have heq : e.symm ⁻¹' K = e '' K := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [heq]
    exact hclosed_map K hK
  { toEquiv := e
    continuous_toFun := hcont
    continuous_invFun := hinv_cont }

end QuotientUtils

/-! ## Section 2: Starlike-Equivalent Sets -/

/-- MOR Definition 2.8 / BKKPR Definition 9.7: A subset `E` of a topological space `X` is
*starlike-equivalent with origin `o`* if `o ∈ E` and there exist `n : ℕ`, a closed neighborhood
`N` of `E` (`E ⊆ interior N`), and a topological embedding `f : N → Euc n` into `OpenUnitBall n`
whose image of `interior N` is open in `Euc n` and which maps `(o, E)` to a starlike set centered
at `f(o)`. -/
def IsStarlikeEquivAt {X : Type*} [TopologicalSpace X] (o : X) (E : Set X) : Prop :=
  ∃ (ho : o ∈ E) (n : ℕ) (N : Set X) (f : N → Euc n) (hE_int : E ⊆ interior N),
    IsClosed N ∧
    Topology.IsEmbedding f ∧
    IsOpen (f '' ((↑) ⁻¹' interior N)) ∧
    Set.range f ⊆ OpenUnitBall n ∧
    IsStarlikeAt (f ⟨o, interior_subset (hE_int ho)⟩) (f '' ((↑) ⁻¹' E))

/-- A subset `E ⊆ X` is *starlike-equivalent* if it is starlike-equivalent with respect to some
origin `o ∈ E`. -/
def IsStarlikeEquiv {X : Type*} [TopologicalSpace X] (E : Set X) : Prop :=
  ∃ o, IsStarlikeEquivAt o E

lemma IsStarlikeEquivAt.mem_origin {X : Type*} [TopologicalSpace X] {o : X} {E : Set X}
    (hE : IsStarlikeEquivAt o E) : o ∈ E := by
  rcases hE with ⟨ho, _⟩
  exact ho

lemma IsStarlikeEquivAt.isCompact {X : Type*} [TopologicalSpace X] {o : X} {E : Set X}
    (hE : IsStarlikeEquivAt o E) : IsCompact E := by
  rcases hE with ⟨_, _, N, f, hE_int, _, hf_emb, _, _, hf_star⟩
  have hpre_compact : IsCompact (((↑) : N → X) ⁻¹' E) :=
    (hf_emb.isCompact_iff).mpr hf_star.1
  have heq : ((↑) : N → X) '' (((↑) : N → X) ⁻¹' E) = E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x, interior_subset (hE_int hx)⟩, hx, rfl⟩
  rw [← heq]
  exact hpre_compact.image continuous_subtype_val

lemma IsStarlikeEquivAt.isClosed {X : Type*} [TopologicalSpace X] [T2Space X] {o : X} {E : Set X}
    (hE : IsStarlikeEquivAt o E) : IsClosed E :=
  hE.isCompact.isClosed

lemma IsStarlikeEquiv.nonempty {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsStarlikeEquiv E) : E.Nonempty := by
  rcases hE with ⟨o, ho⟩
  exact ⟨o, ho.mem_origin⟩

lemma IsStarlikeEquiv.isCompact {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsStarlikeEquiv E) : IsCompact E := by
  rcases hE with ⟨_, h⟩
  exact h.isCompact

lemma IsStarlikeEquiv.isClosed {X : Type*} [TopologicalSpace X] [T2Space X] {E : Set X}
    (hE : IsStarlikeEquiv E) : IsClosed E :=
  hE.isCompact.isClosed

/-- Every open subset `V ⊆ interior N` maps under `f` to an open subset of `Euc n`. -/
lemma isOpen_image_of_subset_interior {X : Type*} [TopologicalSpace X] {n : ℕ}
    {N V : Set X} {f : N → Euc n}
    (hf_emb : Topology.IsEmbedding f)
    (hf_open : IsOpen (f '' ((↑) ⁻¹' interior N)))
    (hV_open : IsOpen V) (hV_sub : V ⊆ interior N) :
    IsOpen (f '' ((↑) ⁻¹' V)) := by
  have hpre_open : IsOpen (((↑) : N → X) ⁻¹' V) := hV_open.preimage continuous_subtype_val
  obtain ⟨W, hW_open, hW_eq⟩ := hf_emb.isInducing.isOpen_iff.mp hpre_open
  have heq : f '' (((↑) : N → X) ⁻¹' V) = W ∩ (f '' (((↑) : N → X) ⁻¹' interior N)) := by
    ext y
    constructor
    · rintro ⟨x, hxV, rfl⟩
      refine ⟨?_, ⟨x, hV_sub hxV, rfl⟩⟩
      change x ∈ f ⁻¹' W
      rw [hW_eq]
      exact hxV
    · rintro ⟨hyW, x, _, rfl⟩
      refine ⟨x, ?_, rfl⟩
      change x ∈ ((↑) : N → X) ⁻¹' V
      rw [← hW_eq]
      exact hyW
  rw [heq]
  exact hW_open.inter hf_open

/-- Every starlike set in `OpenUnitBall n ⊆ Euc n` is starlike-equivalent in `Euc n`. -/
theorem isStarlikeEquivAt_of_isStarlikeAt {n : ℕ} {O : Euc n} {E : Set (Euc n)}
    (hE : IsStarlikeAt O E) : IsStarlikeEquivAt O E := by
  obtain ⟨r, hr_cont, hr_pos, _, hE_int, hball_sub⟩ :=
    exists_starlikeBall_between hE Metric.isOpen_ball hE.2.1
  let N : Set (Euc n) := starlikeBall O r
  refine ⟨hE.2.2.1, n, N, Subtype.val, hE_int, isClosed_starlikeBall hr_cont,
    Topology.IsEmbedding.subtypeVal, ?_, ?_, ?_⟩
  · have heq : (Subtype.val : N → Euc n) '' ((↑) ⁻¹' interior N) = interior N := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, interior_subset hx⟩, hx, rfl⟩
    rw [heq]
    exact isOpen_interior
  · rintro _ ⟨x, rfl⟩
    exact hball_sub x.2
  · have heq : (Subtype.val : N → Euc n) '' ((↑) ⁻¹' E) = E := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, interior_subset (hE_int hx)⟩, hx, rfl⟩
    rw [heq]
    exact hE

/-- In a normal Hausdorff space, the closed neighborhood `N` witnessing `IsStarlikeEquivAt o E`
may be shrunk to lie inside any given open neighborhood `U` of `E`. -/
theorem IsStarlikeEquivAt.shrink_nhd {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {o : X} {E U : Set X} (hE : IsStarlikeEquivAt o E) (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ (ho : o ∈ E) (n : ℕ) (N : Set X) (f : N → Euc n) (hE_int : E ⊆ interior N),
      N ⊆ U ∧
      IsClosed N ∧
      Topology.IsEmbedding f ∧
      IsOpen (f '' ((↑) ⁻¹' interior N)) ∧
      Set.range f ⊆ OpenUnitBall n ∧
      IsStarlikeAt (f ⟨o, interior_subset (hE_int ho)⟩) (f '' ((↑) ⁻¹' E)) := by
  have hE_closed : IsClosed E := hE.isClosed
  rcases hE with ⟨ho, n, N, f, hE_int, _, hf_emb, hf_open, hf_range, hf_star⟩
  obtain ⟨G, hG_open, hEG, hclG_sub⟩ :=
    normal_exists_closure_subset hE_closed (isOpen_interior.inter hU)
      (Set.subset_inter hE_int hEU)
  let N' : Set X := closure G
  have hN'_sub_int : N' ⊆ interior N := fun x hx => (hclG_sub hx).1
  have hN'_sub_U : N' ⊆ U := fun x hx => (hclG_sub hx).2
  have hE_int' : E ⊆ interior N' :=
    hEG.trans (interior_maximal subset_closure hG_open)
  let ι : N' → N := fun x => ⟨x.1, interior_subset (hN'_sub_int x.2)⟩
  have hι_emb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal
  let f' : N' → Euc n := f ∘ ι
  have hf'_emb : Topology.IsEmbedding f' := hf_emb.comp hι_emb
  have hf'_img_eq : ∀ S : Set X, S ⊆ N' → f' '' ((↑) ⁻¹' S) = f '' ((↑) ⁻¹' S) := by
    intro S hSN'
    ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨ι x, hxS, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨⟨x.1, hSN' hxS⟩, hxS, rfl⟩
  refine ⟨ho, n, N', f', hE_int', hN'_sub_U, isClosed_closure, hf'_emb, ?_, ?_, ?_⟩
  · rw [hf'_img_eq (interior N') interior_subset]
    exact isOpen_image_of_subset_interior hf_emb hf_open isOpen_interior
      (interior_subset.trans hN'_sub_int)
  · rintro _ ⟨x, rfl⟩
    exact hf_range ⟨ι x, rfl⟩
  · rw [hf'_img_eq E (hE_int'.trans interior_subset)]
    exact hf_star

/-- Transporting `IsStarlikeEquivAt` across a global homeomorphism `g : X ≃ₜ Y`. -/
theorem IsStarlikeEquivAt.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) {o : X} {E : Set X} (hE : IsStarlikeEquivAt o E) :
    IsStarlikeEquivAt (g o) (g '' E) := by
  rcases hE with ⟨ho, n, N, f, hE_int, hN_closed, hf_emb, hf_open, hf_range, hf_star⟩
  let N' : Set Y := g '' N
  have hN'_closed : IsClosed N' := g.isClosed_image.mpr hN_closed
  have hint_eq : interior N' = g '' interior N := g.image_interior N |>.symm
  have hE'_int : g '' E ⊆ interior N' := by
    rw [hint_eq]
    exact Set.image_mono hE_int
  let e : N ≃ₜ N' :=
    { toFun := fun x => ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨g.symm y.1, by
        rcases y.2 with ⟨x, hxN, hx⟩
        simpa [← hx] using hxN⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y.1)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun y => by
          rcases y.2 with ⟨x, hxN, hx⟩
          simpa [← hx] using hxN }
  let f' : N' → Euc n := f ∘ e.symm
  have hf'_img : ∀ S : Set X, S ⊆ N → f' '' ((↑) ⁻¹' (g '' S)) = f '' ((↑) ⁻¹' S) := by
    intro S hSN
    ext z
    constructor
    · rintro ⟨y, ⟨x, hxS, hxy⟩, rfl⟩
      have heq : e.symm y = ⟨x, hSN hxS⟩ := Subtype.ext (by
        change g.symm y.1 = x
        rw [← hxy, g.symm_apply_apply])
      exact ⟨⟨x, hSN hxS⟩, hxS, by simp [f', heq]⟩
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨e x, ⟨x.1, hxS, rfl⟩, ?_⟩
      simp [f']
  refine ⟨⟨o, ho, rfl⟩, n, N', f', hE'_int, hN'_closed, hf_emb.comp e.symm.isEmbedding, ?_, ?_, ?_⟩
  · rw [hint_eq, hf'_img (interior N) interior_subset]
    exact hf_open
  · rintro _ ⟨y, rfl⟩
    exact hf_range ⟨e.symm y, rfl⟩
  · rw [hf'_img E (hE_int.trans interior_subset)]
    have ho_eq : f' ⟨g o, interior_subset (hE'_int ⟨o, ho, rfl⟩)⟩ =
        f ⟨o, interior_subset (hE_int ho)⟩ := by
      change f (e.symm ⟨g o, _⟩) = f ⟨o, _⟩
      congr 1
      exact Subtype.ext (g.symm_apply_apply o)
    rw [ho_eq]
    exact hf_star

theorem IsStarlikeEquiv.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) {E : Set X} (hE : IsStarlikeEquiv E) :
    IsStarlikeEquiv (g '' E) := by
  rcases hE with ⟨o, ho⟩
  exact ⟨g o, ho.of_homeomorph g⟩

/-- Transporting `IsStarlikeEquivAt` along a quotient map `h : X → Y` that is injective on a
saturated open neighborhood `U` of `E`. -/
theorem IsStarlikeEquivAt.of_saturated_injOn {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [NormalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : Topology.IsQuotientMap h)
    {U : Set X} (hU : IsOpen U) (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U)
    {o : X} {E : Set X} (hEU : E ⊆ U) (hE : IsStarlikeEquivAt o E) :
    IsStarlikeEquivAt (h o) (h '' E) := by
  obtain ⟨ho, n, N, f, hE_int, hNU, hN_closed, hf_emb, hf_open, hf_range, hf_star⟩ :=
    hE.shrink_nhd hU hEU
  let N' : Set Y := h '' N
  have hN'_closed : IsClosed N' := isClosed_image_of_saturated_injOn hh hsat hinj hNU hN_closed
  have hint_eq : interior N' = h '' interior N :=
    interior_image_of_saturated_injOn hh hsat hinj hNU
  have hE'_int : h '' E ⊆ interior N' := by
    rw [hint_eq]
    exact Set.image_mono hE_int
  let e : N ≃ₜ N' := homeomorphSubtypeOfSaturatedInjOn hh hsat hinj hNU hN_closed
  let f' : N' → Euc n := f ∘ e.symm
  have he_apply : ∀ x : N, (e x : Y) = h x.1 := fun _ => rfl
  have hf'_img : ∀ S : Set X, S ⊆ N → f' '' ((↑) ⁻¹' (h '' S)) = f '' ((↑) ⁻¹' S) := by
    intro S hSN
    ext z
    constructor
    · rintro ⟨y, ⟨x, hxS, hxy⟩, rfl⟩
      have heq : e.symm y = ⟨x, hSN hxS⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Subtype.ext hxy.symm
      exact ⟨⟨x, hSN hxS⟩, hxS, by simp [f', heq]⟩
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨e x, ⟨x.1, hxS, rfl⟩, ?_⟩
      simp [f']
  refine ⟨⟨o, ho, rfl⟩, n, N', f', hE'_int, hN'_closed, hf_emb.comp e.symm.isEmbedding, ?_, ?_, ?_⟩
  · rw [hint_eq, hf'_img (interior N) interior_subset]
    exact hf_open
  · rintro _ ⟨y, rfl⟩
    exact hf_range ⟨e.symm y, rfl⟩
  · rw [hf'_img E (hE_int.trans interior_subset)]
    have ho_eq : f' ⟨h o, interior_subset (hE'_int ⟨o, ho, rfl⟩)⟩ =
        f ⟨o, interior_subset (hE_int ho)⟩ := by
      change f (e.symm ⟨h o, _⟩) = f ⟨o, _⟩
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    rw [ho_eq]
    exact hf_star

/-! ## Section 3: Recursively Starlike-Equivalent Sets and MOR Lemma 2.9 -/

/-- MOR Definition 2.8 / BKKPR Definition 9.10: A subset `S ⊆ X` is *recursively
starlike-equivalent* of filtration length `N` if there exist a basepoint `e ∈ S` and a nested
filtration of closed subsets `{e} = E (N + 1) ⊆ E N ⊆ ... ⊆ E 1 ⊆ E 0 = S` such that for each
`i : Fin (N + 1)`, in `X / E (i + 1)`, the image of `E i` is starlike-equivalent with origin the
collapsed point of `E (i + 1)`. -/
def IsRecursivelyStarlikeEquiv {X : Type*} [TopologicalSpace X] (N : ℕ) (S : Set X) : Prop :=
  ∃ (e : X) (E : Fin (N + 2) → Set X),
    E 0 = S ∧
    E (Fin.last (N + 1)) = {e} ∧
    (∀ i : Fin (N + 2), IsClosed (E i)) ∧
    (∀ i : Fin (N + 1), E i.succ ⊆ E i.castSucc) ∧
    ∀ i : Fin (N + 1),
      IsStarlikeEquivAt
        ((singletonDecomp (E i.succ)).proj e)
        ((singletonDecomp (E i.succ)).proj '' E i.castSucc)

private lemma filtration_antitone {X : Type*} {N : ℕ} {E : Fin (N + 2) → Set X}
    (hstep : ∀ i : Fin (N + 1), E i.succ ⊆ E i.castSucc) :
    ∀ {i j : Fin (N + 2)}, i ≤ j → E j ⊆ E i := by
  rintro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
  induction jv with
  | zero =>
    have hiv : iv = 0 := Nat.eq_zero_of_le_zero hij
    subst hiv
    exact Set.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le (show iv ≤ k + 1 from hij) with rfl | hlt
    · exact Set.Subset.rfl
    · have hk : k < N + 1 := Nat.lt_of_succ_lt_succ hj
      have h1 : E ⟨k + 1, hj⟩ ⊆ E ⟨k, Nat.lt_trans hk (Nat.lt_succ_self _)⟩ :=
        hstep ⟨k, hk⟩
      exact h1.trans (ih (Nat.lt_trans hk (Nat.lt_succ_self _)) (Nat.le_of_lt_succ hlt))

lemma filtration_subset_zero {X : Type*} {N : ℕ} {E : Fin (N + 2) → Set X}
    (hstep : ∀ i : Fin (N + 1), E i.succ ⊆ E i.castSucc) (i : Fin (N + 2)) :
    E i ⊆ E 0 :=
  filtration_antitone hstep (Fin.zero_le i)

lemma filtration_mem_base {X : Type*} {N : ℕ} {e : X} {E : Fin (N + 2) → Set X}
    (hlast : E (Fin.last (N + 1)) = {e})
    (hstep : ∀ i : Fin (N + 1), E i.succ ⊆ E i.castSucc) (i : Fin (N + 2)) :
    e ∈ E i := by
  apply filtration_antitone hstep (Fin.le_last i)
  rw [hlast]
  exact Set.mem_singleton e

lemma IsRecursivelyStarlikeEquiv.isClosed {X : Type*} [TopologicalSpace X] {N : ℕ} {S : Set X}
    (hS : IsRecursivelyStarlikeEquiv N S) : IsClosed S := by
  rcases hS with ⟨_, E, h0, _, hcl, _, _⟩
  rw [← h0]
  exact hcl 0

lemma IsRecursivelyStarlikeEquiv.isCompact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {S : Set X} (hS : IsRecursivelyStarlikeEquiv N S) : IsCompact S :=
  hS.isClosed.isCompact

lemma IsRecursivelyStarlikeEquiv.nonempty {X : Type*} [TopologicalSpace X] {N : ℕ} {S : Set X}
    (hS : IsRecursivelyStarlikeEquiv N S) : S.Nonempty := by
  rcases hS with ⟨e, E, h0, hlast, _, hstep, _⟩
  exact ⟨e, h0 ▸ filtration_mem_base hlast hstep 0⟩

/-- Filtration length `0` implies starlike-equivalence. -/
theorem isStarlikeEquiv_of_recursivelyStarlikeEquiv_zero {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsRecursivelyStarlikeEquiv 0 S) : IsStarlikeEquiv S := by
  rcases hS with ⟨e, E, h0, hlast, _, _, hstar⟩
  have hstep0 := hstar 0
  have hE1 : E (0 : Fin 1).succ = {e} := hlast
  have hE0 : E (0 : Fin 1).castSucc = S := h0
  rw [hE1, hE0] at hstep0
  let φ : X ≃ₜ (singletonDecomp {e}).QuotSpace := quotSpace_singleton_homeomorph e
  have htrans := hstep0.of_homeomorph φ.symm
  have ho_eq : φ.symm ((singletonDecomp {e}).proj e) = e := by
    rw [← quotSpace_singleton_homeomorph_apply e e]
    exact φ.symm_apply_apply e
  have hS_eq : φ.symm '' ((singletonDecomp {e}).proj '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
      rw [← quotSpace_singleton_homeomorph_apply e y, φ.symm_apply_apply]
      exact hyS
    · intro hxS
      refine ⟨(singletonDecomp {e}).proj x, ⟨x, hxS, rfl⟩, ?_⟩
      rw [← quotSpace_singleton_homeomorph_apply e x, φ.symm_apply_apply]
  rw [ho_eq, hS_eq] at htrans
  exact ⟨e, htrans⟩

/-- Every starlike-equivalent set in a Hausdorff space is recursively starlike-equivalent of
filtration length `0`. -/
theorem isRecursivelyStarlikeEquiv_zero_of_isStarlikeEquiv {X : Type*} [TopologicalSpace X]
    [T2Space X] {S : Set X} (hS : IsStarlikeEquiv S) : IsRecursivelyStarlikeEquiv 0 S := by
  rcases hS with ⟨e, he⟩
  let E : Fin 2 → Set X := fun i => if i = 0 then S else {e}
  refine ⟨e, E, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact he.isClosed
    · exact isClosed_singleton
  · intro i
    fin_cases i
    exact Set.singleton_subset_iff.mpr he.mem_origin
  · intro i
    fin_cases i
    dsimp only
    let φ : X ≃ₜ (singletonDecomp {e}).QuotSpace := quotSpace_singleton_homeomorph e
    have htrans := he.of_homeomorph φ
    have h1 : E (0 : Fin 1).succ = {e} := rfl
    have h0 : E (0 : Fin 1).castSucc = S := rfl
    change IsStarlikeEquivAt ((singletonDecomp (E (0 : Fin 1).succ)).proj e)
      ((singletonDecomp (E (0 : Fin 1).succ)).proj '' E (0 : Fin 1).castSucc)
    rw [h1, h0]
    have hphi_img : φ '' S = (singletonDecomp {e}).proj '' S := by
      ext q
      simp [φ, quotSpace_singleton_homeomorph_apply]
    simpa [φ, quotSpace_singleton_homeomorph_apply, hphi_img] using htrans

/-- **MOR Lemma 2.9**: If `h : X → Y` is a quotient map from a compact Hausdorff space `X` that is
injective on a saturated open neighborhood `U` of `E`, and `E` is recursively starlike-equivalent
of filtration length `N`, then `h '' E` is recursively starlike-equivalent of filtration length `N`.
-/
theorem recursivelyStarlikeEquiv_of_saturated_injOn
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    {h : X → Y} (hh : Topology.IsQuotientMap h)
    {U : Set X} (hU : IsOpen U) (hsat : h ⁻¹' (h '' U) = U) (hinj : Set.InjOn h U)
    {N : ℕ} {E : Set X} (hEU : E ⊆ U) (hE : IsRecursivelyStarlikeEquiv N E) :
    IsRecursivelyStarlikeEquiv N (h '' E) := by
  rcases hE with ⟨e, F, hF0, hFlast, hFcl, hFstep, hFstar⟩
  have hF_sub_U : ∀ i : Fin (N + 2), F i ⊆ U := fun i =>
    (filtration_subset_zero hFstep i).trans (hF0.symm ▸ hEU)
  let F' : Fin (N + 2) → Set Y := fun i => h '' F i
  refine ⟨h e, F', ?_, ?_, ?_, ?_, ?_⟩
  · simp [F', hF0]
  · simp [F', hFlast]
  · intro i
    exact isClosed_image_of_saturated_injOn hh hsat hinj (hF_sub_U i) (hFcl i)
  · intro i
    exact Set.image_mono (hFstep i)
  · intro i
    let C : Set X := F i.succ
    let D_X : Decomposition X := singletonDecomp C
    let D_Y : Decomposition Y := singletonDecomp (h '' C)
    have hCU : C ⊆ U := hF_sub_U i.succ
    have hC_usc : D_X.IsUSC := isUSC_singletonDecomp (hFcl i.succ) (hFcl i.succ).isCompact
    have : CompactSpace D_X.QuotSpace := D_X.compactSpace_quotSpace
    have : T2Space D_X.QuotSpace := D_X.t2Space_quotSpace hC_usc
    let h_C : D_X.QuotSpace → D_Y.QuotSpace :=
      Quotient.lift (D_Y.proj ∘ h) fun x₁ x₂ hrel => by
        rcases (singletonDecomp_rel_iff C).mp hrel with rfl | ⟨hx₁, hx₂⟩
        · rfl
        · exact D_Y.proj_eq_iff.mpr
            ((singletonDecomp_rel_iff (h '' C)).mpr (Or.inr ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩))
    have hh_C_quot : Topology.IsQuotientMap h_C := by
      have hcomp_quot : Topology.IsQuotientMap (D_Y.proj ∘ h) := D_Y.proj_isQuotientMap.comp hh
      rw [Topology.isQuotientMap_iff]
      refine ⟨⟨TopologicalSpace.ext_iff.mpr fun W => ?_⟩, ?_⟩
      · change IsOpen W ↔ IsOpen (h_C ⁻¹' W)
        rw [isOpen_iff_preimage_of_isQuotientMap D_X.proj_isQuotientMap,
          isOpen_iff_preimage_of_isQuotientMap hcomp_quot]
        rfl
      · intro q
        obtain ⟨x, rfl⟩ := hcomp_quot.surjective q
        exact ⟨D_X.proj x, rfl⟩
    let U_X : Set D_X.QuotSpace := D_X.proj '' U
    have hU_X_pre : D_X.proj ⁻¹' U_X = U := by
      ext x
      constructor
      · rintro ⟨u, huU, hux⟩
        have hrel := D_X.proj_eq_iff.mp hux
        rcases (singletonDecomp_rel_iff C).mp hrel with rfl | ⟨_, hxC⟩
        · exact huU
        · exact hCU hxC
      · intro hxU
        exact ⟨x, hxU, rfl⟩
    have hU_X_open : IsOpen U_X := by
      rw [D_X.isOpen_iff_preimage, hU_X_pre]
      exact hU
    have hU_X_sat : h_C ⁻¹' (h_C '' U_X) = U_X := by
      ext q
      obtain ⟨x, rfl⟩ := D_X.proj_surjective q
      constructor
      · rintro ⟨_, ⟨u, huU, rfl⟩, hux⟩
        have hrel := D_Y.proj_eq_iff.mp hux
        have hx_hU : h x ∈ h '' U := by
          rcases (singletonDecomp_rel_iff (h '' C)).mp hrel with hEq | ⟨_, ⟨c, hcC, hxc⟩⟩
          · exact ⟨u, huU, hEq⟩
          · exact ⟨c, hCU hcC, hxc⟩
        have hxU : x ∈ U := hsat ▸ hx_hU
        exact ⟨x, hxU, rfl⟩
      · intro hq
        exact ⟨D_X.proj x, hq, rfl⟩
    have hU_X_inj : Set.InjOn h_C U_X := by
      rintro _ ⟨x₁, hx₁U, rfl⟩ _ ⟨x₂, hx₂U, rfl⟩ hEq
      have hrel := D_Y.proj_eq_iff.mp hEq
      rcases (singletonDecomp_rel_iff (h '' C)).mp hrel with hh_eq | ⟨hx₁', hx₂'⟩
      · rw [hinj hx₁U hx₂U hh_eq]
      · have hx₁C : x₁ ∈ C := by
          rw [← preimage_image_of_saturated_injOn hsat hinj hCU]
          exact hx₁'
        have hx₂C : x₂ ∈ C := by
          rw [← preimage_image_of_saturated_injOn hsat hinj hCU]
          exact hx₂'
        exact D_X.proj_eq_iff.mpr ((singletonDecomp_rel_iff C).mpr (Or.inr ⟨hx₁C, hx₂C⟩))
    have hsub : D_X.proj '' F i.castSucc ⊆ U_X :=
      Set.image_mono (hF_sub_U i.castSucc)
    have htrans := (hFstar i).of_saturated_injOn hh_C_quot hU_X_open hU_X_sat hU_X_inj hsub
    have himg : h_C '' (D_X.proj '' F i.castSucc) = D_Y.proj '' F' i.castSucc := by
      ext q
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨h x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨D_X.proj x, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg] at htrans
    exact htrans

/-! ## Section 4: Starlike-Equivalent Shrinking Lemma (MOR Lemma 3.2) -/

/-- **MOR Lemma 3.2 / BKKPR Lemma 9.14**: Given a starlike-equivalent set `E` in a compact metric
space `X`, an open neighborhood `U ⊇ E`, a null pairwise-disjoint collection `T` of closed sets
disjoint from `E`, and `ε > 0`, there is a homeomorphism `h : X ≃ₜ X` fixing `Uᶜ` pointwise such
that `diam(h(E)) < ε` and for every `S ∈ T`, either `diam(h(S)) < ε` or `h` fixes `S` pointwise. -/
theorem starlikeEquiv_shrinking_lemma
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {E U : Set X} (hE : IsStarlikeEquiv E) (hU : IsOpen U) (hEU : E ⊆ U)
    {T : Set (Set X)}
    (hT_closed : ∀ S ∈ T, IsClosed S)
    (hT_disj : ∀ S ∈ T, Disjoint S E)
    (hT_pw : T.PairwiseDisjoint id)
    (hT_null : IsNullCollection T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x, x ∉ U → h x = x) ∧
      Metric.diam (h '' E) < ε ∧
      ∀ S ∈ T, Metric.diam (h '' S) < ε ∨ ∀ x ∈ S, h x = x := by
  rcases hE with ⟨o, hoE⟩
  have hE_compact : IsCompact E := hoE.isCompact
  obtain ⟨ho, n, N, f, hE_int, hNU, hN_closed, hf_emb, hf_open, hf_range, hf_star⟩ :=
    hoE.shrink_nhd hU hEU
  -- Build the null USC decomposition `insert E T` to obtain a `T`-saturated open `V ⊆ interior N`.
  let D' : Decomposition X :=
    { elements := insert E T
      pairwiseDisjoint := by
        intro A hA B hB hAB
        rcases hA with rfl | hAT
        · rcases hB with rfl | hBT
          · exact (hAB rfl).elim
          · exact (hT_disj B hBT).symm
        · rcases hB with rfl | hBT
          · exact hT_disj A hAT
          · exact hT_pw hAT hBT hAB }
  have hD'_null : IsNullCollection D'.elements := by
    intro η hη
    refine ((hT_null η hη).insert E).subset ?_
    rintro S ⟨rfl | hST, hdiam⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hST, hdiam⟩
  have hD'_compact : ∀ S ∈ D'.elements, IsCompact S := by
    rintro S (rfl | hST)
    · exact hE_compact
    · exact (hT_closed S hST).isCompact
  have hD'_usc : D'.IsUSC := D'.isUSC_of_isNull hD'_null hD'_compact
  let V : Set X := D'.saturatedInterior (interior N)
  have hV_open : IsOpen V := hD'_usc.2 (interior N) isOpen_interior
  have hV_sub_int : V ⊆ interior N := D'.saturatedInterior_subset (interior N)
  have hV_sub_N : V ⊆ N := hV_sub_int.trans interior_subset
  have hEV : E ⊆ V := by
    intro x hxE
    rw [D'.mem_saturatedInterior_iff, D'.preimage_proj_singleton_of_mem (Set.mem_insert E T) hxE]
    exact hE_int
  have hV_sat : ∀ S ∈ T, S ⊆ V ∨ Disjoint S V := by
    intro S hST
    by_cases hne : (S ∩ V).Nonempty
    · left
      rcases hne with ⟨x, hxS, hxV⟩
      have hS_int : S ⊆ interior N := by
        have hfib := (D'.mem_saturatedInterior_iff).mp hxV
        rwa [D'.preimage_proj_singleton_of_mem (Set.mem_insert_of_mem E hST) hxS] at hfib
      intro y hyS
      rw [D'.mem_saturatedInterior_iff,
        D'.preimage_proj_singleton_of_mem (Set.mem_insert_of_mem E hST) hyS]
      exact hS_int
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  -- Uniform continuity of `f` and `f⁻¹` on the compact set `N` and its compact image `N_img`.
  classical
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN_closed.isCompact
  let N_img : Set (Euc n) := Set.range f
  have hN_img_compact : IsCompact N_img := isCompact_range hf_emb.continuous
  have : CompactSpace N_img := isCompact_iff_compactSpace.mp hN_img_compact
  let e_f : N ≃ₜ N_img :=
    (hf_emb.continuous.subtype_mk Set.mem_range_self).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun x : N => (⟨f x, ⟨x, rfl⟩⟩ : N_img))
        ⟨fun _ _ h => hf_emb.injective (congrArg Subtype.val h),
         fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf_emb.continuous
  have hfinv_uc : UniformContinuous (fun y : N_img => (e_f.symm y : X)) :=
    CompactSpace.uniformContinuous_of_continuous
      (continuous_subtype_val.comp e_f.symm.continuous)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    Metric.uniformContinuous_iff.mp hfinv_uc (ε / 2) (half_pos hε)
  -- Translate the Euclidean shrinking problem via `f`.
  let T_in : Set (Set X) := {S ∈ T | S ⊆ V}
  let T_euc : Set (Set (Euc n)) := (fun S : Set X => f '' (((↑) : N → X) ⁻¹' S)) '' T_in
  let E_euc : Set (Euc n) := f '' (((↑) : N → X) ⁻¹' E)
  let V_euc : Set (Euc n) := f '' (((↑) : N → X) ⁻¹' V)
  have hV_euc_open : IsOpen V_euc :=
    isOpen_image_of_subset_interior hf_emb hf_open hV_open hV_sub_int
  have hEV_euc : E_euc ⊆ V_euc := Set.image_mono (Set.preimage_mono hEV)
  have hV_euc_ball : V_euc ⊆ OpenUnitBall n := by
    rintro _ ⟨x, _, rfl⟩
    exact hf_range ⟨x, rfl⟩
  have hT_euc_closed : ∀ S' ∈ T_euc, IsClosed S' := by
    rintro _ ⟨S, ⟨hST, _⟩, rfl⟩
    have hpre_compact : IsCompact (((↑) : N → X) ⁻¹' S) :=
      ((hT_closed S hST).preimage continuous_subtype_val).isCompact
    exact (hpre_compact.image hf_emb.continuous).isClosed
  have hT_euc_disj : ∀ S' ∈ T_euc, Disjoint S' E_euc := by
    rintro _ ⟨S, ⟨hST, _⟩, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxS, rfl⟩ ⟨y, hyE, hxy⟩
    have hEq : x = y := hf_emb.injective hxy.symm
    subst hEq
    exact Set.disjoint_left.mp (hT_disj S hST) hxS hyE
  have hT_euc_null : ∀ η > 0, {S' ∈ T_euc | η < Metric.diam S'}.Finite := by
    let T_N : Set (Set N) := (fun S : Set X => ((↑) : N → X) ⁻¹' S) '' T_in
    have hT_N_null : IsNullCollection T_N := by
      intro η hη
      have hTin_null : IsNullCollection T_in := hT_null.mono fun _ h => h.1
      refine ((hTin_null η hη).image (fun S : Set X => ((↑) : N → X) ⁻¹' S)).subset ?_
      rintro A ⟨⟨S, hS_in, rfl⟩, hdiam⟩
      refine ⟨S, ⟨hS_in, ?_⟩, rfl⟩
      have himg : ((↑) : N → X) '' (((↑) : N → X) ⁻¹' S) = S := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hx; exact ⟨⟨x, hV_sub_N (hS_in.2 hx)⟩, hx, rfl⟩
      have hdeq : Metric.diam (((↑) : N → X) ⁻¹' S) = Metric.diam S := by
        rw [← (isometry_subtype_coe (s := N)).diam_image, himg]
      rwa [← hdeq]
    have hT_N_bdd : ∀ A ∈ T_N, Bornology.IsBounded A := fun _ _ =>
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    have hcomp : T_euc = (fun A => f '' A) '' T_N := by
      ext S'
      simp only [T_euc, T_N, Set.mem_image]
      constructor
      · rintro ⟨S, hS, rfl⟩
        exact ⟨((↑) : N → X) ⁻¹' S, ⟨S, hS, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        exact ⟨S, hS, rfl⟩
    rw [hcomp]
    exact hT_N_null.image_of_uniformContinuous hf_uc hT_N_bdd
  -- Apply the Euclidean starlike shrinking lemma (MOR Lemma 3.1).
  obtain ⟨h₀, hh₀_fix, hh₀_E, hh₀_T⟩ :=
    starlike_shrinking_lemma hf_star hV_euc_open hEV_euc hV_euc_ball
      hT_euc_closed hT_euc_disj hT_euc_null hδ_pos
  -- Restrict `h₀` to `N_img`, pull back to `N`, and paste with `id` outside `V`.
  have hiff_Nimg : ∀ y : Euc n, y ∈ N_img ↔ h₀ y ∈ N_img := by
    intro y
    have hV_sub_Nimg : V_euc ⊆ N_img := by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    constructor
    · intro hy
      by_contra hnot
      have hfix : h₀ (h₀ y) = h₀ y := hh₀_fix (h₀ y) fun hv => hnot (hV_sub_Nimg hv)
      rw [h₀.injective hfix] at hnot
      exact hnot hy
    · intro hhy
      by_contra hnot
      have hfix : h₀ y = y := hh₀_fix y fun hv => hnot (hV_sub_Nimg hv)
      exact hnot (hfix ▸ hhy)
  let h₀_sub : N_img ≃ₜ N_img := h₀.subtype hiff_Nimg
  let h_N : N ≃ₜ N := (e_f.trans h₀_sub).trans e_f.symm
  have hh_N_f : ∀ x : N, f (h_N x) = h₀ (f x) := fun x => by
    have h1 : e_f (h_N x) = h₀_sub (e_f x) := e_f.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hh_N_fix_outside_V : ∀ x : N, x.1 ∉ V → h_N x = x := by
    intro x hxV
    have hfx : f x ∉ V_euc := by
      rintro ⟨z, hzV, hfz⟩
      have hEq : z = x := hf_emb.injective hfz
      exact hxV (hEq ▸ hzV)
    apply hf_emb.injective
    rw [hh_N_f x, hh₀_fix (f x) hfx]
  let hFun : X → X := fun x => if hx : x ∈ N then (h_N ⟨x, hx⟩).1 else x
  let hInv : X → X := fun x => if hx : x ∈ N then (h_N.symm ⟨x, hx⟩).1 else x
  have hFun_left : Function.LeftInverse hInv hFun := fun x => by
    by_cases hx : x ∈ N
    · simp only [hFun, hInv, dite_eq_left hx, (h_N ⟨x, hx⟩).2, ↓reduceDIte, Subtype.coe_eta,
        Homeomorph.symm_apply_apply]
    · simp only [hFun, hInv, dite_eq_right hx]
  have hFun_right : Function.RightInverse hInv hFun := fun x => by
    by_cases hx : x ∈ N
    · simp only [hFun, hInv, dite_eq_left hx, (h_N.symm ⟨x, hx⟩).2, ↓reduceDIte, Subtype.coe_eta,
        Homeomorph.apply_symm_apply]
    · simp only [hFun, hInv, dite_eq_right hx]
  have hFun_eq_on_Vc : ∀ x ∈ Vᶜ, hFun x = x := by
    intro x hxV
    by_cases hxN : x ∈ N
    · simp only [hFun, dite_eq_left hxN]
      exact congrArg Subtype.val (hh_N_fix_outside_V ⟨x, hxN⟩ hxV)
    · simp only [hFun, dite_eq_right hxN]
  have hFun_cont : Continuous hFun := by
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set X) = N ∪ Vᶜ := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hxV : x ∈ V
      · exact Or.inl (hV_sub_N hxV)
      · exact Or.inr hxV
    rw [huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hN_closed hV_open.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hrestrict : N.domRestrict hFun = fun x : N => (h_N x).1 := by
        ext x
        simp [Set.domRestrict, hFun, x.2]
      rw [hrestrict]
      exact continuous_subtype_val.comp h_N.continuous
    · exact continuousOn_id.congr hFun_eq_on_Vc
  let h : X ≃ₜ X := hFun_cont.homeoOfEquivCompactToT2
    (f := ⟨hFun, hInv, hFun_left, hFun_right⟩)
  -- Helper: small Euclidean diameter of `h₀ '' (f(A))` implies `Metric.diam (h '' A) < ε`.
  have hdiam_pullback : ∀ A : Set X, A ⊆ N →
      Metric.diam (h₀ '' (f '' (((↑) : N → X) ⁻¹' A))) < δ →
      Metric.diam (h '' A) < ε := by
    intro A hAN hdiam
    have hbdd : Bornology.IsBounded (h₀ '' (f '' (((↑) : N → X) ⁻¹' A))) := by
      have hsub : h₀ '' (f '' (((↑) : N → X) ⁻¹' A)) ⊆ N_img := by
        rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
        exact (hiff_Nimg (f x)).mp ⟨x, rfl⟩
      exact hN_img_compact.isBounded.subset hsub
    have hle : Metric.diam (h '' A) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩
      have hxN : x ∈ N := hAN hxA
      have hyN : y ∈ N := hAN hyA
      let x' : N := h_N ⟨x, hxN⟩
      let y' : N := h_N ⟨y, hyN⟩
      have hdist_f : dist (e_f x') (e_f y') < δ := by
        change dist (f x') (f y') < δ
        rw [hh_N_f ⟨x, hxN⟩, hh_N_f ⟨y, hyN⟩]
        exact lt_of_le_of_lt
          (Metric.dist_le_diam_of_mem hbdd
            ⟨f ⟨x, hxN⟩, ⟨⟨x, hxN⟩, hxA, rfl⟩, rfl⟩
            ⟨f ⟨y, hyN⟩, ⟨⟨y, hyN⟩, hyA, rfl⟩, rfl⟩)
          hdiam
      have hdist_X : dist (e_f.symm (e_f x') : X) (e_f.symm (e_f y') : X) < ε / 2 :=
        hδ_uc hdist_f
      simp only [Homeomorph.symm_apply_apply] at hdist_X
      have hhx : h x = x'.1 := by change hFun x = _; simp [hFun, hxN, x']
      have hhy : h y = y'.1 := by change hFun y = _; simp [hFun, hyN, y']
      rw [hhx, hhy]
      exact le_of_lt hdist_X
    exact lt_of_le_of_lt hle (half_lt_self hε)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x hxU
    exact hFun_eq_on_Vc x fun hxV => hxU (hNU (hV_sub_N hxV))
  · exact hdiam_pullback E (hE_int.trans interior_subset) hh₀_E
  · intro S hST
    rcases hV_sat S hST with hSV | hdisj
    · rcases hh₀_T (f '' (((↑) : N → X) ⁻¹' S)) ⟨S, ⟨hST, hSV⟩, rfl⟩ with hdiamS | hfixS
      · exact Or.inl (hdiam_pullback S (hSV.trans hV_sub_N) hdiamS)
      · right
        intro x hxS
        have hxN : x ∈ N := hV_sub_N (hSV hxS)
        change hFun x = x
        simp only [hFun, dite_eq_left hxN]
        have hEq : h_N ⟨x, hxN⟩ = ⟨x, hxN⟩ := by
          apply hf_emb.injective
          rw [hh_N_f ⟨x, hxN⟩]
          exact hfixS (f ⟨x, hxN⟩) ⟨⟨x, hxN⟩, hxS, rfl⟩
        exact congrArg Subtype.val hEq
    · right
      intro x hxS
      exact hFun_eq_on_Vc x (Set.disjoint_left.mp hdisj hxS)

/-! ## Section 5: Null Starlike-Equivalent Decompositions Shrink (MOR Theorem 3.3) -/

/-- Composing a finite family of homeomorphisms with pairwise disjoint supports `W i`. -/
private lemma comp_disjoint_support {X : Type*} [TopologicalSpace X] :
    ∀ {k : ℕ} (W : Fin k → Set X) (_hW : Pairwise (fun i j => Disjoint (W i) (W j)))
      (h : Fin k → (X ≃ₜ X)) (_hfix : ∀ i x, x ∉ W i → h i x = x),
      ∃ H : X ≃ₜ X,
        (∀ i x, x ∈ W i → H x = h i x) ∧
        (∀ x, (∀ i, x ∉ W i) → H x = x)
  | 0, _, _, _, _ =>
    ⟨Homeomorph.refl X, fun i => Fin.elim0 i, fun _ _ => rfl⟩
  | k + 1, W, hW, h, hfix => by
    obtain ⟨H', hH'_in, hH'_out⟩ :=
      comp_disjoint_support (fun j : Fin k => W j.castSucc)
        (fun i j hij => hW (fun hEq => hij (Fin.castSucc_inj.mp hEq)))
        (fun j : Fin k => h j.castSucc)
        (fun j x hx => hfix j.castSucc x hx)
    let last := Fin.last k
    let H : X ≃ₜ X := H'.trans (h last)
    refine ⟨H, ?_, ?_⟩
    · intro i x hx
      refine Fin.lastCases ?_ ?_ i hx
      · intro hx_last
        have hx_not_prev : ∀ j : Fin k, x ∉ W j.castSucc := fun j hj =>
          Set.disjoint_left.mp (hW (Fin.castSucc_lt_last j).ne) hj hx_last
        change h last (H' x) = h last x
        rw [hH'_out x hx_not_prev]
      · intro j hx_j
        change h last (H' x) = h j.castSucc x
        rw [hH'_in j x hx_j]
        have hmem_Wj : h j.castSucc x ∈ W j.castSucc := by
          by_contra hnot
          have hfx := hfix j.castSucc (h j.castSucc x) hnot
          rw [(h j.castSucc).injective hfx] at hnot
          exact hnot hx_j
        have hnot_last : h j.castSucc x ∉ W last :=
          Set.disjoint_left.mp (hW (Fin.castSucc_lt_last j).ne) hmem_Wj
        exact hfix last (h j.castSucc x) hnot_last
    · intro x hx
      change h last (H' x) = x
      rw [hH'_out x fun j => hx j.castSucc]
      exact hfix last x (hx last)

/-- Positive number strictly below `ε` and every value of a finite positive family. -/
private lemma exists_pos_lt_fin :
    ∀ {k : ℕ} (f : Fin k → ℝ) (_hf : ∀ i, 0 < f i) {ε : ℝ} (_hε : 0 < ε),
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ i, r < f i
  | 0, _, _, ε, hε => ⟨ε / 2, half_pos hε, half_lt_self hε, fun i => Fin.elim0 i⟩
  | k + 1, f, hf, ε, hε => by
    obtain ⟨r', hr'_pos, hr'_lt, hr'_all⟩ :=
      exists_pos_lt_fin (fun j : Fin k => f j.castSucc) (fun j => hf j.castSucc) hε
    let r : ℝ := min r' (f (Fin.last k) / 2)
    have hr_pos : 0 < r := lt_min hr'_pos (half_pos (hf (Fin.last k)))
    refine ⟨r, hr_pos, lt_of_le_of_lt (min_le_left _ _) hr'_lt, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hf (Fin.last k)))
    · intro j
      exact lt_of_le_of_lt (min_le_left _ _) (hr'_all j)

/-- If every nontrivial decomposition element lies in `U`, then `U` is `D`-saturated. -/
lemma preimage_proj_image_eq_of_nontrivial_subset {X : Type*} (D : Decomposition X) {U : Set X}
    (hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ U) :
    D.proj ⁻¹' (D.proj '' U) = U := by
  ext x
  constructor
  · rintro ⟨u, huU, hux⟩
    rcases D.proj_eq_iff.mp hux with rfl | ⟨Δ, hΔ, huΔ, hxΔ⟩
    · exact huU
    · by_cases hEq : u = x
      · exact hEq ▸ huU
      · exact hDU Δ hΔ ⟨u, huΔ, x, hxΔ, hEq⟩ hxΔ
  · intro hxU
    exact ⟨x, hxU, rfl⟩

lemma image_proj_compl_eq_of_nontrivial_subset {X : Type*} (D : Decomposition X) {U : Set X}
    (hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ U) :
    D.proj '' Uᶜ = (D.proj '' U)ᶜ := by
  have hsat := preimage_proj_image_eq_of_nontrivial_subset D hDU
  ext q
  obtain ⟨x, rfl⟩ := D.proj_surjective q
  constructor
  · rintro ⟨y, hyUc, hyx⟩ hxU
    have hxU' : x ∈ U := by
      rw [← hsat]
      exact hxU
    have hyU' : y ∈ U := by
      rw [← hsat]
      exact ⟨x, hxU', hyx.symm⟩
    exact hyUc hyU'
  · intro hnot
    refine ⟨x, fun hxU => hnot ⟨x, hxU, rfl⟩, rfl⟩

lemma isOpen_image_proj_of_nontrivial_subset {X : Type*} [TopologicalSpace X] (D : Decomposition X)
    {U : Set X} (hU : IsOpen U) (hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ U) :
    IsOpen (D.proj '' U) := by
  rw [D.isOpen_iff_preimage, preimage_proj_image_eq_of_nontrivial_subset D hDU]
  exact hU

/-- **MOR Theorem 3.3 / BKKPR Theorem 9.15**: Any null decomposition of a compact metric space `X`
consisting of starlike-equivalent sets, with all nonsingleton elements lying in an open set `U`,
shrinks rel `Uᶜ`. -/
theorem null_starlikeEquiv_shrinks
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (D : Decomposition X)
    (hnull : IsNullCollection D.elements)
    (hstar : ∀ Δ ∈ D.elements, IsStarlikeEquiv Δ)
    {U : Set X} (hU : IsOpen U)
    (hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ U)
    (m : MetricSpace D.QuotSpace)
    (hm : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace D.QuotSpace)) :
    @ApproximableByHomeomorphsRel X D.QuotSpace _ (m.replaceTopology hm.symm)
      ⟨D.proj, D.proj_continuous⟩ Uᶜ := by
  have hK : ∀ Δ ∈ D.elements, IsCompact Δ := fun Δ hΔ => (hstar Δ hΔ).isCompact
  have hUSC : D.IsUSC := D.isUSC_of_isNull hnull hK
  rw [bing_shrinking_decomposition D hUSC m hm Uᶜ]
  intro ε hε
  let m' : MetricSpace D.QuotSpace := m.replaceTopology hm.symm
  have hU_img_open : IsOpen (D.proj '' U) :=
    isOpen_image_proj_of_nontrivial_subset D hU hDU
  -- Enumerate the finitely many decomposition elements with `ε ≤ diam Δ`.
  let big : Set (Set X) := {Δ ∈ D.elements | ε ≤ Metric.diam Δ}
  have hbig_fin : big.Finite := hnull.finite_ge hε
  have : Fintype big := hbig_fin.fintype
  let e : Fin (Fintype.card big) ≃ big := (Fintype.equivFin big).symm
  let k : ℕ := Fintype.card big
  let Δ_ : Fin k → Set X := fun i => (e i).1
  have hΔ_mem : ∀ i : Fin k, Δ_ i ∈ D.elements := fun i => (e i).2.1
  have hΔ_diam : ∀ i : Fin k, ε ≤ Metric.diam (Δ_ i) := fun i => (e i).2.2
  have hΔ_nontriv : ∀ i : Fin k, (Δ_ i).Nontrivial := by
    intro i
    by_contra hnot
    have hsub : (Δ_ i).Subsingleton := Set.not_nontrivial_iff.mp hnot
    have h0 : Metric.diam (Δ_ i) = 0 := Metric.diam_subsingleton hsub
    linarith [hΔ_diam i]
  have hΔ_sub_U : ∀ i : Fin k, Δ_ i ⊆ U := fun i => hDU (Δ_ i) (hΔ_mem i) (hΔ_nontriv i)
  have hΔ_ne : ∀ i : Fin k, (Δ_ i).Nonempty := fun i => (hΔ_nontriv i).nonempty
  let x_ : Fin k → X := fun i => (hΔ_ne i).some
  have hx_mem : ∀ i : Fin k, x_ i ∈ Δ_ i := fun i => (hΔ_ne i).some_mem
  let q_ : Fin k → D.QuotSpace := fun i => D.proj (x_ i)
  have hq_eq : ∀ i : Fin k, ∀ x ∈ Δ_ i, D.proj x = q_ i := fun i x hx =>
    D.proj_eq_iff.mpr (Or.inr ⟨Δ_ i, hΔ_mem i, hx, hx_mem i⟩)
  have hq_inj : Function.Injective q_ := by
    intro i j hij
    have hrel := D.proj_eq_iff.mp hij
    have hΔeq : Δ_ i = Δ_ j := by
      rcases hrel with hEq | ⟨Δ, hΔ, hxi, hxj⟩
      · by_contra hne
        exact Set.disjoint_left.mp (D.pairwiseDisjoint (hΔ_mem i) (hΔ_mem j) hne)
          (hx_mem i) (hEq ▸ hx_mem j)
      · have h1 : Δ = Δ_ i := by
          by_contra hne
          exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ (hΔ_mem i) hne) hxi (hx_mem i)
        have h2 : Δ = Δ_ j := by
          by_contra hne
          exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ (hΔ_mem j) hne) hxj (hx_mem j)
        exact h1.symm.trans h2
    exact e.injective (Subtype.ext hΔeq)
  -- Choose pairwise disjoint `ε`-small open balls `Wbar i` around `q_ i` inside `D.proj '' U`.
  have hrad_U : ∀ i : Fin k, ∃ r > 0,
      @Metric.ball D.QuotSpace m'.toPseudoMetricSpace (q_ i) r ⊆ D.proj '' U := fun i => by
    have hqU : q_ i ∈ D.proj '' U := ⟨x_ i, hΔ_sub_U i (hx_mem i), rfl⟩
    exact (@Metric.isOpen_iff D.QuotSpace m'.toPseudoMetricSpace _).mp hU_img_open (q_ i) hqU
  let rU : Fin k → ℝ := fun i => Classical.choose (hrad_U i)
  have hrU_pos : ∀ i, 0 < rU i := fun i => (Classical.choose_spec (hrad_U i)).1
  have hrU_sub : ∀ i, @Metric.ball D.QuotSpace m'.toPseudoMetricSpace (q_ i) (rU i) ⊆
      D.proj '' U := fun i => (Classical.choose_spec (hrad_U i)).2
  let pairEquiv : Fin (k * k) ≃ Fin k × Fin k := finProdFinEquiv.symm
  let rPair : Fin (k * k) → ℝ := fun p =>
    let ij := pairEquiv p
    if ij.1 = ij.2 then 1 else @dist D.QuotSpace m'.toDist (q_ ij.1) (q_ ij.2) / 2
  have hrPair_pos : ∀ p, 0 < rPair p := fun p => by
    dsimp [rPair]
    split_ifs with hEq
    · exact one_pos
    · exact half_pos ((@dist_pos D.QuotSpace m' _ _).mpr fun hq => hEq (hq_inj hq))
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_U⟩ := exists_pos_lt_fin rU hrU_pos (half_pos hε)
  obtain ⟨r, hr_pos, hr_lt_r₁, hr_pair⟩ := exists_pos_lt_fin rPair hrPair_pos hr₁_pos
  have hr_half : r < ε / 2 := lt_trans hr_lt_r₁ hr₁_lt
  let Wbar : Fin k → Set D.QuotSpace :=
    fun i => @Metric.ball D.QuotSpace m'.toPseudoMetricSpace (q_ i) r
  let W : Fin k → Set X := fun i => D.proj ⁻¹' Wbar i
  have hW_open : ∀ i, IsOpen (W i) := fun i =>
    (@Metric.isOpen_ball D.QuotSpace m'.toPseudoMetricSpace (q_ i) r).preimage D.proj_continuous
  have hW_sub_U : ∀ i, W i ⊆ U := by
    intro i x hx
    have hx' : D.proj x ∈ D.proj '' U :=
      hrU_sub i (lt_trans (show @dist D.QuotSpace m'.toDist (D.proj x) (q_ i) < r from hx)
        (lt_trans hr_lt_r₁ (hr₁_U i)))
    rwa [← preimage_proj_image_eq_of_nontrivial_subset D hDU]
  have hΔ_sub_W : ∀ i, Δ_ i ⊆ W i := by
    intro i x hx
    show @dist D.QuotSpace m'.toDist (D.proj x) (q_ i) < r
    rw [hq_eq i x hx, @dist_self D.QuotSpace m'.toPseudoMetricSpace]
    exact hr_pos
  have hWbar_disj : Pairwise (fun i j => Disjoint (Wbar i) (Wbar j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    have h1 : @dist D.QuotSpace m'.toDist q (q_ i) < r := hqi
    have h2 : @dist D.QuotSpace m'.toDist q (q_ j) < r := hqj
    have hpair := hr_pair (pairEquiv.symm (i, j))
    have hpair' : r < @dist D.QuotSpace m'.toDist (q_ i) (q_ j) / 2 := by
      simpa [rPair, hij] using hpair
    have htri : @dist D.QuotSpace m'.toDist (q_ i) (q_ j) ≤
        @dist D.QuotSpace m'.toDist (q_ i) q + @dist D.QuotSpace m'.toDist q (q_ j) :=
      @dist_triangle D.QuotSpace m'.toPseudoMetricSpace _ _ _
    rw [@dist_comm D.QuotSpace m'.toPseudoMetricSpace (q_ i) q] at htri
    linarith
  have hW_disj : Pairwise (fun i j => Disjoint (W i) (W j)) := fun i j hij =>
    (hWbar_disj hij).preimage D.proj
  -- Apply `starlikeEquiv_shrinking_lemma` independently inside each saturated open set `W i`.
  have hshrink_i : ∀ i : Fin k, ∃ h : X ≃ₜ X,
      (∀ x, x ∉ W i → h x = x) ∧
      Metric.diam (h '' Δ_ i) < ε ∧
      ∀ S ∈ D.elements \ {Δ_ i}, Metric.diam (h '' S) < ε ∨ ∀ x ∈ S, h x = x := fun i =>
    starlikeEquiv_shrinking_lemma (hstar (Δ_ i) (hΔ_mem i)) (hW_open i) (hΔ_sub_W i)
      (fun S hS => (hK S (by exact hS.1)).isClosed)
      (fun S hS => D.pairwiseDisjoint (by exact hS.1) (hΔ_mem i) (by exact hS.2))
      (D.pairwiseDisjoint.subset Set.sdiff_subset)
      (hnull.mono Set.sdiff_subset)
      hε
  let h_ : Fin k → (X ≃ₜ X) := fun i => Classical.choose (hshrink_i i)
  have hh_fix : ∀ i x, x ∉ W i → h_ i x = x := fun i => (Classical.choose_spec (hshrink_i i)).1
  have hh_diam : ∀ i, Metric.diam (h_ i '' Δ_ i) < ε :=
    fun i => (Classical.choose_spec (hshrink_i i)).2.1
  have hh_other : ∀ i, ∀ S ∈ D.elements \ {Δ_ i},
      Metric.diam (h_ i '' S) < ε ∨ ∀ x ∈ S, h_ i x = x :=
    fun i => (Classical.choose_spec (hshrink_i i)).2.2
  -- Compose the disjointly supported shrinking homeomorphisms.
  obtain ⟨H, hH_in, hH_out⟩ := comp_disjoint_support W hW_disj h_ hh_fix
  refine ⟨H, ?_, ?_, ?_⟩
  · -- Condition 1: `H` fixes `Uᶜ` pointwise.
    intro x hxUc
    exact hH_out x fun i hxW => hxUc (hW_sub_U i hxW)
  · -- Condition 2: `H` moves `D.proj` by less than `ε`.
    intro x
    by_cases hmem : ∃ i : Fin k, x ∈ W i
    · rcases hmem with ⟨i, hxW⟩
      have hHx : H x = h_ i x := hH_in i x hxW
      have hHxW : H x ∈ W i := by
        rw [hHx]
        by_contra hnot
        have hfx := hh_fix i (h_ i x) hnot
        rw [(h_ i).injective hfx] at hnot
        exact hnot hxW
      have h1 : @dist D.QuotSpace m.toDist (D.proj x) (q_ i) < r := hxW
      have h2 : @dist D.QuotSpace m.toDist (D.proj (H x)) (q_ i) < r := hHxW
      have htri : @dist D.QuotSpace m.toDist (D.proj x) (D.proj (H x)) ≤
          @dist D.QuotSpace m.toDist (D.proj x) (q_ i) +
            @dist D.QuotSpace m.toDist (q_ i) (D.proj (H x)) :=
        @dist_triangle D.QuotSpace m.toPseudoMetricSpace _ _ _
      rw [@dist_comm D.QuotSpace m.toPseudoMetricSpace (q_ i) (D.proj (H x))] at htri
      linarith
    · push Not at hmem
      rw [hH_out x hmem, @dist_self D.QuotSpace m.toPseudoMetricSpace]
      exact hε
  · -- Condition 3: every `Δ ∈ D.elements` has `Metric.diam (H '' Δ) < ε`.
    intro Δ hΔ
    by_cases hbig : ε ≤ Metric.diam Δ
    · let i : Fin k := e.symm ⟨Δ, hΔ, hbig⟩
      have hΔ_eq : Δ_ i = Δ := congrArg Subtype.val (e.apply_symm_apply ⟨Δ, hΔ, hbig⟩)
      have himg : H '' Δ = h_ i '' Δ_ i := by
        rw [hΔ_eq]
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, (hH_in i x (hΔ_sub_W i (hΔ_eq.symm ▸ hx))).symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, hH_in i x (hΔ_sub_W i (hΔ_eq.symm ▸ hx))⟩
      rw [himg]
      exact hh_diam i
    · have hlt : Metric.diam Δ < ε := lt_of_not_ge hbig
      by_cases hmeet : ∃ i : Fin k, (Δ ∩ W i).Nonempty
      · rcases hmeet with ⟨i, x₀, hx₀Δ, hx₀W⟩
        -- Because `W i = D.proj ⁻¹' Wbar i` is `D`-saturated, `Δ ⊆ W i`.
        have hΔ_sub_Wi : Δ ⊆ W i := by
          intro x hxΔ
          have hproj : D.proj x = D.proj x₀ :=
            D.proj_eq_iff.mpr (Or.inr ⟨Δ, hΔ, hxΔ, hx₀Δ⟩)
          change D.proj x ∈ Wbar i
          rw [hproj]
          exact hx₀W
        have hΔ_ne_i : Δ ≠ Δ_ i := fun hEq => hbig (hEq ▸ hΔ_diam i)
        have himg : H '' Δ = h_ i '' Δ := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, (hH_in i x (hΔ_sub_Wi hx)).symm⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, hH_in i x (hΔ_sub_Wi hx)⟩
        rw [himg]
        rcases hh_other i Δ ⟨hΔ, hΔ_ne_i⟩ with hdiam | hfix
        · exact hdiam
        · have heq : h_ i '' Δ = Δ := by
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩; rwa [hfix x hx]
            · intro hy; exact ⟨y, hy, hfix y hy⟩
          rw [heq]
          exact hlt
      · push Not at hmeet
        have heq : H '' Δ = Δ := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hnot : ∀ i, x ∉ W i := fun i hxW => by
              have hmem : x ∈ Δ ∩ W i := ⟨hx, hxW⟩
              rw [hmeet i] at hmem
              exact hmem
            rwa [hH_out x hnot]
          · intro hy
            have hnot : ∀ i, y ∉ W i := fun i hyW => by
              have hmem : y ∈ Δ ∩ W i := ⟨hy, hyW⟩
              rw [hmeet i] at hmem
              exact hmem
            exact ⟨y, hy, hH_out y hnot⟩
        rw [heq]
        exact hlt

/-! ## Section 6: Main Theorem (MOR Theorem 1.1 / BKKPR Theorem 9.16) -/

/-- A homeomorphism between compact metric spaces is trivially approximable by homeomorphisms rel
any subset. -/
private lemma approximableByHomeomorphsRel_homeomorph
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (φ : X ≃ₜ Y) (A : Set X) :
    ApproximableByHomeomorphsRel ⟨φ, φ.continuous⟩ A := fun ε hε =>
  ⟨φ, fun _ _ => rfl, fun x => by simpa using hε⟩

/-- **MOR Main Theorem 1.1 / BKKPR Theorem 9.16**: Let `D` be a null, recursively
starlike-equivalent decomposition of filtration length `N` of a compact metric space `X`, and let
`U ⊆ X` be an open set containing all nonsingleton elements of `D`. Then for any compatible metric
`m` on `D.QuotSpace`, the quotient projection `D.proj : X → D.QuotSpace` is approximable by
homeomorphisms rel `Uᶜ`. -/
theorem null_recursivelyStarlikeEquiv_shrinks
    (N : ℕ) :
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X]
      (D : Decomposition X)
      (_hnull : IsNullCollection D.elements)
      (_hrec : ∀ Δ ∈ D.elements, IsRecursivelyStarlikeEquiv N Δ)
      {U : Set X} (_hU : IsOpen U)
      (_hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ U)
      (m : MetricSpace D.QuotSpace)
      (hm : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace D.QuotSpace)),
      @ApproximableByHomeomorphsRel X D.QuotSpace _ (m.replaceTopology hm.symm)
        ⟨D.proj, D.proj_continuous⟩ Uᶜ := by
  induction N with
  | zero =>
    intro X _ _ D hnull hrec U hU hDU m hm
    exact null_starlikeEquiv_shrinks D hnull
      (fun Δ hΔ => isStarlikeEquiv_of_recursivelyStarlikeEquiv_zero (hrec Δ hΔ))
      hU hDU m hm
  | succ N ih =>
    intro X _ _ D hnull hrec U hU hDU m hm
    classical
    -- Choose a filtration for each decomposition element `Δ ∈ D.elements`.
    let baseOf : ∀ Δ, Δ ∈ D.elements → X :=
      fun Δ hΔ => Classical.choose (hrec Δ hΔ)
    let filtOf : ∀ Δ, Δ ∈ D.elements → Fin (N + 3) → Set X :=
      fun Δ hΔ => Classical.choose (Classical.choose_spec (hrec Δ hΔ))
    have hfilt_spec : ∀ Δ (hΔ : Δ ∈ D.elements),
        filtOf Δ hΔ 0 = Δ ∧
        filtOf Δ hΔ (Fin.last (N + 2)) = {baseOf Δ hΔ} ∧
        (∀ i : Fin (N + 3), IsClosed (filtOf Δ hΔ i)) ∧
        (∀ i : Fin (N + 2), filtOf Δ hΔ i.succ ⊆ filtOf Δ hΔ i.castSucc) ∧
        ∀ i : Fin (N + 2),
          IsStarlikeEquivAt
            ((singletonDecomp (filtOf Δ hΔ i.succ)).proj (baseOf Δ hΔ))
            ((singletonDecomp (filtOf Δ hΔ i.succ)).proj '' filtOf Δ hΔ i.castSucc) :=
      fun Δ hΔ => Classical.choose_spec (Classical.choose_spec (hrec Δ hΔ))
    let firstLayer : Set X → Set X := fun Δ =>
      if hΔ : Δ ∈ D.elements then filtOf Δ hΔ 1 else ∅
    have hfirst_eq : ∀ Δ (hΔ : Δ ∈ D.elements), firstLayer Δ = filtOf Δ hΔ 1 :=
      fun Δ hΔ => dite_eq_left hΔ
    have hfirst_sub : ∀ Δ ∈ D.elements, firstLayer Δ ⊆ Δ := by
      intro Δ hΔ
      rw [hfirst_eq Δ hΔ]
      exact ((hfilt_spec Δ hΔ).2.2.2.1 0).trans (le_of_eq (hfilt_spec Δ hΔ).1)
    have hfirst_rec : ∀ Δ ∈ D.elements, IsRecursivelyStarlikeEquiv N (firstLayer Δ) := by
      intro Δ hΔ
      rw [hfirst_eq Δ hΔ]
      have hsp := hfilt_spec Δ hΔ
      refine ⟨baseOf Δ hΔ, fun j => filtOf Δ hΔ j.succ, rfl, hsp.2.1,
        fun j => hsp.2.2.1 j.succ, fun j => hsp.2.2.2.1 j.succ, fun j => hsp.2.2.2.2 j.succ⟩
    have hfirst_closed : ∀ Δ ∈ D.elements, IsClosed (firstLayer Δ) := fun Δ hΔ =>
      (hfirst_rec Δ hΔ).isClosed
    have hfirst_compact : ∀ Δ ∈ D.elements, IsCompact (firstLayer Δ) := fun Δ hΔ =>
      (hfirst_closed Δ hΔ).isCompact
    -- Step 1: Form the sub-decomposition `D₁ = {E_Δ 1 | Δ ∈ D.elements}` and apply IH to `D₁`.
    let D₁ : Decomposition X :=
      { elements := firstLayer '' D.elements
        pairwiseDisjoint := by
          rintro _ ⟨Δ₁, hΔ₁, rfl⟩ _ ⟨Δ₂, hΔ₂, rfl⟩ hne
          have hΔne : Δ₁ ≠ Δ₂ := fun hEq => hne (congrArg firstLayer hEq)
          exact (D.pairwiseDisjoint hΔ₁ hΔ₂ hΔne).mono
            (hfirst_sub Δ₁ hΔ₁) (hfirst_sub Δ₂ hΔ₂) }
    have hD₁_null : IsNullCollection D₁.elements := by
      intro ε hε
      refine ((hnull ε hε).image firstLayer).subset ?_
      rintro _ ⟨⟨Δ, hΔ, rfl⟩, hdiam⟩
      refine ⟨Δ, ⟨hΔ, ?_⟩, rfl⟩
      have hle : Metric.diam (firstLayer Δ) ≤ Metric.diam Δ :=
        Metric.diam_mono (hfirst_sub Δ hΔ) (hrec Δ hΔ).isCompact.isBounded
      exact lt_of_lt_of_le hdiam hle
    have hD₁_rec : ∀ S ∈ D₁.elements, IsRecursivelyStarlikeEquiv N S := by
      rintro _ ⟨Δ, hΔ, rfl⟩
      exact hfirst_rec Δ hΔ
    have hD₁_U : ∀ S ∈ D₁.elements, S.Nontrivial → S ⊆ U := by
      rintro _ ⟨Δ, hΔ, rfl⟩ hnt
      exact (hfirst_sub Δ hΔ).trans (hDU Δ hΔ (hnt.mono (hfirst_sub Δ hΔ)))
    have hD₁_usc : D₁.IsUSC :=
      D₁.isUSC_of_isNull hD₁_null fun S hS => (hD₁_rec S hS).isCompact
    have : CompactSpace D₁.QuotSpace := D₁.compactSpace_quotSpace
    have : TopologicalSpace.MetrizableSpace D₁.QuotSpace :=
      D₁.metrizableSpace_quotSpace hD₁_usc
    let m₁ : MetricSpace D₁.QuotSpace := TopologicalSpace.metrizableSpaceMetric D₁.QuotSpace
    let _ : MetricSpace D₁.QuotSpace := m₁
    have hπ₁_approx : ApproximableByHomeomorphsRel ⟨D₁.proj, D₁.proj_continuous⟩ Uᶜ :=
      ih D₁ hD₁_null hD₁_rec hU hD₁_U m₁ rfl
    -- Step 2: Form the pushed decomposition `D_quot = D / D₁` on `D₁.QuotSpace`.
    let D_quot : Decomposition D₁.QuotSpace :=
      { elements := (fun Δ => D₁.proj '' Δ) '' D.elements
        pairwiseDisjoint := by
          rintro _ ⟨Δ₁, hΔ₁, rfl⟩ _ ⟨Δ₂, hΔ₂, rfl⟩ hne
          have hΔne : Δ₁ ≠ Δ₂ := fun hEq => hne (congrArg (fun S => D₁.proj '' S) hEq)
          change Disjoint _ _
          rw [Set.disjoint_left]
          rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
          rcases D₁.proj_eq_iff.mp hEq.symm with rfl | ⟨_, ⟨Δ', hΔ', rfl⟩, hx₁', hx₂'⟩
          · exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ₂ hΔne) hx₁ hx₂
          · have h1 : Δ₁ = Δ' := by
              by_contra hne'
              exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ' hne') hx₁
                (hfirst_sub Δ' hΔ' hx₁')
            have h2 : Δ₂ = Δ' := by
              by_contra hne'
              exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₂ hΔ' hne') hx₂
                (hfirst_sub Δ' hΔ' hx₂')
            exact hΔne (h1.trans h2.symm) }
    have hD₁_proj_uc : UniformContinuous D₁.proj :=
      CompactSpace.uniformContinuous_of_continuous D₁.proj_continuous
    have hD_quot_null : IsNullCollection D_quot.elements :=
      hnull.image_of_uniformContinuous hD₁_proj_uc
        (fun Δ hΔ => (hrec Δ hΔ).isCompact.isBounded)
    -- Step 3: Show every element `D₁.proj '' Δ` of `D_quot` is starlike-equivalent in `D₁.QuotSpace`.
    have hD_quot_star : ∀ Q ∈ D_quot.elements, IsStarlikeEquiv Q := by
      rintro _ ⟨Δ, hΔ, rfl⟩
      let C : Set X := firstLayer Δ
      let D_C : Decomposition X := singletonDecomp C
      have hD_C_usc : D_C.IsUSC :=
        isUSC_singletonDecomp (hfirst_closed Δ hΔ) (hfirst_compact Δ hΔ)
      have : CompactSpace D_C.QuotSpace := D_C.compactSpace_quotSpace
      have : TopologicalSpace.MetrizableSpace D_C.QuotSpace :=
        D_C.metrizableSpace_quotSpace hD_C_usc
      let m_C : MetricSpace D_C.QuotSpace := TopologicalSpace.metrizableSpaceMetric D_C.QuotSpace
      let _ : MetricSpace D_C.QuotSpace := m_C
      -- Factor `D₁.proj` through `D_C.QuotSpace` via `D₁_rest`.
      let D₁_rest : Decomposition D_C.QuotSpace :=
        { elements := (fun Δ' => D_C.proj '' firstLayer Δ') '' (D.elements \ {Δ})
          pairwiseDisjoint := by
            rintro _ ⟨Δ₁, ⟨hΔ₁, hΔ₁ne⟩, rfl⟩ _ ⟨Δ₂, ⟨hΔ₂, hΔ₂ne⟩, rfl⟩ hne
            have h12 : Δ₁ ≠ Δ₂ := fun hEq => hne (by rw [hEq])
            change Disjoint _ _
            rw [Set.disjoint_left]
            rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
            rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp hEq.symm) with
                rfl | ⟨hx₁C, _⟩
            · exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ₂ h12)
                (hfirst_sub Δ₁ hΔ₁ hx₁) (hfirst_sub Δ₂ hΔ₂ hx₂)
            · exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ hΔ₁ne)
                (hfirst_sub Δ₁ hΔ₁ hx₁) (hfirst_sub Δ hΔ hx₁C) }
      have hDC_proj_uc : UniformContinuous D_C.proj :=
        CompactSpace.uniformContinuous_of_continuous D_C.proj_continuous
      have hD₁_rest_null : IsNullCollection D₁_rest.elements := by
        let subCol : Set (Set X) := firstLayer '' (D.elements \ {Δ})
        have hsub_null : IsNullCollection subCol :=
          hD₁_null.mono (Set.image_mono Set.sdiff_subset)
        have hsub_bdd : ∀ S ∈ subCol, Bornology.IsBounded S := by
          rintro _ ⟨Δ', ⟨hΔ', _⟩, rfl⟩
          exact (hfirst_compact Δ' hΔ').isBounded
        have heq : D₁_rest.elements = (fun S => D_C.proj '' S) '' subCol := by
          ext T
          simp only [D₁_rest, subCol, Set.mem_image]
          constructor
          · rintro ⟨Δ', hΔ', rfl⟩
            exact ⟨firstLayer Δ', ⟨Δ', hΔ', rfl⟩, rfl⟩
          · rintro ⟨_, ⟨Δ', hΔ', rfl⟩, rfl⟩
            exact ⟨Δ', hΔ', rfl⟩
        rw [heq]
        exact hsub_null.image_of_uniformContinuous hDC_proj_uc hsub_bdd
      -- Every element of `D₁_rest` is recursively starlike-equivalent of length `N` by MOR Lemma 2.9.
      have hCc_open : IsOpen Cᶜ := (hfirst_closed Δ hΔ).isOpen_compl
      have hCc_sat : D_C.proj ⁻¹' (D_C.proj '' Cᶜ) = Cᶜ := by
        ext x
        constructor
        · rintro ⟨w, hwCc, hwx⟩ hxC
          rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp hwx) with rfl | ⟨hwC, _⟩
          · exact hwCc hxC
          · exact hwCc hwC
        · intro hxCc
          exact ⟨x, hxCc, rfl⟩
      have hCc_inj : Set.InjOn D_C.proj Cᶜ := by
        intro x₁ hx₁ x₂ hx₂ hEq
        rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp hEq) with rfl | ⟨hx₁C, _⟩
        · rfl
        · exact (hx₁ hx₁C).elim
      have hD₁_rest_rec : ∀ T ∈ D₁_rest.elements, IsRecursivelyStarlikeEquiv N T := by
        rintro _ ⟨Δ', ⟨hΔ', hΔ'ne⟩, rfl⟩
        have hsub_Cc : firstLayer Δ' ⊆ Cᶜ := fun x hx hxC =>
          Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hΔ'ne)
            (hfirst_sub Δ' hΔ' hx) (hfirst_sub Δ hΔ hxC)
        exact recursivelyStarlikeEquiv_of_saturated_injOn D_C.proj_isQuotientMap
          hCc_open hCc_sat hCc_inj hsub_Cc (hfirst_rec Δ' hΔ')
      -- `V_C := (D_C.proj '' Δ)ᶜ` is open and contains all elements of `D₁_rest`.
      have hΔ_img_closed : IsClosed (D_C.proj '' Δ) := by
        rw [D_C.isClosed_iff_preimage]
        have hpre : D_C.proj ⁻¹' (D_C.proj '' Δ) = Δ := by
          ext x
          constructor
          · rintro ⟨y, hyΔ, hyx⟩
            rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp hyx) with rfl | ⟨_, hxC⟩
            · exact hyΔ
            · exact hfirst_sub Δ hΔ hxC
          · intro hxΔ
            exact ⟨x, hxΔ, rfl⟩
        rw [hpre]
        exact (hrec Δ hΔ).isClosed
      let V_C : Set D_C.QuotSpace := (D_C.proj '' Δ)ᶜ
      have hV_C_open : IsOpen V_C := hΔ_img_closed.isOpen_compl
      have hD₁_rest_V : ∀ T ∈ D₁_rest.elements, T.Nontrivial → T ⊆ V_C := by
        rintro _ ⟨Δ', ⟨hΔ', hΔ'ne⟩, rfl⟩ _ _ ⟨x', hx', rfl⟩ ⟨x, hxΔ, hEq⟩
        rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp hEq) with rfl | ⟨hxC, hx'C⟩
        · exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hΔ'ne)
            (hfirst_sub Δ' hΔ' hx') hxΔ
        · exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hΔ'ne)
            (hfirst_sub Δ' hΔ' hx') (hfirst_sub Δ hΔ hx'C)
      -- Apply IH to `D₁_rest` on `D_C.QuotSpace`.
      have hD₁_rest_usc : D₁_rest.IsUSC :=
        D₁_rest.isUSC_of_isNull hD₁_rest_null fun T hT => (hD₁_rest_rec T hT).isCompact
      have : CompactSpace D₁_rest.QuotSpace := D₁_rest.compactSpace_quotSpace
      have : TopologicalSpace.MetrizableSpace D₁_rest.QuotSpace :=
        D₁_rest.metrizableSpace_quotSpace hD₁_rest_usc
      let m_rest : MetricSpace D₁_rest.QuotSpace :=
        TopologicalSpace.metrizableSpaceMetric D₁_rest.QuotSpace
      have hrest_approx :=
        ih D₁_rest hD₁_rest_null hD₁_rest_rec hV_C_open hD₁_rest_V m_rest rfl
      obtain ⟨g₀, hg₀_rel, _⟩ := hrest_approx 1 one_pos
      -- Canonical homeomorphism `ψ : D₁_rest.QuotSpace ≃ₜ D₁.QuotSpace`.
      have hψ_iff : ∀ x₁ x₂ : X,
          D₁_rest.proj (D_C.proj x₁) = D₁_rest.proj (D_C.proj x₂) ↔ D₁.proj x₁ = D₁.proj x₂ := by
        intro x₁ x₂
        rw [D₁_rest.proj_eq_iff, D₁.proj_eq_iff]
        constructor
        · rintro (hEq | ⟨_, ⟨Δ', ⟨hΔ', hΔ'ne⟩, rfl⟩, ⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩)
          · rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp hEq) with rfl | ⟨h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨C, ⟨Δ, hΔ, rfl⟩, h1, h2⟩
          · have hx₁_eq : x₁ = y₁ := by
              rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp h1.symm) with h | ⟨_, hy₁C⟩
              · exact h
              · exact (Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hΔ'ne)
                  (hfirst_sub Δ' hΔ' hy₁) (hfirst_sub Δ hΔ hy₁C)).elim
            have hx₂_eq : x₂ = y₂ := by
              rcases (singletonDecomp_rel_iff C).mp (D_C.proj_eq_iff.mp h2.symm) with h | ⟨_, hy₂C⟩
              · exact h
              · exact (Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hΔ'ne)
                  (hfirst_sub Δ' hΔ' hy₂) (hfirst_sub Δ hΔ hy₂C)).elim
            exact Or.inr ⟨firstLayer Δ', ⟨Δ', hΔ', rfl⟩, hx₁_eq ▸ hy₁, hx₂_eq ▸ hy₂⟩
        · rintro (rfl | ⟨_, ⟨Δ', hΔ', rfl⟩, hx₁, hx₂⟩)
          · exact Or.inl rfl
          · by_cases hEq : Δ' = Δ
            · subst hEq
              exact Or.inl (D_C.proj_eq_iff.mpr ((singletonDecomp_rel_iff C).mpr (Or.inr ⟨hx₁, hx₂⟩)))
            · exact Or.inr ⟨D_C.proj '' firstLayer Δ', ⟨Δ', ⟨hΔ', hEq⟩, rfl⟩,
                ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
      let ψ : D₁_rest.QuotSpace ≃ₜ D₁.QuotSpace :=
        homeomorphOfIsQuotientMap (D₁_rest.proj_isQuotientMap.comp D_C.proj_isQuotientMap)
          D₁.proj_isQuotientMap hψ_iff
      let g : D_C.QuotSpace ≃ₜ D₁.QuotSpace := g₀.trans ψ
      have hg_on_Δ : ∀ x ∈ Δ, g (D_C.proj x) = D₁.proj x := by
        intro x hxΔ
        have hmem : D_C.proj x ∈ V_Cᶜ := by
          rw [compl_compl]
          exact ⟨x, hxΔ, rfl⟩
        change ψ (g₀ (D_C.proj x)) = D₁.proj x
        rw [hg₀_rel (D_C.proj x) hmem]
        exact homeomorphOfIsQuotientMap_apply
          (D₁_rest.proj_isQuotientMap.comp D_C.proj_isQuotientMap)
          D₁.proj_isQuotientMap hψ_iff x
      -- Transport the starlike-equivalence of `D_C.proj '' Δ` across `g`.
      have hstar_C : IsStarlikeEquivAt (D_C.proj (baseOf Δ hΔ)) (D_C.proj '' Δ) := by
        have h0 := (hfilt_spec Δ hΔ).2.2.2.2 0
        have hE0 : filtOf Δ hΔ (0 : Fin (N + 2)).castSucc = Δ := (hfilt_spec Δ hΔ).1
        have hE1 : filtOf Δ hΔ (0 : Fin (N + 2)).succ = C := (hfirst_eq Δ hΔ).symm
        rw [hE0, hE1] at h0
        exact h0
      have htrans := hstar_C.of_homeomorph g
      have hbase_mem : baseOf Δ hΔ ∈ Δ := by
        have hmem := filtration_mem_base (hfilt_spec Δ hΔ).2.1 (hfilt_spec Δ hΔ).2.2.2.1 0
        exact (le_of_eq (hfilt_spec Δ hΔ).1) hmem
      have hg_img : g '' (D_C.proj '' Δ) = D₁.proj '' Δ := by
        ext q
        constructor
        · rintro ⟨_, ⟨x, hxΔ, rfl⟩, rfl⟩
          exact ⟨x, hxΔ, (hg_on_Δ x hxΔ).symm⟩
        · rintro ⟨x, hxΔ, rfl⟩
          exact ⟨D_C.proj x, ⟨x, hxΔ, rfl⟩, hg_on_Δ x hxΔ⟩
      rw [hg_on_Δ (baseOf Δ hΔ) hbase_mem, hg_img] at htrans
      exact ⟨D₁.proj (baseOf Δ hΔ), htrans⟩
    -- Step 4: Apply `null_starlikeEquiv_shrinks` to `D_quot` on `D₁.QuotSpace` and compose!
    let U₁ : Set D₁.QuotSpace := D₁.proj '' U
    have hU₁_open : IsOpen U₁ := isOpen_image_proj_of_nontrivial_subset D₁ hU hD₁_U
    have hD_quot_U₁ : ∀ Q ∈ D_quot.elements, Q.Nontrivial → Q ⊆ U₁ := by
      rintro _ ⟨Δ, hΔ, rfl⟩ hnt
      have hΔ_nt : Δ.Nontrivial := by
        rcases hnt with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩
        exact ⟨x, hx, y, hy, fun hEq => hne (congrArg D₁.proj hEq)⟩
      exact Set.image_mono (hDU Δ hΔ hΔ_nt)
    have hD_quot_usc : D_quot.IsUSC :=
      D_quot.isUSC_of_isNull hD_quot_null fun Q hQ => (hD_quot_star Q hQ).isCompact
    have : CompactSpace D_quot.QuotSpace := D_quot.compactSpace_quotSpace
    have : TopologicalSpace.MetrizableSpace D_quot.QuotSpace :=
      D_quot.metrizableSpace_quotSpace hD_quot_usc
    let m_q : MetricSpace D_quot.QuotSpace :=
      TopologicalSpace.metrizableSpaceMetric D_quot.QuotSpace
    let _ : MetricSpace D_quot.QuotSpace := m_q
    have hπ₀_approx : ApproximableByHomeomorphsRel ⟨D_quot.proj, D_quot.proj_continuous⟩ U₁ᶜ :=
      null_starlikeEquiv_shrinks D_quot hD_quot_null hD_quot_star hU₁_open hD_quot_U₁ m_q rfl
    have hU₁c_eq : D₁.proj '' Uᶜ = U₁ᶜ :=
      image_proj_compl_eq_of_nontrivial_subset D₁ hD₁_U
    rw [← hU₁c_eq] at hπ₀_approx
    let fπ₁ : C(X, D₁.QuotSpace) := ⟨D₁.proj, D₁.proj_continuous⟩
    let fπ₀ : C(D₁.QuotSpace, D_quot.QuotSpace) := ⟨D_quot.proj, D_quot.proj_continuous⟩
    have hcomp_approx : ApproximableByHomeomorphsRel (fπ₀.comp fπ₁) Uᶜ :=
      hπ₁_approx.comp hπ₀_approx
    -- Compose with canonical homeomorphism `φ : D_quot.QuotSpace ≃ₜ D.QuotSpace`.
    have hφ_iff : ∀ x₁ x₂ : X,
        D_quot.proj (D₁.proj x₁) = D_quot.proj (D₁.proj x₂) ↔ D.proj x₁ = D.proj x₂ := by
      intro x₁ x₂
      rw [D_quot.proj_eq_iff, D.proj_eq_iff]
      constructor
      · rintro (hEq | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩)
        · rcases D₁.proj_eq_iff.mp hEq with rfl | ⟨_, ⟨Δ, hΔ, rfl⟩, hx₁, hx₂⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨Δ, hΔ, hfirst_sub Δ hΔ hx₁, hfirst_sub Δ hΔ hx₂⟩
        · have hx₁Δ : x₁ ∈ Δ := by
            rcases D₁.proj_eq_iff.mp h1.symm with rfl | ⟨_, ⟨Δ', hΔ', rfl⟩, hx₁', hy₁'⟩
            · exact hy₁
            · have hEq' : Δ' = Δ := by
                by_contra hne
                exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hne)
                  (hfirst_sub Δ' hΔ' hy₁') hy₁
              subst hEq'
              exact hfirst_sub Δ' hΔ' hx₁'
          have hx₂Δ : x₂ ∈ Δ := by
            rcases D₁.proj_eq_iff.mp h2.symm with rfl | ⟨_, ⟨Δ', hΔ', rfl⟩, hx₂', hy₂'⟩
            · exact hy₂
            · have hEq' : Δ' = Δ := by
                by_contra hne
                exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hne)
                  (hfirst_sub Δ' hΔ' hy₂') hy₂
              subst hEq'
              exact hfirst_sub Δ' hΔ' hx₂'
          exact Or.inr ⟨Δ, hΔ, hx₁Δ, hx₂Δ⟩
      · rintro (rfl | ⟨Δ, hΔ, hx₁, hx₂⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨D₁.proj '' Δ, ⟨Δ, hΔ, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    let φ : D_quot.QuotSpace ≃ₜ D.QuotSpace :=
      homeomorphOfIsQuotientMap (D_quot.proj_isQuotientMap.comp D₁.proj_isQuotientMap)
        D.proj_isQuotientMap hφ_iff
    have : CompactSpace D.QuotSpace := D.compactSpace_quotSpace
    let m' : MetricSpace D.QuotSpace := m.replaceTopology hm.symm
    let _ : MetricSpace D.QuotSpace := m'
    have hφ_approx :=
      approximableByHomeomorphsRel_homeomorph φ ((fπ₀.comp fπ₁) '' Uᶜ)
    have hfinal := hcomp_approx.comp hφ_approx
    have hmap_eq :
        (⟨φ, φ.continuous⟩ : C(D_quot.QuotSpace, D.QuotSpace)).comp (fπ₀.comp fπ₁) =
          ⟨D.proj, D.proj_continuous⟩ := by
      ext x
      exact homeomorphOfIsQuotientMap_apply
        (D_quot.proj_isQuotientMap.comp D₁.proj_isQuotientMap)
        D.proj_isQuotientMap hφ_iff x
    rw [hmap_eq] at hfinal
    exact hfinal

/-! ## Section 7: Applications to Closed Relative Sets and 4-Dimensional Handles (MOR Theorem 3.4) -/

/-- General corollary of MOR Theorem 1.1: if a null recursively starlike-equivalent decomposition
`D` of a compact metric space `X` has all nonsingleton elements disjoint from a closed set `A`,
then there is a homeomorphism `h : X ≃ₜ D.QuotSpace` agreeing with `D.proj` on `A`. -/
theorem exists_homeomorph_quotSpace_rel_closed
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {N : ℕ} (D : Decomposition X)
    (hnull : IsNullCollection D.elements)
    (hrec : ∀ Δ ∈ D.elements, IsRecursivelyStarlikeEquiv N Δ)
    {A : Set X} (hA : IsClosed A)
    (hdisj : ∀ Δ ∈ D.elements, Δ.Nontrivial → Disjoint Δ A) :
    ∃ h : X ≃ₜ D.QuotSpace, ∀ x ∈ A, h x = D.proj x := by
  have hUSC : D.IsUSC := D.isUSC_of_isNull hnull fun Δ hΔ => (hrec Δ hΔ).isCompact
  have : TopologicalSpace.MetrizableSpace D.QuotSpace := D.metrizableSpace_quotSpace hUSC
  let m : MetricSpace D.QuotSpace := TopologicalSpace.metrizableSpaceMetric D.QuotSpace
  have hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ Aᶜ := fun Δ hΔ hnt x hx hxA =>
    Set.disjoint_left.mp (hdisj Δ hΔ hnt) hx hxA
  have happrox :=
    null_recursivelyStarlikeEquiv_shrinks N D hnull hrec hA.isOpen_compl hDU m rfl
  obtain ⟨h, hhA, _⟩ := happrox 1 one_pos
  exact ⟨h, fun x hxA => hhA x (by simpa using hxA)⟩

/-- The topological boundary `∂(D² × D²) = (S¹ × D²) ∪ (D² × S¹)` of the 2-handle `D² × D²`. -/
def HandleBoundary : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  {p | p.1.1 ∈ UnitSphere 2 ∨ p.2.1 ∈ UnitSphere 2}

lemma isClosed_handleBoundary : IsClosed HandleBoundary := by
  have h1 : IsClosed {p : ClosedUnitBall 2 × ClosedUnitBall 2 | p.1.1 ∈ UnitSphere 2} :=
    Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  have h2 : IsClosed {p : ClosedUnitBall 2 × ClosedUnitBall 2 | p.2.1 ∈ UnitSphere 2} :=
    Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_snd)
  exact h1.union h2

instance instCompactSpaceClosedUnitBall (n : ℕ) : CompactSpace (ClosedUnitBall n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) 1)

/-- **MOR Theorem 3.4 / BKKPR Theorem 9.18**: Let `D` be a null decomposition of `D² × D²`
consisting of recursively starlike-equivalent sets of filtration length `1`, disjoint from
`∂(D² × D²)` and from a closed subset `C` (e.g. a closed neighborhood of `S¹ × D²`). Then there
is a homeomorphism `h : (D² × D²) ≃ₜ (D² × D²) / D` agreeing with the quotient projection on
`C ∪ ∂(D² × D²)`. -/
theorem starlike_null_theorem_handle
    (D : Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hnull : IsNullCollection D.elements)
    (hrec : ∀ Δ ∈ D.elements, IsRecursivelyStarlikeEquiv 1 Δ)
    (hdisj_bdry : ∀ Δ ∈ D.elements, Disjoint Δ HandleBoundary)
    {C : Set (ClosedUnitBall 2 × ClosedUnitBall 2)} (hC : IsClosed C)
    (hdisj_C : ∀ Δ ∈ D.elements, Disjoint Δ C) :
    ∃ h : (ClosedUnitBall 2 × ClosedUnitBall 2) ≃ₜ D.QuotSpace,
      ∀ p ∈ C ∪ HandleBoundary, h p = D.proj p :=
  exists_homeomorph_quotSpace_rel_closed D hnull hrec (hC.union isClosed_handleBoundary)
    fun Δ hΔ _ => (hdisj_C Δ hΔ).union_right (hdisj_bdry Δ hΔ)

end Poincare4DModern.Decomposition
