import Poincare4D.BasicTopology
import Poincare4D.RelativeSphereShrinking
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Pair recognition from an approximable puncture map (Freedman 1982, §6 assembly, pp. 412–413)

Freedman's proof of Theorem 1.1 ends as follows (printed pp. 412–413). One has a proper surjection
of pairs `β : (CH, ∂⁻CH) → (CH/{gaps⁺}, ∂⁻)` which is a homeomorphism over a collar of the attaching
region; both punctured spaces are homeomorphic to `ℝ⁴` (Theorems 2.1 and 8.3); the induced self-map
`f : S⁴ → S⁴` of the one-point compactifications satisfies the hypotheses of Theorem 9.1 (nowhere
dense, tame-zero-dimensional singular set); the relative form of Theorem 9.1 (footnote 13, replacing
Corollary 7.1) gives a homeomorphism agreeing with `f` over the collar and at `∞`; restricting and
gluing back the attaching region yields the homeomorphism of pairs.

This file formalizes exactly that assembly step, abstractly, with no Casson-handle vocabulary:

* `exists_homeomorph_pair`: for a proper continuous surjection `g : X → Y` with `g ⁻¹' B = A`,
  injective over an open neighbourhood of `B`, with Euclidean complements `Aᶜ ≃ₜ ℝ⁴`, `Bᶜ ≃ₜ ℝ⁴`,
  whose induced sphere self-map `sphereMap g hpre eX eY : S⁴ → S⁴` has nowhere dense singular values
  with flat cell neighbourhoods, there is a homeomorphism `X ≃ₜ Y` agreeing with `g` on `A`.

The deep input is the canonical relative sphere shrinking theorem
`Poincare4D.exists_homeomorph_approximating_flat_singularValues_fixing_closed` (Theorem 9.1 with a
fixed closed regular set). The design, gaps and the two Euclidean recognitions are not constructed
here; they are the hypotheses (leaf registry D6, D8, D10). No new axiom, no `sorry`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.PairRecognition

open Set Topology Filter Function
open scoped Topology OnePoint

universe u v

/-! ### 1. One-point compactification bookkeeping -/

section OnePointCoe

variable (Z : Type*) [TopologicalSpace Z]

/-- A space is in bijection with the complement of `∞` in its one-point compactification. -/
def coeNeInftyEquiv : Z ≃ {u : OnePoint Z // u ≠ ∞} where
  toFun z := ⟨z, OnePoint.coe_ne_infty z⟩
  invFun u := Classical.choose (OnePoint.ne_infty_iff_exists.1 u.2)
  left_inv z := OnePoint.coe_injective
    (Classical.choose_spec (OnePoint.ne_infty_iff_exists.1 (OnePoint.coe_ne_infty z)))
  right_inv u := Subtype.ext (Classical.choose_spec (OnePoint.ne_infty_iff_exists.1 u.2))

theorem continuous_coeNeInftyEquiv : Continuous (coeNeInftyEquiv Z) :=
  OnePoint.continuous_coe.subtype_mk _

theorem isOpenMap_coeNeInftyEquiv : IsOpenMap (coeNeInftyEquiv Z) := by
  intro U hU
  have hset : (coeNeInftyEquiv Z) '' U =
      Subtype.val ⁻¹' (((↑) : Z → OnePoint Z) '' U) := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzu⟩
      exact ⟨z, hz, Subtype.ext hzu⟩
  rw [hset]
  exact (OnePoint.isOpen_image_coe.2 hU).preimage continuous_subtype_val

/-- The homeomorphism `Z ≃ₜ {u : OnePoint Z // u ≠ ∞}`. -/
def coeNeInftyHomeomorph : Z ≃ₜ {u : OnePoint Z // u ≠ ∞} :=
  (coeNeInftyEquiv Z).toHomeomorphOfContinuousOpen (continuous_coeNeInftyEquiv Z)
    (isOpenMap_coeNeInftyEquiv Z)

@[simp] theorem coeNeInftyHomeomorph_apply_val (z : Z) :
    ((coeNeInftyHomeomorph Z z : {u : OnePoint Z // u ≠ ∞}) : OnePoint Z) = z := rfl

end OnePointCoe

section RestrictOnePoint

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

theorem ne_infty_iff_map_ne_infty (h : OnePoint Z ≃ₜ OnePoint W) (hinf : h ∞ = ∞)
    (u : OnePoint Z) : u ≠ ∞ ↔ h u ≠ ∞ := by
  constructor
  · intro hu hcontra
    exact hu (h.injective (hcontra.trans hinf.symm))
  · intro hu hcontra
    exact hu (by rw [hcontra, hinf])

/-- Restrict a homeomorphism of one-point compactifications fixing `∞` to the underlying spaces. -/
def restrictOnePoint (h : OnePoint Z ≃ₜ OnePoint W) (hinf : h ∞ = ∞) : Z ≃ₜ W :=
  (coeNeInftyHomeomorph Z).trans
    ((h.subtype (ne_infty_iff_map_ne_infty h hinf)).trans (coeNeInftyHomeomorph W).symm)

theorem restrictOnePoint_coe (h : OnePoint Z ≃ₜ OnePoint W) (hinf : h ∞ = ∞) (z : Z) :
    ((restrictOnePoint h hinf z : W) : OnePoint W) = h z := by
  have key : (coeNeInftyHomeomorph W) (restrictOnePoint h hinf z) =
      h.subtype (ne_infty_iff_map_ne_infty h hinf) (coeNeInftyHomeomorph Z z) :=
    Homeomorph.apply_symm_apply _ _
  exact congrArg Subtype.val key

end RestrictOnePoint

/-! ### 2. The restriction of `g` to the complements of the attaching regions -/

section Restriction

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {B : Set Y} (g : X → Y) (hpre : g ⁻¹' B = A)
include hpre

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem mem_iff_apply_mem (x : X) : x ∈ A ↔ g x ∈ B := by
  rw [← hpre]
  rfl

/-- `g` restricted to the complements. -/
def restrict (x : (Aᶜ : Set X)) : (Bᶜ : Set Y) :=
  ⟨g x, fun h => x.2 ((mem_iff_apply_mem g hpre x).2 h)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp] theorem restrict_val (x : (Aᶜ : Set X)) :
    ((restrict g hpre x : (Bᶜ : Set Y)) : Y) = g x := rfl

theorem continuous_restrict (hg : Continuous g) : Continuous (restrict g hpre) :=
  (hg.comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem surjective_restrict (hgs : Surjective g) : Surjective (restrict g hpre) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hgs y
  exact ⟨⟨x, fun hx => hy ((mem_iff_apply_mem g hpre x).1 hx)⟩, rfl⟩

theorem isProperMap_restrict (hg : Continuous g) (hproper : IsProperMap g) :
    IsProperMap (restrict g hpre) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_restrict g hpre hg, ?_, ?_⟩
  · intro F hF
    obtain ⟨F', hF', rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.1 hF
    have himg : restrict g hpre '' (Subtype.val ⁻¹' F') = Subtype.val ⁻¹' (g '' F') := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨x, hx⟩, hxF, hxy⟩
        exact ⟨x, hxF, congrArg Subtype.val hxy⟩
      · rintro ⟨x, hxF, hxy⟩
        have hgx : g x = y := hxy
        have hx : x ∉ A := fun hxA => hy (by rw [← hgx]; exact (mem_iff_apply_mem g hpre x).1 hxA)
        exact ⟨⟨x, hx⟩, hxF, Subtype.ext hxy⟩
    rw [himg]
    exact (hproper.isClosedMap F' hF').preimage continuous_subtype_val
  · rintro ⟨y, hy⟩
    have hK : IsCompact (g ⁻¹' {y}) := hproper.isCompact_preimage isCompact_singleton
    have hsub : g ⁻¹' {y} ⊆ Aᶜ := by
      intro x hx hxA
      exact hy (by rw [← hx]; exact (mem_iff_apply_mem g hpre x).1 hxA)
    have hfib : restrict g hpre ⁻¹' {⟨y, hy⟩} = Subtype.val ⁻¹' (g ⁻¹' {y}) := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, restrict_val]
    rw [hfib, Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
    exact hK

/-- The one-point extension `OnePoint Aᶜ → OnePoint Bᶜ` of the restricted map. -/
def onePointMap : OnePoint (Aᶜ : Set X) → OnePoint (Bᶜ : Set Y) :=
  OnePoint.map (restrict g hpre)

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp] theorem onePointMap_infty : onePointMap g hpre ∞ = ∞ := rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp] theorem onePointMap_coe (x : (Aᶜ : Set X)) :
    onePointMap g hpre (x : OnePoint (Aᶜ : Set X)) = (restrict g hpre x : OnePoint (Bᶜ : Set Y)) :=
  rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem onePointMap_eq_infty_iff (u : OnePoint (Aᶜ : Set X)) :
    onePointMap g hpre u = ∞ ↔ u = ∞ := by
  induction u using OnePoint.rec with
  | infty => simp
  | coe x => simp [onePointMap_coe]

theorem tendsto_coclosedCompact_restrict (hg : Continuous g) (hproper : IsProperMap g) :
    Tendsto (restrict g hpre) (coclosedCompact (Aᶜ : Set X)) (coclosedCompact (Bᶜ : Set Y)) := by
  refine (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 ?_
  rintro t ⟨htc, htk⟩
  refine ⟨restrict g hpre ⁻¹' t, ⟨htc.preimage (continuous_restrict g hpre hg),
    (isProperMap_restrict g hpre hg hproper).isCompact_preimage htk⟩, ?_⟩
  intro x hx
  exact hx

theorem continuous_onePointMap (hg : Continuous g) (hproper : IsProperMap g) :
    Continuous (onePointMap g hpre) :=
  OnePoint.continuous_map (continuous_restrict g hpre hg)
    (tendsto_coclosedCompact_restrict g hpre hg hproper)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem surjective_onePointMap (hgs : Surjective g) : Surjective (onePointMap g hpre) := by
  intro v
  induction v using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe y =>
    obtain ⟨x, hx⟩ := surjective_restrict g hpre hgs y
    exact ⟨(x : OnePoint (Aᶜ : Set X)), by rw [onePointMap_coe, hx]⟩

end Restriction

/-! ### 3. Transport to the model sphere -/

/-- The standard identification `OnePoint ℝ⁴ ≃ₜ S⁴`. -/
def sphereOfEuclid : OnePoint Euclidean4 ≃ₜ DiagramSphere :=
  onePointEquivSphereOfFinrankEq (ι := Fin 5) (V := Euclidean4) (by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) + 1 = Fintype.card (Fin 5)
    rw [finrank_euclideanSpace_fin, Fintype.card_fin])

/-- Transport of a Euclidean space to the model sphere through its one-point compactification. -/
def toSphere {Z : Type*} [TopologicalSpace Z] (e : Z ≃ₜ Euclidean4) :
    OnePoint Z ≃ₜ DiagramSphere :=
  e.onePointCongr.trans sphereOfEuclid

section SphereMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {B : Set Y} (g : X → Y) (hpre : g ⁻¹' B = A)
variable (eX : (Aᶜ : Set X) ≃ₜ Euclidean4) (eY : (Bᶜ : Set Y) ≃ₜ Euclidean4)
include hpre

/-- The self-map of the model sphere induced by `g`; Theorem 9.1 is applied to it. -/
def sphereMap : DiagramSphere → DiagramSphere :=
  fun s => toSphere eY (onePointMap g hpre ((toSphere eX).symm s))

theorem sphereMap_toSphere (u : OnePoint (Aᶜ : Set X)) :
    sphereMap g hpre eX eY (toSphere eX u) = toSphere eY (onePointMap g hpre u) := by
  unfold sphereMap
  rw [Homeomorph.symm_apply_apply]

theorem continuous_sphereMap (hg : Continuous g) (hproper : IsProperMap g) :
    Continuous (sphereMap g hpre eX eY) :=
  (toSphere eY).continuous.comp
    ((continuous_onePointMap g hpre hg hproper).comp (toSphere eX).symm.continuous)

theorem surjective_sphereMap (hgs : Surjective g) : Surjective (sphereMap g hpre eX eY) :=
  (toSphere eY).surjective.comp
    ((surjective_onePointMap g hpre hgs).comp (toSphere eX).symm.surjective)

end SphereMap

/-! ### 4. The assembly theorem -/

section Main

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Pair recognition (Freedman 1982, §6 assembly, printed pp. 412–413).**

Let `g : X → Y` be a proper continuous surjection with `g ⁻¹' B = A`, injective over an open
neighbourhood `V` of `B` (so `g` is a homeomorphism over `V`), with Euclidean complements
`Aᶜ ≃ₜ ℝ⁴` and `Bᶜ ≃ₜ ℝ⁴`. If the induced self-map of `S⁴` has nowhere dense singular values with
flat cell neighbourhoods (the Theorem 9.1 hypotheses), then `X` and `Y` are homeomorphic by a
homeomorphism agreeing with `g` on `A`. -/
theorem exists_homeomorph_pair [NormalSpace X]
    {A : Set X} {B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (eX : (Aᶜ : Set X) ≃ₜ Euclidean4) (eY : (Bᶜ : Set Y) ≃ₜ Euclidean4)
    (g : X → Y) (hg : Continuous g) (hgs : Surjective g) (hproper : IsProperMap g)
    (hpre : g ⁻¹' B = A)
    {V : Set Y} (hV : IsOpen V) (hBV : B ⊆ V) (hinj : InjOn g (g ⁻¹' V))
    (hflat : HasFlatCellNeighborhoods (SingularValues (sphereMap g hpre eX eY)))
    (hND : IsNowhereDense (SingularValues (sphereMap g hpre eX eY))) :
    ∃ H : X ≃ₜ Y, ∀ a ∈ A, H a = g a := by
  classical
  -- Step 1: a closed neighbourhood `N = closure O` of `A` inside `g ⁻¹' V`.
  have hAV : A ⊆ g ⁻¹' V := by
    rw [← hpre]
    exact preimage_mono hBV
  obtain ⟨O, hO, hAO, hNV⟩ := normal_exists_closure_subset hA (hV.preimage hg) hAV
  have hON : O ⊆ closure O := subset_closure
  -- Step 2: the sphere map.
  have hF : Continuous (sphereMap g hpre eX eY) := continuous_sphereMap g hpre eX eY hg hproper
  have hFs : Surjective (sphereMap g hpre eX eY) := surjective_sphereMap g hpre eX eY hgs
  -- Step 3: the closed regular set `C`, image of `N ∖ A` together with `∞`.
  set C0 : Set (Bᶜ : Set Y) := restrict g hpre '' {x : (Aᶜ : Set X) | (x : X) ∈ closure O}
    with hC0def
  have hC0 : IsClosed C0 :=
    (isProperMap_restrict g hpre hg hproper).isClosedMap _
      (isClosed_closure.preimage continuous_subtype_val)
  set C1 : Set (OnePoint (Bᶜ : Set Y)) := insert ∞ (((↑) : (Bᶜ : Set Y) → OnePoint _) '' C0)
    with hC1def
  have hC1 : IsClosed C1 := by
    rw [OnePoint.isClosed_iff_of_mem (mem_insert _ _)]
    have hpre1 : ((↑) : (Bᶜ : Set Y) → OnePoint (Bᶜ : Set Y)) ⁻¹' C1 = C0 := by
      ext y
      rw [hC1def]
      simp only [mem_preimage, mem_insert_iff, OnePoint.coe_ne_infty, false_or, mem_image,
        OnePoint.coe_eq_coe, exists_eq_right]
    rw [hpre1]
    exact hC0
  set C : Set DiagramSphere := toSphere eY '' C1 with hCdef
  have hC : IsClosed C := (toSphere eY).isClosedMap _ hC1
  -- Step 4: `g` is injective over `C`, so `C` is disjoint from the singular values.
  have hreg : Disjoint C (SingularValues (sphereMap g hpre eX eY)) := by
    rw [disjoint_left]
    rintro s ⟨c, hc, rfl⟩ ⟨p, q, hpq, hp, hq⟩
    have hp' : onePointMap g hpre ((toSphere eX).symm p) = c :=
      (toSphere eY).injective
        (hp : toSphere eY (onePointMap g hpre ((toSphere eX).symm p)) = toSphere eY c)
    have hq' : onePointMap g hpre ((toSphere eX).symm q) = c :=
      (toSphere eY).injective
        (hq : toSphere eY (onePointMap g hpre ((toSphere eX).symm q)) = toSphere eY c)
    apply hpq
    apply (toSphere eX).symm.injective
    rcases hc with rfl | ⟨y, hy, rfl⟩
    · exact ((onePointMap_eq_infty_iff g hpre _).1 hp').trans
        ((onePointMap_eq_infty_iff g hpre _).1 hq').symm
    · obtain ⟨x0, hx0N, rfl⟩ := hy
      have hpne : (toSphere eX).symm p ≠ ∞ := fun h => by
        rw [h, onePointMap_infty] at hp'
        exact OnePoint.infty_ne_coe _ hp'
      have hqne : (toSphere eX).symm q ≠ ∞ := fun h => by
        rw [h, onePointMap_infty] at hq'
        exact OnePoint.infty_ne_coe _ hq'
      obtain ⟨x1, hx1⟩ := OnePoint.ne_infty_iff_exists.1 hpne
      obtain ⟨x2, hx2⟩ := OnePoint.ne_infty_iff_exists.1 hqne
      rw [← hx1] at hp' ⊢
      rw [← hx2] at hq' ⊢
      rw [onePointMap_coe] at hp' hq'
      have e1 : restrict g hpre x1 = restrict g hpre x0 := OnePoint.coe_injective hp'
      have e2 : restrict g hpre x2 = restrict g hpre x0 := OnePoint.coe_injective hq'
      have hx0V : (x0 : X) ∈ g ⁻¹' V := hNV hx0N
      have h1V : (x1 : X) ∈ g ⁻¹' V := by
        show g x1 ∈ V
        rw [← restrict_val g hpre x1, e1, restrict_val]
        exact hx0V
      have h2V : (x2 : X) ∈ g ⁻¹' V := by
        show g x2 ∈ V
        rw [← restrict_val g hpre x2, e2, restrict_val]
        exact hx0V
      have h12 : (x1 : X) = x2 := by
        apply hinj h1V h2V
        rw [← restrict_val g hpre x1, ← restrict_val g hpre x2, e1, e2]
      rw [Subtype.ext h12]
  -- Step 5: relative sphere shrinking (Theorem 9.1 fixing a closed regular set).
  obtain ⟨e, -, he⟩ := exists_homeomorph_approximating_flat_singularValues_fixing_closed
    (sphereMap g hpre eX eY) hF hFs hflat hND hC hreg (ε := 1) one_pos
  -- Step 6: pull back to the one-point compactifications.
  set h : OnePoint (Aᶜ : Set X) ≃ₜ OnePoint (Bᶜ : Set Y) :=
    (toSphere eX).trans (e.trans (toSphere eY).symm) with hhdef
  have hh : ∀ u, onePointMap g hpre u ∈ C1 → h u = onePointMap g hpre u := by
    intro u hu
    have hFu : sphereMap g hpre eX eY (toSphere eX u) ∈ C :=
      ⟨onePointMap g hpre u, hu, (sphereMap_toSphere g hpre eX eY u).symm⟩
    have hu' := he _ hFu
    show (toSphere eY).symm (e (toSphere eX u)) = onePointMap g hpre u
    rw [hu', sphereMap_toSphere, Homeomorph.symm_apply_apply]
  have hinf : h ∞ = ∞ := by
    rw [hh ∞ (mem_insert _ _)]
    rfl
  have hN : ∀ x : (Aᶜ : Set X), (x : X) ∈ closure O →
      h (x : OnePoint (Aᶜ : Set X)) = (restrict g hpre x : OnePoint (Bᶜ : Set Y)) := by
    intro x hx
    exact hh x (mem_insert_of_mem _ ⟨restrict g hpre x, ⟨x, hx, rfl⟩, rfl⟩)
  -- Step 7: restrict to the punctured spaces.
  set h' : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set Y) := restrictOnePoint h hinf with hh'def
  have hh' : ∀ x : (Aᶜ : Set X), (x : X) ∈ closure O → h' x = restrict g hpre x := by
    intro x hx
    apply OnePoint.coe_injective
    rw [hh'def, restrictOnePoint_coe, hN x hx]
  -- Step 8: glue `h'` with `g` along `A`.
  let H : X → Y := fun x => if hx : x ∈ A then g x else (h' ⟨x, hx⟩ : Y)
  have HA : ∀ x (hx : x ∈ A), H x = g x := fun x hx => dite_eq_left hx
  have HAc : ∀ x (hx : x ∉ A), H x = (h' ⟨x, hx⟩ : Y) := fun x hx => dite_eq_right hx
  have HO : ∀ x ∈ O, H x = g x := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact HA x hxA
    · rw [HAc x hxA, hh' ⟨x, hxA⟩ (hON hx), restrict_val]
  have hHc : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxA : x ∈ A
    · have hcont : ContinuousOn H O := hg.continuousOn.congr fun z hz => HO z hz
      exact hcont.continuousAt (hO.mem_nhds (hAO hxA))
    · have hcont : ContinuousOn H Aᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hrest : (Aᶜ : Set X).domRestrict H = fun x : (Aᶜ : Set X) => (h' x : Y) := by
          funext x
          exact HAc x x.2
        rw [hrest]
        exact continuous_subtype_val.comp h'.continuous
      exact hcont.continuousAt (hA.isOpen_compl.mem_nhds hxA)
  have hgopen : ∀ U : Set X, IsOpen U → U ⊆ g ⁻¹' V → IsOpen (g '' U) := by
    intro U hU hUV
    have himg : g '' U = V ∩ (g '' Uᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨x, hxU, rfl⟩
        refine ⟨hUV hxU, ?_⟩
        rintro ⟨x', hx'U, hx'⟩
        have hxx : x' = x := hinj (show g x' ∈ V by rw [hx']; exact hUV hxU) (hUV hxU) hx'
        exact hx'U (by rw [hxx]; exact hxU)
      · rintro ⟨hyV, hy⟩
        obtain ⟨x, rfl⟩ := hgs y
        refine ⟨x, ?_, rfl⟩
        by_contra hxU
        exact hy ⟨x, hxU, rfl⟩
    rw [himg]
    exact hV.inter (hproper.isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hHopen : IsOpenMap H := by
    intro U hU
    have hcover : H '' U =
        (fun x : (Aᶜ : Set X) => (h' x : Y)) '' {x : (Aᶜ : Set X) | (x : X) ∈ U} ∪ g '' (U ∩ O) := by
      ext y
      constructor
      · rintro ⟨x, hxU, rfl⟩
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨x, ⟨hxU, hAO hxA⟩, (HA x hxA).symm⟩
        · exact Or.inl ⟨⟨x, hxA⟩, hxU, (HAc x hxA).symm⟩
      · rintro (⟨x, hxU, rfl⟩ | ⟨x, ⟨hxU, hxO⟩, rfl⟩)
        · exact ⟨(x : X), hxU, HAc x x.2⟩
        · exact ⟨x, hxU, HO x hxO⟩
    rw [hcover]
    refine IsOpen.union ?_ (hgopen _ (hU.inter hO) fun x hx => hNV (hON hx.2))
    have hUo : IsOpen {x : (Aᶜ : Set X) | (x : X) ∈ U} := hU.preimage continuous_subtype_val
    have hval : (fun x : (Aᶜ : Set X) => (h' x : Y)) '' {x : (Aᶜ : Set X) | (x : X) ∈ U} =
        Subtype.val '' (h' '' {x : (Aᶜ : Set X) | (x : X) ∈ U}) := by
      rw [image_image]
    rw [hval]
    exact hB.isOpen_compl.isOpenMap_subtype_val _ (h'.isOpenMap _ hUo)
  have hHinj : Injective H := by
    intro x1 x2 hx
    by_cases h1 : x1 ∈ A <;> by_cases h2 : x2 ∈ A
    · rw [HA x1 h1, HA x2 h2] at hx
      exact hinj (hAV h1) (hAV h2) hx
    · exfalso
      rw [HA x1 h1, HAc x2 h2] at hx
      exact (h' ⟨x2, h2⟩).2 (by rw [← hx]; exact (mem_iff_apply_mem g hpre x1).1 h1)
    · exfalso
      rw [HAc x1 h1, HA x2 h2] at hx
      exact (h' ⟨x1, h1⟩).2 (by rw [hx]; exact (mem_iff_apply_mem g hpre x2).1 h2)
    · rw [HAc x1 h1, HAc x2 h2] at hx
      exact congrArg Subtype.val (h'.injective (Subtype.ext hx))
  have hHsurj : Surjective H := by
    intro y
    by_cases hy : y ∈ B
    · obtain ⟨x, rfl⟩ := hgs y
      exact ⟨x, HA x ((mem_iff_apply_mem g hpre x).2 hy)⟩
    · obtain ⟨x, hx⟩ := h'.surjective ⟨y, hy⟩
      refine ⟨x, ?_⟩
      rw [HAc x x.2]
      exact congrArg Subtype.val hx
  refine ⟨(Equiv.ofBijective H ⟨hHinj, hHsurj⟩).toHomeomorphOfContinuousOpen hHc hHopen, ?_⟩
  intro a ha
  show H a = g a
  exact HA a ha

end Main

end Poincare4D.PairRecognition

end
