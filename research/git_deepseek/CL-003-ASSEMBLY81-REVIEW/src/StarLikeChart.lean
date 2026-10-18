import StarLike
import Mathlib.Topology.PartialHomeomorph.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# "Star-like"-equivalent subsets and chart normalisation (Freedman §7, p. 417)

`T ⊆ X` is *"star-like"-equivalent* when a neighbourhood of `T` is homeomorphic, by a chart `k`, to an
open subset of a cone `C(Z)` over a compact metric space `Z`, with `k(T)` a star-like set
`{t ≤ q z}` for an upper semicontinuous `q ≥ 0`. We package this as `StarLikeChart T` (a
`PartialHomeomorph` with source a neighbourhood of `T`).

This file also contains the two auxiliary constructions used to prove Freedman's Lemma 7.1:
* `StarLikeChart.exists_normalized`: by a radial rescaling of the cone we may assume that the closed
  unit ball about the cone point lies in the chart target and `q < 1` (Freedman: "assume the
  maximum radius of `V` is `< 1`", p. 418);
* `saturation`: the largest saturated open subset of an open set (upper semicontinuity of the
  decomposition, used to nest the neighbourhoods `V_j`);
* `extendHomeomorph`: a homeomorphism of the chart target which is the identity off a compact subset
  of the target extends by the identity to a homeomorphism of `X` ("`h : X → X` with support in `𝔑`").
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Topology Filter
open Cone

/-! ### Radial scaling of the cone -/

section Scale

variable {Z : Type*} [TopologicalSpace Z] (s : Z → ℝ) (hs : Continuous s) (hpos : ∀ z, 0 < s z)

/-- Radial scaling `(z, t) ↦ (z, t · s z)` by a continuous positive function. -/
def scaleHomeomorph : Cone Z ≃ₜ Cone Z :=
  Cone.radialHomeomorph (fun z t => t * s z) (fun z t => t * (s z)⁻¹)
    (fun z _ ht => mul_nonpos_iff.2 (Or.inr ⟨ht, (hpos z).le⟩))
    (fun z _ ht => mul_nonpos_iff.2 (Or.inr ⟨ht, (inv_pos.2 (hpos z)).le⟩))
    (continuous_snd.mul (hs.comp continuous_fst))
    (continuous_snd.mul ((hs.comp continuous_fst).inv₀ fun q => (hpos q.1).ne'))
    (fun z t => by rw [mul_assoc, mul_inv_cancel₀ (hpos z).ne', mul_one])
    (fun z t => by rw [mul_assoc, inv_mul_cancel₀ (hpos z).ne', mul_one])

theorem scaleHomeomorph_mk (p : Z × ℝ) :
    scaleHomeomorph s hs hpos (Cone.mk p) = Cone.mk (p.1, p.2 * s p.1) := rfl

theorem scaleHomeomorph_image_closedStar {r : Z → ℝ} :
    scaleHomeomorph s hs hpos '' closedStar r = closedStar (fun z => r z * s z) := by
  ext w
  constructor
  · rintro ⟨w', ⟨p, hp, rfl⟩, rfl⟩
    rw [scaleHomeomorph_mk]
    exact mk_mem_closedStar (mul_le_mul_of_nonneg_right hp (hpos _).le)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Cone.mk (p.1, p.2 * (s p.1)⁻¹), mk_mem_closedStar ?_, ?_⟩
    · show p.2 * (s p.1)⁻¹ ≤ r p.1
      rw [← div_eq_mul_inv, div_le_iff₀ (hpos _)]
      exact hp
    · rw [scaleHomeomorph_mk]
      show Cone.mk (p.1, p.2 * (s p.1)⁻¹ * s p.1) = Cone.mk p
      rw [inv_mul_cancel_right₀ (hpos p.1).ne']

end Scale

/-- An upper semicontinuous function divided by a continuous positive function is upper
semicontinuous. -/
theorem upperSemicontinuous_mul_inv {Z : Type*} [TopologicalSpace Z] {q s : Z → ℝ}
    (hq : UpperSemicontinuous q) (hs : Continuous s) (hpos : ∀ z, 0 < s z) :
    UpperSemicontinuous fun z => q z * (s z)⁻¹ := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  have hset : (fun z => q z * (s z)⁻¹) ⁻¹' Iio c = (fun z => q z + (-c) * s z) ⁻¹' Iio 0 := by
    ext z
    simp only [mem_preimage, mem_Iio]
    rw [← div_eq_mul_inv, div_lt_iff₀ (hpos z)]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact (hq.add (continuous_const.mul hs).upperSemicontinuous).isOpen_preimage 0

/-! ### Star-like charts -/

/-- Freedman p. 417: `T` is "star-like"-equivalent. A chart `k` (a partial homeomorphism of `X` into
the cone `C(Z)` over a compact metric space `Z`) defined on a neighbourhood of `T` carries `T` onto
the star-like set `starLike q`, `q` upper semicontinuous and nonnegative. -/
structure StarLikeChart {X : Type*} [TopologicalSpace X] (T : Set X) where
  /-- The compact metric space over which the cone is formed. -/
  Z : Type
  [metricZ : MetricSpace Z]
  [compactZ : CompactSpace Z]
  /-- The chart. -/
  k : PartialHomeomorph X (Cone Z)
  isOpen_source : IsOpen k.source
  isOpen_target : IsOpen k.target
  /-- The radius function of the star-like set. -/
  q : Z → ℝ
  usc_q : UpperSemicontinuous q
  nonneg_q : ∀ z, 0 ≤ q z
  subset_source : T ⊆ k.source
  image_eq : k '' T = starLike q

attribute [instance] StarLikeChart.metricZ StarLikeChart.compactZ

namespace StarLikeChart

variable {X : Type*} [TopologicalSpace X] {T : Set X}

theorem starLike_subset_target (c : StarLikeChart T) : starLike c.q ⊆ c.k.target := by
  rw [← c.image_eq]
  rintro w ⟨x, hx, rfl⟩
  exact c.k.map_source (c.subset_source hx)

theorem mem_starLike_iff (c : StarLikeChart T) {x : X} (hx : x ∈ c.k.source) : c.k x ∈ starLike c.q ↔ x ∈ T := by
  rw [← c.image_eq]
  constructor
  · rintro ⟨x', hx', hxx⟩
    rw [c.k.injOn hx (c.subset_source hx') hxx.symm]
    exact hx'
  · intro h
    exact ⟨x, h, rfl⟩

/-- Normalisation (Freedman p. 418, "assume the maximum radius is `< 1`"): the chart can be rescaled
so that the closed unit ball about the cone point lies in the target and `q < 1`. -/
theorem exists_normalized (c : StarLikeChart T) :
    ∃ c' : StarLikeChart T, (∀ z, c'.q z < 1) ∧
      closedStar (fun _ : c'.Z => (1 : ℝ)) ⊆ c'.k.target := by
  obtain ⟨r₀, hr₀c, hqr₀, hr₀W⟩ :=
    exists_continuous_radius c.usc_q c.nonneg_q c.isOpen_target c.starLike_subset_target
  have hr₀pos : ∀ z, 0 < r₀ z := fun z => (c.nonneg_q z).trans_lt (hqr₀ z)
  have hsc : Continuous fun z => (r₀ z)⁻¹ := hr₀c.inv₀ fun z => (hr₀pos z).ne'
  have hspos : ∀ z, 0 < (r₀ z)⁻¹ := fun z => inv_pos.2 (hr₀pos z)
  let σ : Cone c.Z ≃ₜ Cone c.Z := scaleHomeomorph (fun z => (r₀ z)⁻¹) hsc hspos
  let k' : PartialHomeomorph X (Cone c.Z) :=
    { toFun := fun x => σ (c.k x)
      invFun := fun w => c.k.symm (σ.symm w)
      source := c.k.source
      target := σ '' c.k.target
      map_source' := fun x hx => ⟨c.k x, c.k.map_source hx, rfl⟩
      map_target' := by
        rintro w ⟨w', hw', rfl⟩
        show c.k.symm (σ.symm (σ w')) ∈ c.k.source
        rw [σ.symm_apply_apply]
        exact c.k.map_target hw'
      left_inv' := fun x hx => by
        show c.k.symm (σ.symm (σ (c.k x))) = x
        rw [σ.symm_apply_apply, c.k.left_inv hx]
      right_inv' := by
        rintro w ⟨w', hw', rfl⟩
        show σ (c.k (c.k.symm (σ.symm (σ w')))) = σ w'
        rw [σ.symm_apply_apply, c.k.right_inv hw']
      continuousOn_toFun := σ.continuous.comp_continuousOn c.k.continuousOn
      continuousOn_invFun := by
        refine c.k.continuousOn_symm.comp σ.symm.continuous.continuousOn ?_
        rintro w ⟨w', hw', rfl⟩
        rw [σ.symm_apply_apply]
        exact hw' }
  have hq' : UpperSemicontinuous fun z => c.q z * (r₀ z)⁻¹ :=
    upperSemicontinuous_mul_inv c.usc_q hr₀c hr₀pos
  have himg : (fun x => σ (c.k x)) '' T = closedStar fun z => c.q z * (r₀ z)⁻¹ := by
    rw [← Set.image_image σ c.k T, c.image_eq]
    exact scaleHomeomorph_image_closedStar _ hsc hspos
  let c' : StarLikeChart T :=
    { Z := c.Z
      k := k'
      isOpen_source := c.isOpen_source
      isOpen_target := σ.isOpen_image.2 c.isOpen_target
      q := fun z => c.q z * (r₀ z)⁻¹
      usc_q := hq'
      nonneg_q := fun z => mul_nonneg (c.nonneg_q z) (hspos z).le
      subset_source := c.subset_source
      image_eq := himg }
  refine ⟨c', ?_, ?_⟩
  · intro z
    show c.q z * (r₀ z)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one (hr₀pos z)]
    exact hqr₀ z
  · show closedStar (fun _ : c.Z => (1 : ℝ)) ⊆ σ '' c.k.target
    have : closedStar (fun _ : c.Z => (1 : ℝ)) = σ '' closedStar r₀ := by
      rw [scaleHomeomorph_image_closedStar]
      congr 1
      funext z
      exact (mul_inv_cancel₀ (hr₀pos z).ne').symm
    rw [this]
    exact Set.image_mono hr₀W

end StarLikeChart

/-! ### Saturation of open sets -/

section Saturation

variable {X Y : Type*}

/-- The largest saturated subset of `O`: the points whose whole fibre lies in `O`. -/
def saturation (π : X → Y) (O : Set X) : Set X := {x | π ⁻¹' {π x} ⊆ O}

theorem saturation_subset (π : X → Y) (O : Set X) : saturation π O ⊆ O := fun _ hx => hx rfl

theorem fiber_subset_of_mem_saturation {π : X → Y} {O : Set X} {x : X} (hx : x ∈ saturation π O) :
    π ⁻¹' {π x} ⊆ O := hx

theorem fiber_subset_saturation {π : X → Y} {O : Set X} {y : Y} (h : π ⁻¹' {y} ⊆ O) :
    π ⁻¹' {y} ⊆ saturation π O := by
  intro x hx
  have hxy : π x = y := hx
  show π ⁻¹' {π x} ⊆ O
  rw [hxy]
  exact h

theorem isOpen_saturation [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {π : X → Y} (hπ : Continuous π) {O : Set X} (hO : IsOpen O) : IsOpen (saturation π O) := by
  have heq : saturation π O = (π ⁻¹' (π '' Oᶜ))ᶜ := by
    ext x
    constructor
    · intro h hx
      obtain ⟨x', hx', hxx⟩ := hx
      exact hx' (h (show π x' = π x from hxx))
    · intro h x' hx'
      by_contra hO'
      exact h ⟨x', hO', hx'⟩
  rw [heq]
  exact ((hπ.isClosedMap _ hO.isClosed_compl).preimage hπ).isOpen_compl

end Saturation

/-! ### Extension of a compactly supported homeomorphism of the chart target -/

section Extension

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]

open scoped Classical in
/-- The map `k⁻¹ ∘ g ∘ k` on the chart source, the identity elsewhere. -/
def extendFun (k : PartialHomeomorph X W) (g : W → W) (x : X) : X :=
  if x ∈ k.source then k.symm (g (k x)) else x

theorem extendFun_of_mem (k : PartialHomeomorph X W) (g : W → W) {x : X} (hx : x ∈ k.source) :
    extendFun k g x = k.symm (g (k x)) := by simp [extendFun, hx]

theorem extendFun_of_not_mem (k : PartialHomeomorph X W) (g : W → W) {x : X} (hx : x ∉ k.source) :
    extendFun k g x = x := by simp [extendFun, hx]

variable (k : PartialHomeomorph X W) (g : W ≃ₜ W) {K : Set W} (hKt : K ⊆ k.target)
  (hg : ∀ w, w ∉ K → g w = w)

include hKt hg in
theorem Homeomorph.mem_target_of_fixed_off {w : W} (hw : w ∈ k.target) : g w ∈ k.target := by
  by_cases h : g w ∈ K
  · exact hKt h
  · have h1 : g (g w) = g w := hg _ h
    rw [g.injective h1]
    exact hw

include hg in
theorem Homeomorph.symm_fixed_off {w : W} (hw : w ∉ K) : g.symm w = w := by
  have := hg w hw
  conv_lhs => rw [← this]
  exact g.symm_apply_apply w

include hg in
theorem extendFun_eq_self_of_not_mem_image {x : X} (hx : x ∉ k.symm '' K) : extendFun k g x = x := by
  by_cases hs : x ∈ k.source
  · rw [extendFun_of_mem k g hs]
    have hkx : k x ∉ K := by
      intro hK
      exact hx ⟨k x, hK, k.left_inv hs⟩
    rw [hg _ hkx, k.left_inv hs]
  · exact extendFun_of_not_mem k g hs

include hKt hg in
theorem continuous_extendFun [T2Space X] (hks : IsOpen k.source) (hK : IsCompact K) :
    Continuous (extendFun k g) := by
  have hC : IsClosed (k.symm '' K) :=
    (hK.image_of_continuousOn (k.continuousOn_symm.mono hKt)).isClosed
  have hCs : k.symm '' K ⊆ k.source := by
    rintro x ⟨w, hw, rfl⟩
    exact k.map_target (hKt hw)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hs : x ∈ k.source
  · have hcont : ContinuousOn (fun x => k.symm (g (k x))) k.source := by
      refine k.continuousOn_symm.comp (g.continuous.comp_continuousOn k.continuousOn) ?_
      intro x hx
      exact Homeomorph.mem_target_of_fixed_off k g hKt hg (k.map_source hx)
    refine (hcont.continuousAt (hks.mem_nhds hs)).congr ?_
    filter_upwards [hks.mem_nhds hs] with y hy
    exact (extendFun_of_mem k g hy).symm
  · have hxC : x ∉ k.symm '' K := fun h => hs (hCs h)
    refine continuousAt_id.congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
    exact (extendFun_eq_self_of_not_mem_image k g hg hy).symm

include hKt hg in
theorem extendFun_mem_source {x : X} (hx : x ∈ k.source) : extendFun k g x ∈ k.source := by
  rw [extendFun_of_mem k g hx]
  exact k.map_target (Homeomorph.mem_target_of_fixed_off k g hKt hg (k.map_source hx))

/-- A homeomorphism of the chart target which is the identity off a compact `K ⊆ k.target` extends
by the identity to a homeomorphism of `X`. -/
def extendHomeomorph [T2Space X] (hks : IsOpen k.source) (hK : IsCompact K) : X ≃ₜ X where
  toFun := extendFun k g
  invFun := extendFun k g.symm
  left_inv x := by
    by_cases hs : x ∈ k.source
    · have h1 := extendFun_mem_source k g hKt hg hs
      rw [extendFun_of_mem k g.symm h1, extendFun_of_mem k g hs,
        k.right_inv (Homeomorph.mem_target_of_fixed_off k g hKt hg (k.map_source hs)),
        g.symm_apply_apply, k.left_inv hs]
    · rw [extendFun_of_not_mem k g hs, extendFun_of_not_mem k g.symm hs]
  right_inv x := by
    have hg' : ∀ w, w ∉ K → g.symm w = w := fun w hw => Homeomorph.symm_fixed_off g hg hw
    by_cases hs : x ∈ k.source
    · have h1 := extendFun_mem_source k g.symm hKt hg' hs
      rw [extendFun_of_mem k g h1, extendFun_of_mem k g.symm hs,
        k.right_inv (Homeomorph.mem_target_of_fixed_off k g.symm hKt hg' (k.map_source hs)),
        g.apply_symm_apply, k.left_inv hs]
    · rw [extendFun_of_not_mem k g.symm hs, extendFun_of_not_mem k g hs]
  continuous_toFun := continuous_extendFun k g hKt hg hks hK
  continuous_invFun :=
    continuous_extendFun k g.symm hKt (fun w hw => Homeomorph.symm_fixed_off g hg hw) hks hK

theorem extendHomeomorph_apply [T2Space X] (hks : IsOpen k.source) (hK : IsCompact K) (x : X) :
    extendHomeomorph k g hKt hg hks hK x = extendFun k g x := rfl

end Extension

end Poincare4D.BingShrinking

end
