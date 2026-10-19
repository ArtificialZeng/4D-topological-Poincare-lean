import BoxShrink
import DefiningSequence

/-!
# Box charts: transporting the standard box shrink into a metric space

Freedman 1982, Theorem 7.4 (p. 423) and Addendum B (p. 424): the shrinking homeomorphisms of a solid-torus
stage `T_i` are "tapered continuously … to the identity near `∂T_i`" and make the next stage small. Once the
next stage has been moved into a small chart (the geometric content: lifting and twisting, Diagram 7.4), the
last move is the box shrink of `BoxShrink` *inside the chart*. This file performs the transport and states the
resulting criterion for `ShrinksInside` (`DefiningSequence`):

* `Topology.IsOpenEmbedding.exists_transport`: a homeomorphism of a space `Z` which is the identity outside a
  compact set `K` is carried along an open embedding `e : Z → X` (`X` Hausdorff) to a homeomorphism of `X`
  equal to `e ∘ h ∘ e⁻¹` on `range e` and to the identity outside `e '' K`.
* `exists_homeomorph_of_pairwise_disjoint_supports`: finitely many homeomorphisms with pairwise disjoint
  supports, each preserving its support, combine into one.
* `BoxChart X`: an open embedding of the standard model `S¹ × ℝ × ℂ` into `X` together with a box
  `{‖θ - θ₀‖ < R₁, ‖y‖ < R₂}` of the model (`0 < R₁ < π`, `0 < R₂`); `closedBox` and `halfBox` are the images
  of the closed box `{boxNorm ≤ 1}` and of the inner half-box `{boxNorm ≤ 1/2}`.
* `BoxChart.exists_shrink`: the transported box shrink is supported in `closedBox`, preserves it, and makes
  `halfBox` `ε`-small (uniform continuity of `e` on the compact closed box).
* `shrinksInside_of_boxCharts_of_move`: if for every stage `i` some homeomorphism `g` supported in `T i` (fixing
  `A`, moving points of `T i` within their components — Freedman's isotopy "`T_{i+1}` may be shrunk small inside
  `T_i`") carries every component of `T (i+1)` into the half-box of one of finitely many pairwise disjoint box
  charts whose closed boxes lie in `T i` and miss `A`, then `ShrinksInside T A`; `shrinksInside_of_boxCharts` is
  the case `g = id`. Through `nearHomeomorphismRel_of_definingSequence` this is the shrinking conclusion of
  Theorem 7.4 / Addendum B, with the geometric work isolated in the move-and-box-chart hypothesis (to be produced
  by the unclasping moves on the standard model).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function Real Whitehead

/-! ### Transport along an open embedding -/

section Transport

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] [T2Space X] [Nonempty Z]
variable {e : Z → X} (he : IsOpenEmbedding e)

open Classical in
/-- `e ∘ h ∘ e⁻¹` on `range e`, the identity elsewhere. -/
def transportFun (h : Z → Z) (x : X) : X :=
  if x ∈ range e then e (h ((he.toOpenPartialHomeomorph e).symm x)) else x

variable {h : Z → Z}

omit [T2Space X] in
theorem transportFun_apply_e (z : Z) : transportFun he h (e z) = e (h z) := by
  simp only [transportFun, mem_range_self, ↓reduceIte, he.toOpenPartialHomeomorph_left_inv e]

omit [T2Space X] in
theorem transportFun_apply_of_notMem {x : X} (hx : x ∉ range e) : transportFun he h x = x := by
  simp only [transportFun, hx, ↓reduceIte]

omit [T2Space X] in
/-- If `h` is the identity outside `K`, the transport is the identity outside `e '' K`. -/
theorem transportFun_apply_of_notMem_image {K : Set Z} (hid : ∀ z, z ∉ K → h z = z) {x : X}
    (hx : x ∉ e '' K) : transportFun he h x = x := by
  by_cases hr : x ∈ range e
  · obtain ⟨z, rfl⟩ := hr
    rw [transportFun_apply_e, hid z fun hz => hx (mem_image_of_mem e hz)]
  · exact transportFun_apply_of_notMem he hr

/-- Continuity of the transport: `e ∘ h ∘ e⁻¹` on the open set `range e`, the identity on the open set
`(e '' K)ᶜ` (`e '' K` is compact, hence closed in the Hausdorff space `X`); the two open sets cover `X`. -/
theorem continuous_transportFun (hh : Continuous h) {K : Set Z} (hK : IsCompact K)
    (hid : ∀ z, z ∉ K → h z = z) : Continuous (transportFun he h) := by
  have hsymm : ContinuousOn (he.toOpenPartialHomeomorph e).symm (range e) := by
    have := (he.toOpenPartialHomeomorph e).symm.continuousOn
    rwa [OpenPartialHomeomorph.symm_source, he.toOpenPartialHomeomorph_target e] at this
  have hcont : ContinuousOn (transportFun he h) (range e) := by
    refine (he.continuous.comp_continuousOn (hh.comp_continuousOn hsymm)).congr fun x hx => ?_
    simp only [transportFun, hx, ↓reduceIte, Function.comp_apply]
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range e
  · exact hcont.continuousAt (he.isOpen_range.mem_nhds hx)
  · have hx' : x ∉ e '' K := fun h' => hx (image_subset_range e K h')
    have hopen : IsOpen (e '' K)ᶜ := (hK.image he.continuous).isClosed.isOpen_compl
    have hev : transportFun he h =ᶠ[𝓝 x] id := by
      filter_upwards [hopen.mem_nhds hx'] with y hy
      exact transportFun_apply_of_notMem_image he hid hy
    exact continuousAt_id.congr hev.symm

omit [T2Space X] [Nonempty Z] in
theorem Homeomorph.symm_apply_of_notMem (h : Z ≃ₜ Z) {K : Set Z} (hid : ∀ z, z ∉ K → h z = z) {z : Z}
    (hz : z ∉ K) : h.symm z = z := by
  conv_lhs => rw [← hid z hz]
  exact h.symm_apply_apply z

include he in
/-- **Transport of a compactly supported homeomorphism along an open embedding.** If `h : Z ≃ₜ Z` is the
identity outside the compact set `K` and `e : Z → X` is an open embedding into a Hausdorff space, there is a
homeomorphism `H` of `X` with `H (e z) = e (h z)` for all `z` and `H x = x` outside `e '' K`. -/
theorem _root_.Topology.IsOpenEmbedding.exists_transport (h : Z ≃ₜ Z) {K : Set Z} (hK : IsCompact K)
    (hid : ∀ z, z ∉ K → h z = z) :
    ∃ H : X ≃ₜ X, (∀ z, H (e z) = e (h z)) ∧ ∀ x, x ∉ e '' K → H x = x := by
  have hid' : ∀ z, z ∉ K → h.symm z = z := fun z hz => Homeomorph.symm_apply_of_notMem h hid hz
  refine ⟨{ toFun := transportFun he h
            invFun := transportFun he h.symm
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_transportFun he h.continuous hK hid
            continuous_invFun := continuous_transportFun he h.symm.continuous hK hid' },
    fun z => transportFun_apply_e he z, fun x hx => transportFun_apply_of_notMem_image he hid hx⟩
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨z, rfl⟩ := hx
      show transportFun he h.symm (transportFun he h (e z)) = e z
      rw [transportFun_apply_e, transportFun_apply_e, h.symm_apply_apply]
    · show transportFun he h.symm (transportFun he h x) = x
      rw [transportFun_apply_of_notMem he hx, transportFun_apply_of_notMem he hx]
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨z, rfl⟩ := hx
      show transportFun he h (transportFun he h.symm (e z)) = e z
      rw [transportFun_apply_e, transportFun_apply_e, h.apply_symm_apply]
    · show transportFun he h (transportFun he h.symm x) = x
      rw [transportFun_apply_of_notMem he hx, transportFun_apply_of_notMem he hx]

end Transport

/-! ### Finitely many homeomorphisms with disjoint supports -/

section Supports

variable {X : Type*} [TopologicalSpace X]

/-- Finitely many homeomorphisms `H k`, each supported in `B k` (the identity outside `B k`) and mapping `B k`
into itself, with the `B k` pairwise disjoint, combine into one homeomorphism equal to `H k` on `B k` and to
the identity outside `⋃ k, B k`. -/
theorem exists_homeomorph_of_pairwise_disjoint_supports {n : ℕ} (B : Fin n → Set X) (H : Fin n → X ≃ₜ X)
    (hB : Pairwise fun k k' => Disjoint (B k) (B k')) (hmaps : ∀ k, ∀ x ∈ B k, H k x ∈ B k)
    (hid : ∀ k, ∀ x, x ∉ B k → H k x = x) :
    ∃ G : X ≃ₜ X, (∀ k, ∀ x ∈ B k, G x = H k x) ∧ ∀ x, (∀ k, x ∉ B k) → G x = x := by
  induction n with
  | zero => exact ⟨Homeomorph.refl X, fun k => k.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨G', hG'₁, hG'₂⟩ := ih (fun k : Fin n => B k.succ) (fun k => H k.succ)
      (fun k k' hkk' => hB ((Fin.succ_injective n).ne hkk')) (fun k => hmaps k.succ) (fun k => hid k.succ)
    refine ⟨G'.trans (H 0), ?_, ?_⟩
    · intro k x hx
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · have h1 : G' x = x := hG'₂ x fun k' => Set.disjoint_left.1 (hB (Fin.succ_ne_zero k').symm) hx
        rw [Homeomorph.trans_apply, h1]
      · have h1 : G' x = H k'.succ x := hG'₁ k' x hx
        have h2 : H k'.succ x ∉ B 0 := Set.disjoint_left.1 (hB (Fin.succ_ne_zero k')) (hmaps _ x hx)
        rw [Homeomorph.trans_apply, h1, hid 0 _ h2]
    · intro x hx
      have h1 : G' x = x := hG'₂ x fun k => hx k.succ
      rw [Homeomorph.trans_apply, h1, hid 0 x (hx 0)]

end Supports

/-! ### Box charts -/

/-- A **box chart** in `X`: an open embedding `e` of the standard model `S¹ × ℝ × ℂ` into `X` together with
a box `{‖θ - θ₀‖ < R₁, ‖y‖ < R₂}` of the model (`0 < R₁ < π`, `0 < R₂`). -/
structure BoxChart (X : Type*) [TopologicalSpace X] where
  /-- The chart. -/
  e : Ambient → X
  isOpenEmbedding : IsOpenEmbedding e
  /-- The centre angle of the box. -/
  θ₀ : Real.Angle
  /-- The angular radius. -/
  R₁ : ℝ
  /-- The fibre radius. -/
  R₂ : ℝ
  hR₁ : 0 < R₁
  hR₁π : R₁ < π
  hR₂ : 0 < R₂

namespace BoxChart

variable {X : Type*} [MetricSpace X] (c : BoxChart X)

/-- The model box `{boxNorm ≤ r}`. -/
def modelBox (r : ℝ) : Set Ambient := {p | boxNorm c.θ₀ c.R₁ c.R₂ p ≤ r}

/-- The image of the closed box `{boxNorm ≤ 1}`. -/
def closedBox : Set X := c.e '' c.modelBox 1

/-- The image of the inner half-box `{boxNorm ≤ 1/2}`. -/
def halfBox : Set X := c.e '' c.modelBox (1 / 2)

theorem halfBox_subset_closedBox : c.halfBox ⊆ c.closedBox :=
  image_mono fun p hp => le_trans (show boxNorm c.θ₀ c.R₁ c.R₂ p ≤ 1 / 2 from hp) (by norm_num)

theorem isCompact_closedBox : IsCompact c.closedBox :=
  (Whitehead.isCompact_closedBox c.θ₀ c.hR₂).image c.isOpenEmbedding.continuous

theorem isConnected_closedBox : IsConnected c.closedBox :=
  (Whitehead.isConnected_closedBox c.θ₀ c.hR₁ c.hR₁π c.hR₂).image _
    c.isOpenEmbedding.continuous.continuousOn

/-- **The transported box shrink.** For every `ε > 0` there is a homeomorphism of `X` which is the identity
outside the closed box, maps the closed box into itself, and makes the half-box `ε`-small: transport
`boxShrink` with `l` so small that `l · max R₁ R₂` is below the uniform-continuity modulus of `e` on the
compact closed box. -/
theorem exists_shrink {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X, (∀ x, x ∉ c.closedBox → H x = x) ∧ (∀ x ∈ c.closedBox, H x ∈ c.closedBox) ∧
      ∀ x ∈ c.halfBox, ∀ x' ∈ c.halfBox, dist (H x) (H x') < ε := by
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuousOn_iff.1
    ((Whitehead.isCompact_closedBox c.θ₀ c.hR₂).uniformContinuousOn_of_continuous
      c.isOpenEmbedding.continuous.continuousOn) ε hε
  set M : ℝ := max c.R₁ c.R₂
  have hMpos : 0 < M := lt_max_of_lt_left c.hR₁
  set l : ℝ := min 1 (δ / (2 * M))
  have hl : 0 < l := lt_min one_pos (div_pos hδ (mul_pos two_pos hMpos))
  have hl1 : l ≤ 1 := min_le_left _ _
  have hMl : M * l < δ := by
    calc M * l ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hMpos.le
      _ = δ / 2 := by rw [mul_div_assoc', mul_comm M δ, mul_div_mul_right δ 2 hMpos.ne']
      _ < δ := half_lt_self hδ
  set h := boxShrink c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1
  have hid : ∀ p, p ∉ c.modelBox 1 → h p = p := fun p hp =>
    boxShrink_apply_of_one_le c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 (le_of_lt (not_le.1 hp))
  obtain ⟨H, hHe, hHid⟩ :=
    c.isOpenEmbedding.exists_transport h (Whitehead.isCompact_closedBox c.θ₀ c.hR₂) hid
  refine ⟨H, hHid, ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    rw [hHe]
    exact ⟨h p, boxNorm_boxShrink_le_one c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hp, rfl⟩
  · rintro x ⟨p, hp, rfl⟩ x' ⟨q, hq, rfl⟩
    rw [hHe, hHe]
    have hp1 : boxNorm c.θ₀ c.R₁ c.R₂ p ≤ 1 :=
      le_trans (show boxNorm c.θ₀ c.R₁ c.R₂ p ≤ 1 / 2 from hp) (by norm_num)
    have hq1 : boxNorm c.θ₀ c.R₁ c.R₂ q ≤ 1 :=
      le_trans (show boxNorm c.θ₀ c.R₁ c.R₂ q ≤ 1 / 2 from hq) (by norm_num)
    refine hδe (h p) (boxNorm_boxShrink_le_one c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hp1)
      (h q) (boxNorm_boxShrink_le_one c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hq1) ?_
    calc dist (h p) (h q) ≤ dist (h p) (c.θ₀, (0 : ℝ × ℂ)) + dist (h q) (c.θ₀, (0 : ℝ × ℂ)) :=
          dist_triangle_right _ _ _
      _ ≤ M * (l / 2) + M * (l / 2) :=
          add_le_add (dist_boxShrink_center_le c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hp)
            (dist_boxShrink_center_le c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hq)
      _ = M * l := by ring
      _ < δ := hMl

end BoxChart

/-! ### The box-chart criterion for `ShrinksInside` -/

/-- **Box-chart criterion with a preliminary move.** Suppose that for every stage `i` there are a homeomorphism
`g` of `X` (the "isotopy" of Addendum B: the identity on `A` and outside `T i`, moving points of `T i` within
their components) and finitely many box charts with pairwise disjoint closed boxes, each closed box inside `T i`
and disjoint from `A`, such that `g` carries every component of `T (i+1)` into the half-box of one of the charts.
Then `ShrinksInside T A`: `g` followed by the combined transported box shrinks is the identity on `A` and outside
`T i`, moves points of `T i` within their components (the closed boxes are connected), and makes every component
of `T (i+1)` `ε`-small. -/
theorem shrinksInside_of_boxCharts_of_move {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hT : ∀ i, ∃ (g : X ≃ₜ X) (n : ℕ) (c : Fin n → BoxChart X),
      (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T i → g x = x) ∧ (∀ x ∈ T i, g x ∈ connectedComponentIn (T i) x) ∧
      (∀ k, (c k).closedBox ⊆ T i) ∧ (∀ k, Disjoint (c k).closedBox A) ∧
      (Pairwise fun k k' => Disjoint (c k).closedBox (c k').closedBox) ∧
      ∀ x ∈ T (i + 1), ∃ k, g '' connectedComponentIn (T (i + 1)) x ⊆ (c k).halfBox) :
    ShrinksInside T A := by
  intro i ε hε
  obtain ⟨g, n, c, hgA, hgT, hgcomp, hsub, hA, hdisj, hcomp⟩ := hT i
  choose H hH using fun k => (c k).exists_shrink hε
  obtain ⟨G, hG₁, hG₂⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun k => (c k).closedBox) H
    hdisj (fun k => (hH k).2.1) (fun k => (hH k).1)
  refine ⟨i + 1, g.trans G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Homeomorph.trans_apply, hgA x hx]
    exact hG₂ x fun k => Set.disjoint_right.1 (hA k) hx
  · intro x hx
    rw [Homeomorph.trans_apply, hgT x hx]
    exact hG₂ x fun k hk => hx (hsub k hk)
  · intro x hx
    rw [Homeomorph.trans_apply]
    have hgx : g x ∈ connectedComponentIn (T i) x := hgcomp x hx
    have hgx' : g x ∈ T i := connectedComponentIn_subset _ _ hgx
    have key : G (g x) ∈ connectedComponentIn (T i) (g x) := by
      by_cases hbox : ∃ k, g x ∈ (c k).closedBox
      · obtain ⟨k, hk⟩ := hbox
        rw [hG₁ k _ hk]
        exact (c k).isConnected_closedBox.isPreconnected.subset_connectedComponentIn hk (hsub k)
          ((hH k).2.1 _ hk)
      · push Not at hbox
        rw [hG₂ _ hbox]
        exact mem_connectedComponentIn hgx'
    rw [connectedComponentIn_eq hgx]
    exact key
  · intro x hx x' hx'
    obtain ⟨k, hk⟩ := hcomp x hx
    have hxk : g x ∈ (c k).halfBox := hk (mem_image_of_mem g (mem_connectedComponentIn hx))
    have hx'k : g x' ∈ (c k).halfBox := hk (mem_image_of_mem g hx')
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hG₁ k _ ((c k).halfBox_subset_closedBox hxk),
      hG₁ k _ ((c k).halfBox_subset_closedBox hx'k)]
    exact (hH k).2.2 _ hxk _ hx'k

/-- **Box-chart criterion** (no preliminary move): if every component of `T (i+1)` already lies in the half-box
of one of finitely many pairwise disjoint box charts whose closed boxes lie in `T i` and miss `A`, then
`ShrinksInside T A`. -/
theorem shrinksInside_of_boxCharts {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hT : ∀ i, ∃ (n : ℕ) (c : Fin n → BoxChart X),
      (∀ k, (c k).closedBox ⊆ T i) ∧ (∀ k, Disjoint (c k).closedBox A) ∧
      (Pairwise fun k k' => Disjoint (c k).closedBox (c k').closedBox) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ (c k).halfBox) :
    ShrinksInside T A := by
  refine shrinksInside_of_boxCharts_of_move fun i => ?_
  obtain ⟨n, c, hsub, hA, hdisj, hcomp⟩ := hT i
  refine ⟨Homeomorph.refl X, n, c, fun _ _ => rfl, fun _ _ => rfl, fun x hx => mem_connectedComponentIn hx,
    hsub, hA, hdisj, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hcomp x hx
  refine ⟨k, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact hk hz

end Poincare4D.BingShrinking

end
