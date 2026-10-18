import BoxChartShrinking
import Unclasp

/-!
# Partial box charts and standard Whitehead stages

Two generalisations of `BoxChartShrinking` needed to apply the unclasping of `Unclasp` inside a space `X`:

* `OpenPartialHomeomorph.exists_transport'`: a compactly supported homeomorphism of `Z` preserving its support is
  transported along an open partial homeomorphism `e : OpenPartialHomeomorph Z X` whose source contains the support
  (derived from `IsOpenEmbedding.exists_transport` on the subtype `e.source`).
* `PartialBoxChart X`: a box chart given by an open partial homeomorphism of the model whose source contains the
  closed box; `PartialBoxChart.exists_shrink` and `shrinksInside_of_partialBoxCharts_of_move` are the partial-chart
  versions of the box-chart criterion (same proofs).

Then the design-facing statement, Freedman's Theorem 7.4 Addendum D ("`S` has a defining sequence consisting of a
disjoint union of 4-dimensional solid tori `{X_n}`, each `S¹ × D³` being null homotopic in its containing `S¹ × D³`.
The discussion of Addendum B applies to give the shrinking", p. 424) for *standard* inclusions:

* `shrinksInside_of_standardWhiteheadStages`: if every stage `T i` contains finitely many pairwise disjoint charted
  copies `φ k '' solidTorus 1` of the model solid torus (`φ k : OpenPartialHomeomorph Ambient X`, source containing
  `solidTorus 1`) and every component of `T (i+1)` lies in one of the charted standard tubes `φ k '' standardTube`
  (the closed `unclaspRadius`-tube around the standard clasped loop, `Unclasp`), then `ShrinksInside T ∅`. The move at
  stage `i` is the transported unclasping move `unclaspMove unclaspK` on each charted torus, combined over the
  disjoint supports; the box chart is the transported standard box.

With `nearHomeomorphismRel_of_definingSequence` (`DefiningSequence`) this gives the near-homeomorphism conclusion of
Addendum B/D for any decomposition whose defining sequence is built from standard Whitehead doubles. What the §6
design must supply (D6) is exactly the chart data `φ`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function Real Whitehead

/-! ### Transport along an open partial homeomorphism -/

section Transport

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] [T2Space X]

/-- **Transport along an open partial homeomorphism.** If `h : Z ≃ₜ Z` is the identity outside a compact set `K`
contained in the source of `e`, and maps `K` into itself, then there is `H : X ≃ₜ X` with `H (e z) = e (h z)` on the
source and `H x = x` outside `e '' K`. -/
theorem _root_.OpenPartialHomeomorph.exists_transport' (e : OpenPartialHomeomorph Z X) (h : Z ≃ₜ Z) {K : Set Z}
    (hK : IsCompact K) (hKs : K ⊆ e.source) (hid : ∀ z, z ∉ K → h z = z) (hinv : ∀ z ∈ K, h z ∈ K) :
    ∃ H : X ≃ₜ X, (∀ z ∈ e.source, H (e z) = e (h z)) ∧ ∀ x, x ∉ e '' K → H x = x := by
  have hsrc : ∀ z, z ∈ e.source ↔ h z ∈ e.source := by
    intro z
    constructor
    · intro hz
      by_cases hzK : z ∈ K
      · exact hKs (hinv z hzK)
      · rw [hid z hzK]; exact hz
    · intro hz
      by_contra hzs
      have hzK : z ∉ K := fun hzK => hzs (hKs hzK)
      rw [hid z hzK] at hz
      exact hzs hz
  rcases e.source.eq_empty_or_nonempty with hempty | hne
  · refine ⟨Homeomorph.refl X, fun z hz => ?_, fun x _ => rfl⟩
    rw [hempty] at hz
    exact hz.elim
  have : Nonempty e.source := hne.to_subtype
  have he' : IsOpenEmbedding (e.source.domRestrict e) := e.isOpenEmbedding_restrict
  let h' : e.source ≃ₜ e.source := h.subtype hsrc
  have hK'c : IsCompact ((Subtype.val : e.source → Z) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKs]
    exact hK
  have hid' : ∀ z, z ∉ (Subtype.val : e.source → Z) ⁻¹' K → h' z = z := fun z hz => Subtype.ext (hid z hz)
  obtain ⟨H, hHe, hHid⟩ := he'.exists_transport h' hK'c hid'
  refine ⟨H, fun z hz => hHe ⟨z, hz⟩, fun x hx => hHid x ?_⟩
  rintro ⟨z', hz', rfl⟩
  exact hx ⟨z', hz', rfl⟩

end Transport

/-! ### Partial box charts -/

/-- A **partial box chart** in `X`: an open partial homeomorphism `e` of the standard model into `X` whose source
contains the closed box `{boxNorm ≤ 1}` of a box `{‖θ - θ₀‖ < R₁, ‖y‖ < R₂}` (`0 < R₁ < π`, `0 < R₂`). -/
structure PartialBoxChart (X : Type*) [TopologicalSpace X] where
  /-- The chart. -/
  e : OpenPartialHomeomorph Ambient X
  /-- The centre angle of the box. -/
  θ₀ : Real.Angle
  /-- The angular radius. -/
  R₁ : ℝ
  /-- The fibre radius. -/
  R₂ : ℝ
  hR₁ : 0 < R₁
  hR₁π : R₁ < π
  hR₂ : 0 < R₂
  /-- The closed box lies in the source of the chart. -/
  box_subset : {p : Ambient | boxNorm θ₀ R₁ R₂ p ≤ 1} ⊆ e.source

namespace PartialBoxChart

variable {X : Type*} [MetricSpace X] (c : PartialBoxChart X)

/-- The model box `{boxNorm ≤ r}`. -/
def modelBox (r : ℝ) : Set Ambient := {p | boxNorm c.θ₀ c.R₁ c.R₂ p ≤ r}

/-- The image of the closed box. -/
def closedBox : Set X := c.e '' c.modelBox 1

/-- The image of the inner half-box. -/
def halfBox : Set X := c.e '' c.modelBox (1 / 2)

theorem halfBox_subset_closedBox : c.halfBox ⊆ c.closedBox :=
  image_mono fun p hp => le_trans (show boxNorm c.θ₀ c.R₁ c.R₂ p ≤ 1 / 2 from hp) (by norm_num)

theorem isCompact_closedBox : IsCompact c.closedBox :=
  (Whitehead.isCompact_closedBox c.θ₀ c.hR₂).image_of_continuousOn (c.e.continuousOn.mono c.box_subset)

theorem isConnected_closedBox : IsConnected c.closedBox :=
  (Whitehead.isConnected_closedBox c.θ₀ c.hR₁ c.hR₁π c.hR₂).image _ (c.e.continuousOn.mono c.box_subset)

/-- The transported box shrink (partial-chart version of `BoxChart.exists_shrink`). -/
theorem exists_shrink {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X, (∀ x, x ∉ c.closedBox → H x = x) ∧ (∀ x ∈ c.closedBox, H x ∈ c.closedBox) ∧
      ∀ x ∈ c.halfBox, ∀ x' ∈ c.halfBox, dist (H x) (H x') < ε := by
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuousOn_iff.1
    ((Whitehead.isCompact_closedBox c.θ₀ c.hR₂).uniformContinuousOn_of_continuous
      (c.e.continuousOn.mono c.box_subset)) ε hε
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
  have hinv : ∀ p ∈ c.modelBox 1, h p ∈ c.modelBox 1 := fun p hp =>
    boxNorm_boxShrink_le_one c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hp
  obtain ⟨H, hHe, hHid⟩ :=
    c.e.exists_transport' h (Whitehead.isCompact_closedBox c.θ₀ c.hR₂) c.box_subset hid hinv
  refine ⟨H, hHid, ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    rw [hHe p (c.box_subset hp)]
    exact ⟨h p, hinv p hp, rfl⟩
  · rintro x ⟨p, hp, rfl⟩ x' ⟨q, hq, rfl⟩
    have hp1 : p ∈ c.modelBox 1 := le_trans (show boxNorm c.θ₀ c.R₁ c.R₂ p ≤ 1 / 2 from hp) (by norm_num)
    have hq1 : q ∈ c.modelBox 1 := le_trans (show boxNorm c.θ₀ c.R₁ c.R₂ q ≤ 1 / 2 from hq) (by norm_num)
    rw [hHe p (c.box_subset hp1), hHe q (c.box_subset hq1)]
    refine hδe (h p) (hinv p hp1) (h q) (hinv q hq1) ?_
    calc dist (h p) (h q) ≤ dist (h p) (c.θ₀, (0 : ℝ × ℂ)) + dist (h q) (c.θ₀, (0 : ℝ × ℂ)) :=
          dist_triangle_right _ _ _
      _ ≤ M * (l / 2) + M * (l / 2) :=
          add_le_add (dist_boxShrink_center_le c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hp)
            (dist_boxShrink_center_le c.θ₀ c.hR₁ c.hR₁π c.hR₂ hl hl1 hq)
      _ = M * l := by ring
      _ < δ := hMl

end PartialBoxChart

/-- **Box-chart criterion with a preliminary move, partial charts.** Same statement and proof as
`shrinksInside_of_boxCharts_of_move` with `PartialBoxChart` in place of `BoxChart`. -/
theorem shrinksInside_of_partialBoxCharts_of_move {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hT : ∀ i, ∃ (g : X ≃ₜ X) (n : ℕ) (c : Fin n → PartialBoxChart X),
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

/-! ### Standard Whitehead stages -/

namespace Whitehead

/-- The number of box shrinks provided by `exists_unclasp_tube`. -/
def unclaspK : ℕ := exists_unclasp_tube.choose

/-- The tube radius provided by `exists_unclasp_tube`. -/
def unclaspRadius : ℝ := exists_unclasp_tube.choose_spec.choose

theorem unclaspRadius_spec :
    0 < unclaspRadius ∧ whiteheadTube unclaspRadius ⊆ solidTorus 1 ∧
      ∀ p ∈ whiteheadTube unclaspRadius, boxNorm θ₀ R₁ R₂ (unclaspMove unclaspK p) ≤ 1 / 2 :=
  exists_unclasp_tube.choose_spec.choose_spec

/-- **The standard clasped tube**: the closed `unclaspRadius`-tube around the standard clasped loop. -/
def standardTube : Set Ambient := whiteheadTube unclaspRadius

theorem standardTube_subset : standardTube ⊆ solidTorus 1 := unclaspRadius_spec.2.1

theorem whiteheadLoop_subset_standardTube : whiteheadLoop ⊆ standardTube :=
  whiteheadLoop_subset_tube unclaspRadius_spec.1.le

theorem boxNorm_unclaspMove_le_half {p : Ambient} (hp : p ∈ standardTube) :
    boxNorm θ₀ R₁ R₂ (unclaspMove unclaspK p) ≤ 1 / 2 := unclaspRadius_spec.2.2 p hp

theorem solidTorus_mono {r r' : ℝ} (h : r ≤ r') : solidTorus r ⊆ solidTorus r' := fun _ hp => le_trans hp h

/-- The closed standard box lies in `solidTorus (7/8)`. -/
theorem closedBox_subset_solidTorus {p : Ambient} (hp : boxNorm θ₀ R₁ R₂ p ≤ 1) : p ∈ solidTorus (7 / 8) := by
  show ‖p.2‖ ≤ 7 / 8
  have := norm_snd_le θ₀ (R₁ := R₁) R₂_pos p
  have h2 : R₂ * boxNorm θ₀ R₁ R₂ p ≤ R₂ * 1 := mul_le_mul_of_nonneg_left hp R₂_pos.le
  unfold R₂ at h2 this
  linarith

/-- The standard partial box chart of a chart `φ` whose source contains `solidTorus 1`. -/
def standardChart {X : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph Ambient X)
    (hφ : solidTorus 1 ⊆ φ.source) : PartialBoxChart X where
  e := φ
  θ₀ := θ₀
  R₁ := R₁
  R₂ := R₂
  hR₁ := R₁_pos
  hR₁π := R₁_lt_pi
  hR₂ := R₂_pos
  box_subset := fun p hp => hφ (solidTorus_mono (by norm_num) (closedBox_subset_solidTorus hp))

end Whitehead

/-- **Standard Whitehead stages shrink (Theorem 7.4, Addenda B and D, for standard inclusions).** Suppose that for
every `i` the stage `T i` contains finitely many pairwise disjoint charted solid tori `φ k '' solidTorus 1`
(`φ k : OpenPartialHomeomorph Ambient X` with `solidTorus 1 ⊆ (φ k).source`), and every component of `T (i+1)` lies
in one of the charted standard clasped tubes `φ k '' standardTube`. Then `ShrinksInside T ∅`: the transported
unclasping moves, combined over the disjoint charted tori, carry the components of `T (i+1)` into the half-boxes
of the transported standard boxes inside `T i`. -/
theorem shrinksInside_of_standardWhiteheadStages {X : Type*} [MetricSpace X] {T : ℕ → Set X}
    (hT : ∀ i, ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient X),
      (∀ k, solidTorus 1 ⊆ (φ k).source) ∧ (∀ k, φ k '' solidTorus 1 ⊆ T i) ∧
      (Pairwise fun k k' => Disjoint (φ k '' solidTorus 1) (φ k' '' solidTorus 1)) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ φ k '' standardTube) :
    ShrinksInside T ∅ := by
  refine shrinksInside_of_partialBoxCharts_of_move fun i => ?_
  obtain ⟨n, φ, hsrc, hsub, hdisj, hcomp⟩ := hT i
  have h78 : solidTorus (7 / 8) ⊆ solidTorus 1 := solidTorus_mono (by norm_num)
  -- the transported unclasping moves, one per charted torus
  have hmove : ∀ k, ∃ H : X ≃ₜ X, (∀ z ∈ (φ k).source, H (φ k z) = φ k (unclaspMove unclaspK z)) ∧
      ∀ x, x ∉ φ k '' solidTorus (7 / 8) → H x = x := fun k =>
    (φ k).exists_transport' (unclaspMove unclaspK) (isCompact_solidTorus _) (h78.trans (hsrc k))
      (fun z hz => unclaspMove_apply_of_notMem _ hz) (fun z hz => unclaspMove_mem_solidTorus _ hz)
  choose H hH using hmove
  have hmaps : ∀ k, ∀ x ∈ φ k '' solidTorus 1, H k x ∈ φ k '' solidTorus 1 := by
    rintro k x ⟨z, hz, rfl⟩
    rw [(hH k).1 z (hsrc k hz)]
    exact ⟨_, unclaspMove_mem_solidTorus _ hz, rfl⟩
  have hid : ∀ k, ∀ x, x ∉ φ k '' solidTorus 1 → H k x = x := fun k x hx =>
    (hH k).2 x fun hx' => hx (image_mono h78 hx')
  obtain ⟨g, hg₁, hg₂⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun k => φ k '' solidTorus 1) H hdisj
    hmaps hid
  refine ⟨g, n, fun k => standardChart (φ k) (hsrc k), fun x hx => hx.elim, ?_, ?_, ?_, fun k => disjoint_empty _,
    ?_, ?_⟩
  · intro x hx
    exact hg₂ x fun k hk => hx (hsub k hk)
  · intro x hx
    by_cases htor : ∃ k, x ∈ φ k '' solidTorus 1
    · obtain ⟨k, hk⟩ := htor
      rw [hg₁ k x hk]
      have hconn : IsConnected (φ k '' solidTorus 1) :=
        (isConnected_solidTorus (by norm_num)).image _ ((φ k).continuousOn.mono (hsrc k))
      exact hconn.isPreconnected.subset_connectedComponentIn hk (hsub k) (hmaps k x hk)
    · push Not at htor
      rw [hg₂ x htor]
      exact mem_connectedComponentIn hx
  · intro k
    exact (image_mono fun p hp => h78 (closedBox_subset_solidTorus hp)).trans (hsub k)
  · intro k k' hkk'
    exact (hdisj hkk').mono (image_mono fun p hp => h78 (closedBox_subset_solidTorus hp))
      (image_mono fun p hp => h78 (closedBox_subset_solidTorus hp))
  · intro x hx
    obtain ⟨k, hk⟩ := hcomp x hx
    refine ⟨k, ?_⟩
    rintro y ⟨y', hy', rfl⟩
    obtain ⟨z, hz, rfl⟩ := hk hy'
    have hz1 : z ∈ solidTorus 1 := standardTube_subset hz
    rw [hg₁ k _ ⟨z, hz1, rfl⟩, (hH k).1 z (hsrc k hz1)]
    exact ⟨_, boxNorm_unclaspMove_le_half hz, rfl⟩

end Poincare4D.BingShrinking

end
