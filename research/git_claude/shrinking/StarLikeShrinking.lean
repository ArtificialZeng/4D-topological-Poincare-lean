import StarLikeChart
import StarLikeLevels
import NullShrinking

/-!
# Freedman's Lemma 7.1: "star-like"-equivalent elements are locally shrinkable

Freedman 1982, §7, pp. 418–419. For a countable-null decomposition of a compact metric space `X`
(encoded by a continuous `π : X → Y`) whose fibre `T = π⁻¹{y₀}` is "star-like"-equivalent
(`StarLikeChart T`), we prove `FibreLocallyShrinkable π y₀`: for every `ε > 0` and neighbourhood `U` of
`T` there is a homeomorphism `h` of `X` supported in `U` with `diam h(T) < ε` and `diam h(T') < ε` for
every fibre `T'` meeting the support. Combined with `NullShrinking` this gives Freedman's Theorem 7.2
in the compact, constant-`ε` form.

The proof follows the text. After normalising the chart (`StarLikeChart.exists_normalized`) the closed
unit ball `K₀` of the cone lies in the chart target; `δ` and `η` come from uniform continuity of the
chart and its inverse on `K₀` and its preimage. The finitely many fibres of diameter `≥ η` other than
`T` are avoided by an open saturated set `S₀ ⊆ U`, and nested levels `V_1 ⊂ ⋯ ⊂ V_n` with continuous
radius functions are chosen inside `k(S₀)` so that every fibre meeting `V_j` lies in `V_{j+1}`
(`exists_levels`). Freedman's radial homeomorphism `g` (`StarLikeLevels`, `RadialPL`) is fixed off
`V_n`, carries `V_j ∪ B_j` onto the ball `B_j` of radius `j/n`, and moves points of one fibre coherently
(`pl_pair_estimate`): `d(g w, g w') ≤ d(w, w') + 3/n`. Extending `k⁻¹ ∘ g ∘ k` by the identity
(`extendHomeomorph`) gives `h`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Topology Filter Function
open Cone PL

section Chart

variable {X Y : Type*} [TopologicalSpace X] {Z : Type*} [MetricSpace Z]

theorem isOpen_image_chart (k : PartialHomeomorph X (Cone Z)) (hkt : IsOpen k.target) {S : Set X}
    (hS : IsOpen S) (hSs : S ⊆ k.source) : IsOpen (k '' S) := by
  rw [k.image_eq_target_inter_inv_preimage hSs]
  exact k.continuousOn_symm.isOpen_inter_preimage hkt hS

/-- The saturated open set `k⁻¹(openStar r)` pushed forward by the chart: every fibre meeting a set
inside `levelSet k π r` lies in `k⁻¹(openStar r)`. -/
def levelSet (k : PartialHomeomorph X (Cone Z)) (π : X → Y) (r : Z → ℝ) : Set (Cone Z) :=
  k '' saturation π (k.source ∩ k ⁻¹' openStar r)

theorem levelSet_subset (k : PartialHomeomorph X (Cone Z)) (π : X → Y) (r : Z → ℝ) :
    levelSet k π r ⊆ openStar r := by
  rintro w ⟨x, hx, rfl⟩
  exact (saturation_subset π _ hx).2

theorem isOpen_levelSet [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [CompactSpace Z]
    (k : PartialHomeomorph X (Cone Z)) {π : X → Y}
    (hπ : Continuous π) (hks : IsOpen k.source) (hkt : IsOpen k.target) {r : Z → ℝ}
    (hrc : Continuous r) (hr : ∀ z, 0 < r z) : IsOpen (levelSet k π r) := by
  have hA : IsOpen (k.source ∩ k ⁻¹' openStar r) :=
    k.continuousOn.isOpen_inter_preimage hks (isOpen_openStar hrc hr)
  exact isOpen_image_chart k hkt (isOpen_saturation hπ hA)
    ((saturation_subset π _).trans inter_subset_left)

theorem starLike_subset_levelSet (k : PartialHomeomorph X (Cone Z)) {π : X → Y} {q : Z → ℝ}
    {T : Set X} (hT : T ⊆ k.source) (himg : k '' T = starLike q) {y₀ : Y}
    (hTy : T = π ⁻¹' {y₀}) {r : Z → ℝ} (hqr : ∀ z, q z < r z) :
    starLike q ⊆ levelSet k π r := by
  rw [← himg]
  apply image_mono
  have hTA : T ⊆ k.source ∩ k ⁻¹' openStar r := by
    intro x hx
    refine ⟨hT hx, ?_⟩
    have : k x ∈ starLike q := by rw [← himg]; exact ⟨x, hx, rfl⟩
    exact closedStar_subset_openStar hqr this
  rw [hTy] at hTA ⊢
  exact fiber_subset_saturation hTA

theorem fiber_subset_of_mem_levelSet (k : PartialHomeomorph X (Cone Z)) {π : X → Y} {r : Z → ℝ}
    {x : X} (hxs : x ∈ k.source) (hx : k x ∈ levelSet k π r) :
    π ⁻¹' {π x} ⊆ k.source ∩ k ⁻¹' openStar r := by
  obtain ⟨x', hx', hxx⟩ := hx
  have hx's : x' ∈ k.source := (saturation_subset π _ hx').1
  have := k.injOn hx's hxs hxx
  subst this
  exact fiber_subset_of_mem_saturation hx'

/-- Freedman p. 418: nested star-like neighbourhoods `V_0 ⊆ ⋯ ⊆ V_m` of `T` with continuous radius
functions inside a given open set, such that every fibre meeting `V_j` lies in `V_{j+1}`. -/
theorem exists_levels [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [CompactSpace Z]
    (k : PartialHomeomorph X (Cone Z)) {π : X → Y}
    (hπ : Continuous π) (hks : IsOpen k.source) (hkt : IsOpen k.target) {q : Z → ℝ}
    (hq : UpperSemicontinuous q) (hq0 : ∀ z, 0 ≤ q z) {T : Set X} (hT : T ⊆ k.source)
    (himg : k '' T = starLike q) {y₀ : Y} (hTy : T = π ⁻¹' {y₀}) (m : ℕ) :
    ∀ O : Set (Cone Z), IsOpen O → starLike q ⊆ O →
      ∃ r : ℕ → Z → ℝ, (∀ j, j ≤ m → Continuous (r j) ∧ ∀ z, q z < r j z) ∧
        closedStar (r m) ⊆ O ∧ ∀ j, j < m → closedStar (r j) ⊆ levelSet k π (r (j + 1)) := by
  induction m with
  | zero =>
    intro O hO hSO
    obtain ⟨r₀, hr₀c, hqr₀, hr₀W⟩ := exists_continuous_radius hq hq0 hO hSO
    exact ⟨fun _ => r₀, fun _ _ => ⟨hr₀c, hqr₀⟩, hr₀W, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    intro O hO hSO
    obtain ⟨rt, hrtc, hqrt, hrtW⟩ := exists_continuous_radius hq hq0 hO hSO
    have hpos : ∀ z, 0 < rt z := fun z => (hq0 z).trans_lt (hqrt z)
    obtain ⟨r', hr', hr'm, hnest⟩ := ih (levelSet k π rt) (isOpen_levelSet k hπ hks hkt hrtc hpos)
      (starLike_subset_levelSet k hT himg hTy hqrt)
    classical
    refine ⟨fun j => if j ≤ m then r' j else rt, ?_, ?_, ?_⟩
    · intro j _
      by_cases hjm : j ≤ m
      · simp only [hjm, ↓reduceIte]; exact hr' j hjm
      · simp only [hjm, ↓reduceIte]; exact ⟨hrtc, hqrt⟩
    · simp only [show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]; exact hrtW
    · intro j hj
      by_cases hjm : j < m
      · simp only [show j ≤ m by omega, show j + 1 ≤ m by omega, ↓reduceIte]
        exact hnest j hjm
      · have hjm' : j = m := by omega
        subst hjm'
        simp only [le_refl, show ¬ (j + 1 ≤ j) by omega, ↓reduceIte]
        exact hr'm

end Chart


section Main

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  {π : X → Y} (hπ : Continuous π)

omit [CompactSpace Y] in
include hπ in
/-- **Freedman, Lemma 7.1 (pp. 418–419), compact form.** In a countable-null decomposition of a
compact metric space, a "star-like"-equivalent fibre is locally shrinkable. -/
theorem fibreLocallyShrinkable_of_starLikeChart
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite) (y₀ : Y)
    (c₀ : StarLikeChart (π ⁻¹' {y₀})) : FibreLocallyShrinkable π y₀ := by
  obtain ⟨c, hq1, hball⟩ := c₀.exists_normalized
  intro ε hε U hU hTU
  have hTs : π ⁻¹' {y₀} ⊆ c.k.source := c.subset_source
  have himg : c.k '' (π ⁻¹' {y₀}) = starLike c.q := c.image_eq
  have hq0 := c.nonneg_q
  -- the closed unit ball `K₀` of the cone lies in the target; `M₀ = k⁻¹ K₀`
  have hK₀c : IsCompact (closedStar (fun _ : c.Z => (1 : ℝ))) :=
    isCompact_closedStar continuous_const fun _ => zero_le_one
  have hM₀c : IsCompact (c.k.symm '' closedStar (fun _ : c.Z => (1 : ℝ))) :=
    hK₀c.image_of_continuousOn (c.k.continuousOn_symm.mono hball)
  have hM₀s : c.k.symm '' closedStar (fun _ : c.Z => (1 : ℝ)) ⊆ c.k.source := by
    rintro x ⟨w, hw, rfl⟩
    exact c.k.map_target (hball hw)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hK₀c.uniformContinuousOn_of_continuous (c.k.continuousOn_symm.mono hball)) ε hε
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1
    (hM₀c.uniformContinuousOn_of_continuous (c.k.continuousOn.mono hM₀s)) (δ / 2) (by positivity)
  -- the finitely many fibres of diameter `≥ η` other than `T` form a closed set
  have hBc : IsClosed (π ⁻¹' (LargeFiberValues π η \ {y₀})) :=
    ((hnull η hη).subset sdiff_subset).isClosed.preimage hπ
  -- the open set `O ⊆ U`
  set O : Set X := U ∩ (π ⁻¹' (LargeFiberValues π η \ {y₀}))ᶜ ∩
    (c.k.source ∩ c.k ⁻¹' openStar (fun _ : c.Z => (1 : ℝ))) with hO_def
  have hO : IsOpen O := (hU.inter hBc.isOpen_compl).inter
    (c.k.continuousOn.isOpen_inter_preimage c.isOpen_source
      (isOpen_openStar continuous_const fun _ => one_pos))
  have hTO : π ⁻¹' {y₀} ⊆ O := by
    intro x hx
    have hxy : π x = y₀ := hx
    refine ⟨⟨hTU hx, fun hB => hB.2 hxy⟩, hTs hx, ?_⟩
    have : c.k x ∈ starLike c.q := (c.mem_starLike_iff (hTs hx)).2 hx
    exact closedStar_subset_openStar hq1 this
  -- its saturation `S₀`, and `k(S₀)`
  have hS₀ : IsOpen (saturation π O) := isOpen_saturation hπ hO
  have hTS₀ : π ⁻¹' {y₀} ⊆ saturation π O := fiber_subset_saturation hTO
  have hS₀O : saturation π O ⊆ O := saturation_subset π O
  have hS₀s : saturation π O ⊆ c.k.source := fun x hx => (hS₀O hx).2.1
  have hOtop : IsOpen (c.k '' saturation π O) :=
    isOpen_image_chart c.k c.isOpen_target hS₀ hS₀s
  have hSOtop : starLike c.q ⊆ c.k '' saturation π O := by
    rw [← himg]; exact image_mono hTS₀
  have hOtop1 : c.k '' saturation π O ⊆ openStar (fun _ : c.Z => (1 : ℝ)) := by
    rintro w ⟨x, hx, rfl⟩; exact (hS₀O hx).2.2
  -- the number of levels
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / δ)
  have hnpos : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 6 / δ).trans hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hnpos)
  have h3n : 3 / (n : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hnpos]
    have := (div_lt_iff₀ hδ).1 hn
    linarith
  have h1n : (0 : ℝ) < 1 / n := one_div_pos.2 hnpos
  -- nested levels `V_0 ⊆ ⋯ ⊆ V_n` inside `k(S₀)`
  obtain ⟨r, hr, hrtop, hnest⟩ := exists_levels c.k hπ c.isOpen_source c.isOpen_target c.usc_q
    hq0 hTs himg rfl n _ hOtop hSOtop
  have hrc : ∀ j, j ≤ n → Continuous (r j) := fun j hj => (hr j hj).1
  have hqr : ∀ j, j ≤ n → ∀ z, c.q z < r j z := fun j hj => (hr j hj).2
  have hrpos : ∀ j, j ≤ n → ∀ z, 0 < r j z := fun j hj z => (hq0 z).trans_lt (hqr j hj z)
  have hstep : ∀ z j, 1 ≤ j → j < n → r j z < r (j + 1) z := by
    intro z j _ hj
    have hmem : Cone.mk (z, r j z) ∈ closedStar (r j) := mk_mem_closedStar le_rfl
    exact (mem_openStar_mk (hrpos (j + 1) hj)).1 (levelSet_subset _ _ _ (hnest j hj hmem))
  have hrn1 : ∀ z, r n z < 1 := by
    intro z
    have hmem : Cone.mk (z, r n z) ∈ closedStar (r n) := mk_mem_closedStar le_rfl
    exact (mem_openStar_mk fun _ => one_pos).1 (hOtop1 (hrtop hmem))
  -- radius functions indexed by all of `ℕ`, with `rr 0 = 0`
  classical
  set rr : ℕ → c.Z → ℝ := fun j => if j = 0 then fun _ => 0 else fun z => r (min j n) z
    with hrr_def
  have hrr0 : ∀ z, rr 0 z = 0 := fun z => by simp [hrr_def]
  have hrr_eq : ∀ j, 1 ≤ j → j ≤ n → ∀ z, rr j z = r j z := fun j hj1 hjn z => by
    simp [hrr_def, show j ≠ 0 by omega, min_eq_left hjn]
  have hrrc : ∀ j, Continuous fun z => rr j z := by
    intro j
    by_cases hj : j = 0
    · have e : (fun z => rr j z) = fun _ => (0 : ℝ) := by funext z; simp [hrr_def, hj]
      rw [e]; exact continuous_const
    · have e : (fun z => rr j z) = fun z => r (min j n) z := by funext z; simp [hrr_def, hj]
      rw [e]; exact hrc _ (min_le_right _ _)
  have hLD : ∀ z, LevelData n (fun j => rr j z) := by
    intro z
    refine ⟨hn1, hrr0 z, ?_, ?_, ?_⟩
    · rw [hrr_eq 1 le_rfl hn1]; exact hrpos 1 hn1 z
    · intro j hj1 hjn
      rw [hrr_eq j hj1 hjn.le, hrr_eq (j + 1) (by omega) hjn]
      exact hstep z j hj1 hjn
    · rw [hrr_eq n hn1 le_rfl]; exact hrn1 z
  set bb : c.Z → ℕ → ℝ := fun z j => levelB n (fun i => rr i z) j with hbb_def
  set cc : c.Z → ℕ → ℝ := fun z j => levelC n (fun i => rr i z) j with hcc_def
  have hPL : ∀ z, PLData n (bb z) (cc z) := fun z => levelData (hLD z)
  have hbc : ∀ j, Continuous fun z => bb z j := fun j =>
    ((hrrc j).max continuous_const).min (hrrc n)
  have hcc : ∀ j, Continuous fun z => cc z j := fun j => continuous_const.min (hrrc n)
  have hbbn : ∀ z, bb z n = r n z := fun z => by
    show levelB n (fun i => rr i z) n = r n z
    rw [levelB_top (hLD z)]; exact hrr_eq n hn1 le_rfl z
  -- Freedman's radial homeomorphism `g`
  let g : Cone c.Z ≃ₜ Cone c.Z :=
    Cone.radialHomeomorph (fun z t => pl n (bb z) (cc z) t) (fun z t => plInv (hPL z) t)
      (fun z t ht => by rw [pl_of_nonpos (hPL z) ht]; exact ht)
      (fun z t ht => plInv_nonpos (hPL z) ht)
      (continuous_pl_family hbc hcc hPL) (continuous_plInv_family hbc hcc hPL)
      (fun z t => plInv_pl (hPL z) t) (fun z t => pl_plInv (hPL z) t)
  have hg_mk : ∀ (z : c.Z) (t : ℝ), g (Cone.mk (z, t)) = Cone.mk (z, pl n (bb z) (cc z) t) :=
    fun z t => rfl
  have hg_fix : ∀ w : Cone c.Z, w ∉ openStar (r n) → g w = w := by
    intro w hw
    induction w using Cone.ind with
    | h p =>
      obtain ⟨z, t⟩ := p
      rw [mem_openStar_mk (hrpos n le_rfl)] at hw
      push Not at hw
      rw [hg_mk, pl_of_top_le (hPL z) (by rw [hbbn]; exact hw)]
  have hg_fix' : ∀ w : Cone c.Z, w ∉ closedStar (r n) → g w = w :=
    fun w hw => hg_fix w fun h => hw (openStar_subset_closedStar _ h)
  have hKn : IsCompact (closedStar (r n)) :=
    isCompact_closedStar (hrc n le_rfl) fun z => (hrpos n le_rfl z).le
  have hKnt : closedStar (r n) ⊆ c.k.target := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hrtop hw
    exact c.k.map_source (hS₀s hx)
  -- the homeomorphism of `X`
  let h : X ≃ₜ X := extendHomeomorph c.k g hKnt hg_fix' c.isOpen_source hKn
  have hmoved : ∀ x, h x ≠ x → x ∈ c.k.symm '' closedStar (r n) := by
    intro x hx
    by_contra hxK
    exact hx (extendFun_eq_self_of_not_mem_image c.k g hg_fix' hxK)
  have hKS₀ : c.k.symm '' closedStar (r n) ⊆ saturation π O := by
    rintro x ⟨w, hw, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hrtop hw
    rw [c.k.left_inv (hS₀s hx')]; exact hx'
  -- `g` preserves the unit ball and shrinks `k(T)` into the ball of radius `1/n`
  have hgK : ∀ w ∈ openStar (fun _ : c.Z => (1 : ℝ)), g w ∈ closedStar (fun _ : c.Z => (1 : ℝ)) := by
    intro w hw
    induction w using Cone.ind with
    | h p =>
      obtain ⟨z, t⟩ := p
      rw [mem_openStar_mk (fun _ => one_pos)] at hw
      rw [hg_mk, mem_closedStar_mk (fun _ => zero_le_one)]
      show pl n (bb z) (cc z) t ≤ 1
      refine (pl_le_max (hLD z)).trans (max_le hw.le ?_)
      show rr n z ≤ 1
      rw [hrr_eq n hn1 le_rfl]; exact (hrn1 z).le
  have hgT : ∀ w ∈ starLike c.q, g w ∈ closedStar (fun _ : c.Z => 1 / (n : ℝ)) := by
    intro w hw
    induction w using Cone.ind with
    | h p =>
      obtain ⟨z, t⟩ := p
      rw [mem_closedStar_mk hq0] at hw
      rw [hg_mk, mem_closedStar_mk (fun _ => h1n.le)]
      show pl n (bb z) (cc z) t ≤ 1 / n
      have hb1 : t ≤ bb z 1 := by
        show t ≤ min (max (rr 1 z) (((1 : ℕ) : ℝ) / n)) (rr n z)
        have h1 : t < rr 1 z := by
          rw [hrr_eq 1 le_rfl hn1]; exact hw.trans_lt (hqr 1 hn1 z)
        have h1n' : rr 1 z ≤ rr n z := (hLD z).mono le_rfl hn1 le_rfl
        exact le_min (h1.le.trans (le_max_left _ _)) (h1.le.trans h1n')
      have := pl_monotone (hPL z) hb1
      rw [pl_breakpoint (hPL z) hn1] at this
      refine this.trans ?_
      show min (((1 : ℕ) : ℝ) / n) (rr n z) ≤ 1 / n
      simp
  -- the key estimate: all pairs in a fibre `F ⊆ O` meeting `V_n` are mapped `ε`-close
  have hfibre : ∀ y' : Y, π ⁻¹' {y'} ⊆ O → (∃ x₀, π x₀ = y' ∧ c.k x₀ ∈ openStar (r n)) →
      ∀ x x', π x = y' → π x' = y' → dist (h x) (h x') < ε := by
    intro y' hFO hmeet x x' hx hx'
    have hxO : x ∈ O := hFO hx
    have hx'O : x' ∈ O := hFO hx'
    have hxs : x ∈ c.k.source := hxO.2.1
    have hx's : x' ∈ c.k.source := hx'O.2.1
    have hkx : c.k x ∈ openStar (fun _ : c.Z => (1 : ℝ)) := hxO.2.2
    have hkx' : c.k x' ∈ openStar (fun _ : c.Z => (1 : ℝ)) := hx'O.2.2
    have ehx : h x = c.k.symm (g (c.k x)) := extendFun_of_mem c.k g hxs
    have ehx' : h x' = c.k.symm (g (c.k x')) := extendFun_of_mem c.k g hx's
    rw [ehx, ehx']
    apply hδ' _ (hgK _ hkx) _ (hgK _ hkx')
    by_cases hyy : y' = y₀
    · -- the fibre `T` itself: both images lie in the ball of radius `1/n`
      subst hyy
      have hw : c.k x ∈ starLike c.q := (c.mem_starLike_iff hxs).2 hx
      have hw' : c.k x' ∈ starLike c.q := (c.mem_starLike_iff hx's).2 hx'
      have h1 := (mem_closedStar_const h1n.le).1 (hgT _ hw)
      have h2 := (mem_closedStar_const h1n.le).1 (hgT _ hw')
      obtain ⟨z, hz⟩ := Cone.exists_rep (g (c.k x))
      obtain ⟨z', hz'⟩ := Cone.exists_rep (g (c.k x'))
      have hr0 := radius_nonneg (g (c.k x))
      have hr0' := radius_nonneg (g (c.k x'))
      have hd := dist_mk_le (z, radius (g (c.k x))) (z', radius (g (c.k x')))
      dsimp only at hd
      rw [← hz, ← hz', max_eq_left hr0, max_eq_left hr0'] at hd
      have habs : |radius (g (c.k x)) - radius (g (c.k x'))| ≤ 1 / n := by
        rw [abs_le]; constructor <;> linarith
      have hmin : min (radius (g (c.k x))) (radius (g (c.k x'))) ≤ 1 / n :=
        (min_le_left _ _).trans h1
      have e2 : (1 : ℝ) / n + 1 / n = 2 / n := by ring
      have e3 : (2 : ℝ) / n + 1 / n = 3 / n := by ring
      have hle : dist (g (c.k x)) (g (c.k x')) ≤ 2 / n := hd.trans (by linarith)
      have hlt : (2 : ℝ) / n < δ := by linarith
      exact lt_of_le_of_lt hle hlt
    · -- another fibre meeting `V_n`: `X`-diameter `< η`, hence cone diameter `< δ/2`
      have hy'L : y' ∉ LargeFiberValues π η := by
        intro hL
        exact hxO.1.2 ⟨by rw [hx]; exact hL, by rw [hx]; exact hyy⟩
      have hxx' : dist x x' < η := by
        by_contra hge
        push Not at hge
        exact hy'L ⟨x, x', hx, hx', hge⟩
      have hxM : x ∈ c.k.symm '' closedStar (fun _ : c.Z => (1 : ℝ)) :=
        ⟨c.k x, openStar_subset_closedStar _ hkx, c.k.left_inv hxs⟩
      have hx'M : x' ∈ c.k.symm '' closedStar (fun _ : c.Z => (1 : ℝ)) :=
        ⟨c.k x', openStar_subset_closedStar _ hkx', c.k.left_inv hx's⟩
      have hkk : dist (c.k x) (c.k x') < δ / 2 := hη' x hxM x' hx'M hxx'
      -- the level index `i₀` of the fibre
      have hex : ∃ i, 1 ≤ i ∧ ∃ x₁, π x₁ = y' ∧ c.k x₁ ∈ openStar (r i) := ⟨n, hn1, hmeet⟩
      have hi₀spec := Nat.find_spec hex
      have hi₀n : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn1, hmeet⟩
      have hi₀1 : 1 ≤ Nat.find hex := hi₀spec.1
      set i₀ := Nat.find hex with hi₀_def
      have hup : ∀ x₁, π x₁ = y' → i₀ < n → c.k x₁ ∈ openStar (r (i₀ + 1)) := by
        intro x₁ hx₁ hlt
        obtain ⟨-, x₂, hx₂, hmem⟩ := hi₀spec
        have hx₂O : x₂ ∈ O := hFO hx₂
        have hmem' : c.k x₂ ∈ levelSet c.k π (r (i₀ + 1)) :=
          hnest i₀ hlt (openStar_subset_closedStar _ hmem)
        have hsub := fiber_subset_of_mem_levelSet c.k hx₂O.2.1 hmem'
        have hx₁f : x₁ ∈ π ⁻¹' {π x₂} := by show π x₁ = π x₂; rw [hx₁, hx₂]
        exact (hsub hx₁f).2
      have hlow : ∀ x₁, π x₁ = y' → 2 ≤ i₀ → c.k x₁ ∉ openStar (r (i₀ - 1)) := by
        intro x₁ hx₁ h2 hmem
        exact Nat.find_min hex (show i₀ - 1 < i₀ by omega) ⟨by omega, x₁, hx₁, hmem⟩
      -- radial coordinates of the two points
      obtain ⟨zx, hzx⟩ := Cone.exists_rep (c.k x)
      obtain ⟨zx', hzx'⟩ := Cone.exists_rep (c.k x')
      set tx := radius (c.k x) with htx
      set tx' := radius (c.k x') with htx'
      have htx0 : 0 ≤ tx := radius_nonneg _
      have htx0' : 0 ≤ tx' := radius_nonneg _
      set m := i₀ - 1 with hm_def
      have hm1 : m + 1 ≤ n := by omega
      have hlow_t : ∀ (x₁ : X) (z₁ : c.Z) (t₁ : ℝ), π x₁ = y' → c.k x₁ = Cone.mk (z₁, t₁) →
          1 ≤ m → rr m z₁ ≤ t₁ := by
        intro x₁ z₁ t₁ hx₁ hk₁ hm
        have := hlow x₁ hx₁ (by omega)
        rw [hk₁, mem_openStar_mk (hrpos m (by omega))] at this
        push Not at this
        rwa [hrr_eq m hm (by omega)]
      have hup_t : ∀ (x₁ : X) (z₁ : c.Z) (t₁ : ℝ), π x₁ = y' → c.k x₁ = Cone.mk (z₁, t₁) →
          (m + 2 ≤ n ∧ t₁ < rr (m + 2) z₁) ∨ (m + 2 = n + 1 ∧ t₁ < 1) := by
        intro x₁ z₁ t₁ hx₁ hk₁
        by_cases hlt : i₀ < n
        · left
          refine ⟨by omega, ?_⟩
          have := hup x₁ hx₁ hlt
          rw [hk₁, mem_openStar_mk (hrpos (i₀ + 1) hlt)] at this
          rw [hrr_eq (m + 2) (by omega) (by omega)]
          have e : m + 2 = i₀ + 1 := by omega
          rw [e]; exact this
        · right
          refine ⟨by omega, ?_⟩
          have hk : c.k x₁ ∈ openStar (fun _ : c.Z => (1 : ℝ)) := (hFO hx₁).2.2
          rw [hk₁, mem_openStar_mk (fun _ => one_pos)] at hk
          exact hk
      -- the pair estimate in both orders
      have hpair : pl n (bb zx') (cc zx') tx' - pl n (bb zx) (cc zx) tx ≤ |tx' - tx| + 2 / n :=
        pl_pair_estimate (hLD zx) (hLD zx') hm1 htx0 htx0' (hlow_t x zx tx hx hzx)
          (hup_t x' zx' tx' hx' hzx')
      have hpair' : pl n (bb zx) (cc zx) tx - pl n (bb zx') (cc zx') tx' ≤ |tx - tx'| + 2 / n :=
        pl_pair_estimate (hLD zx') (hLD zx) hm1 htx0' htx0 (hlow_t x' zx' tx' hx' hzx')
          (hup_t x zx tx hx hzx)
      have hA0 : 0 ≤ pl n (bb zx) (cc zx) tx := pl_nonneg (hPL zx) htx0
      have hA0' : 0 ≤ pl n (bb zx') (cc zx') tx' := pl_nonneg (hPL zx') htx0'
      have hAle : pl n (bb zx) (cc zx) tx ≤ tx + 1 / n := pl_le_add (hLD zx) htx0
      have hAle' : pl n (bb zx') (cc zx') tx' ≤ tx' + 1 / n := pl_le_add (hLD zx') htx0'
      -- assemble the cone distance
      rw [hzx, hzx', hg_mk, hg_mk]
      show cdist (zx, pl n (bb zx) (cc zx) tx) (zx', pl n (bb zx') (cc zx') tx') < δ
      have hkk' : cdist (zx, tx) (zx', tx') < δ / 2 := by
        rw [hzx, hzx'] at hkk; exact hkk
      unfold cdist at hkk' ⊢
      dsimp only at hkk' ⊢
      rw [max_eq_left htx0, max_eq_left htx0'] at hkk'
      rw [max_eq_left hA0, max_eq_left hA0']
      set ρ := min (dist zx zx') 1 with hρ
      have hρ0 : 0 ≤ ρ := le_min dist_nonneg zero_le_one
      have hρ1 : ρ ≤ 1 := min_le_right _ _
      have habs : |pl n (bb zx) (cc zx) tx - pl n (bb zx') (cc zx') tx'| ≤ |tx - tx'| + 2 / n := by
        rw [abs_sub_comm tx' tx] at hpair
        rw [abs_le]
        constructor <;> linarith
      have hmin : min (pl n (bb zx) (cc zx) tx) (pl n (bb zx') (cc zx') tx') ≤
          min tx tx' + 1 / n := by
        rw [← min_add_add_right]
        exact min_le_min hAle hAle'
      have hprod : min (pl n (bb zx) (cc zx) tx) (pl n (bb zx') (cc zx') tx') * ρ ≤
          min tx tx' * ρ + 1 / n := by
        calc _ ≤ (min tx tx' + 1 / n) * ρ := mul_le_mul_of_nonneg_right hmin hρ0
          _ = min tx tx' * ρ + 1 / n * ρ := add_mul _ _ _
          _ ≤ min tx tx' * ρ + 1 / n := by
            have : 1 / (n : ℝ) * ρ ≤ 1 / n := mul_le_of_le_one_right h1n.le hρ1
            linarith
      have e3 : (2 : ℝ) / n + 1 / n = 3 / n := by ring
      linarith
  -- the three clauses of `FibreLocallyShrinkable`
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x hxU
    by_contra hne
    exact hxU (hS₀O (hKS₀ (hmoved x hne))).1.1
  · intro x x' hx hx'
    have hxT : c.k x ∈ openStar (r n) := by
      have : c.k x ∈ starLike c.q := (c.mem_starLike_iff (hTs hx)).2 hx
      exact closedStar_subset_openStar (hqr n le_rfl) this
    exact hfibre y₀ hTO ⟨x, hx, hxT⟩ x x' hx hx'
  · intro y' x₀ hx₀ hmv x x' hx hx'
    have hx₀S : x₀ ∈ saturation π O := hKS₀ (hmoved x₀ hmv)
    have hFO : π ⁻¹' {y'} ⊆ O := by
      rw [← hx₀]; exact fiber_subset_of_mem_saturation hx₀S
    have hx₀s : x₀ ∈ c.k.source := hS₀s hx₀S
    have hk₀ : c.k x₀ ∈ openStar (r n) := by
      by_contra hcon
      apply hmv
      show extendFun c.k g x₀ = x₀
      rw [extendFun_of_mem c.k g hx₀s, hg_fix _ hcon, c.k.left_inv hx₀s]
    exact hfibre y' hFO ⟨x₀, hx₀, hk₀⟩ x x' hx hx'

omit [MetricSpace Y] [CompactSpace X] [CompactSpace Y] in
/-- A fibre with at most one point is locally shrinkable (take `h = id`). -/
theorem fibreLocallyShrinkable_of_subsingleton (π : X → Y) (y : Y) (hs : (π ⁻¹' {y}).Subsingleton) :
    FibreLocallyShrinkable π y := by
  intro ε hε U _ _
  refine ⟨Homeomorph.refl X, fun _ _ => by simp, ?_, ?_⟩
  · intro x x' hx hx'
    have hxx : x = x' := hs hx hx'
    subst hxx
    simpa using hε
  · intro y' x₀ _ hne
    exact absurd (by simp) hne

include hπ in
/-- **Freedman, Theorem 7.2 (p. 417), compact constant-`ε` form.** A countable-null decomposition of a
compact metric space all of whose nondegenerate elements are "star-like"-equivalent is shrinkable. -/
theorem shrinkable_of_countableNull_of_starLike
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y}))) :
    Shrinkable π := by
  refine shrinkable_of_countableNull_of_locallyShrinkable π hπ hnull fun y => ?_
  by_cases hnt : (π ⁻¹' {y}).Nontrivial
  · obtain ⟨c⟩ := hstar y hnt
    exact fibreLocallyShrinkable_of_starLikeChart hπ hnull y c
  · exact fibreLocallyShrinkable_of_subsingleton π y (Set.not_nontrivial_iff.1 hnt)

include hπ in
/-- Theorem 7.2 with the Bing criterion: the quotient map is approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_countableNull_of_starLike (hsurj : Function.Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y}))) :
    NearHomeomorphism π :=
  nearHomeomorphism_of_shrinkable π hπ hsurj (shrinkable_of_countableNull_of_starLike hπ hnull hstar)

end Main

end Poincare4D.BingShrinking

end
