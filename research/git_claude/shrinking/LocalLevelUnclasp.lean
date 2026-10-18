import LevelUnclasp

/-!
# Local unclasping of level-type stages (Freedman Theorem 7.4 Addendum D, §8 Step 1 and Lemma 8.1)

In the design of §5 (pp. 401–403) the 4-dimensional stages are `X_n = ⋃ X^e_n × I_e`: 3-dimensional ramified
Whitehead stages times Cantor intervals. Inside the chart of one stage torus `T × I`, a child is
`T' × I'` with `T'` a Whitehead double of `T` and `I'` the lower (or upper) third of `I`, and the middle third of `I`
is free. Hence the child can be unclasped **locally**: lift its hook into the free levels, rotate the lifted hook past
the other hook, and shrink the result in a box ("the inclusions `T_{i+1} ⊂ T_i` are now null isotopic … so `T_{i+1}`
may be shrunk small inside `T_i`", Addendum B, p. 423–424; Addendum D, p. 424). This is different from Theorem 7.4
proper (all levels occupied), which needs the global twist of `LevelUnclasp`.

Model configuration: in `solidTorus 1` the child is `localTube = levelTube (1/64) × [-1/32, 0]` and the levels above are
free. The move is `boxShrinkIter ∘ localTwist ∘ levelLift (localBump)`. This file proves:

* `shrinksInside_of_chartedTubeMove`: the stage criterion for any tube `N ⊆ solidTorus 1` and any move supported in
  `solidTorus (7/8)` that carries `N` into the inner half of a box inside `solidTorus (7/8)` (the proof of
  `shrinksInside_of_standardWhiteheadStages` with the tube and move abstracted);
* the refined hook classification, the local bump and twist, the box-fit lemma for the moved `localTube`, and
  `shrinksInside_of_localLevelStages`: stages whose next components lie in charted `localTube`s shrink.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function Real Whitehead

/-- **Stage criterion for a charted tube with a box move.** -/
theorem shrinksInside_of_chartedTubeMove {X : Type*} [MetricSpace X] {T : ℕ → Set X} (N : Set Ambient)
    (M : Ambient ≃ₜ Ambient) (θ₀ : Real.Angle) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂)
    (hbox : ∀ p, boxNorm θ₀ R₁ R₂ p ≤ 1 → p ∈ solidTorus (7 / 8))
    (hMid : ∀ p, p ∉ solidTorus (7 / 8) → M p = p) (hMmem : ∀ p ∈ solidTorus (7 / 8), M p ∈ solidTorus (7 / 8))
    (hN : N ⊆ solidTorus 1) (hMN : ∀ p ∈ N, boxNorm θ₀ R₁ R₂ (M p) ≤ 1 / 2)
    (hT : ∀ i, ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient X),
      (∀ k, solidTorus 1 ⊆ (φ k).source) ∧ (∀ k, φ k '' solidTorus 1 ⊆ T i) ∧
      (Pairwise fun k k' => Disjoint (φ k '' solidTorus 1) (φ k' '' solidTorus 1)) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ φ k '' N) :
    ShrinksInside T ∅ := by
  refine shrinksInside_of_partialBoxCharts_of_move fun i => ?_
  obtain ⟨n, φ, hsrc, hsub, hdisj, hcomp⟩ := hT i
  have h78 : solidTorus (7 / 8) ⊆ solidTorus 1 := solidTorus_mono (by norm_num)
  have hMmem1 : ∀ p ∈ solidTorus 1, M p ∈ solidTorus 1 := by
    intro p hp
    by_cases h : p ∈ solidTorus (7 / 8)
    · exact h78 (hMmem p h)
    · rw [hMid p h]; exact hp
  have hmove : ∀ k, ∃ H : X ≃ₜ X, (∀ z ∈ (φ k).source, H (φ k z) = φ k (M z)) ∧
      ∀ x, x ∉ φ k '' solidTorus (7 / 8) → H x = x := fun k =>
    (φ k).exists_transport' M (isCompact_solidTorus _) (h78.trans (hsrc k)) hMid hMmem
  choose H hH using hmove
  have hmaps : ∀ k, ∀ x ∈ φ k '' solidTorus 1, H k x ∈ φ k '' solidTorus 1 := by
    rintro k x ⟨z, hz, rfl⟩
    rw [(hH k).1 z (hsrc k hz)]
    exact ⟨_, hMmem1 z hz, rfl⟩
  have hid : ∀ k, ∀ x, x ∉ φ k '' solidTorus 1 → H k x = x := fun k x hx =>
    (hH k).2 x fun hx' => hx (image_mono h78 hx')
  obtain ⟨g, hg₁, hg₂⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun k => φ k '' solidTorus 1) H hdisj
    hmaps hid
  let c : Fin n → PartialBoxChart X := fun k =>
    { e := φ k, θ₀ := θ₀, R₁ := R₁, R₂ := R₂, hR₁ := hR₁, hR₁π := hR₁π, hR₂ := hR₂,
      box_subset := fun p hp => hsrc k (h78 (hbox p hp)) }
  refine ⟨g, n, c, fun x hx => hx.elim, ?_, ?_, ?_, fun k => disjoint_empty _, ?_, ?_⟩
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
    exact (image_mono fun p hp => h78 (hbox p hp)).trans (hsub k)
  · intro k k' hkk'
    exact (hdisj hkk').mono (image_mono fun p hp => h78 (hbox p hp)) (image_mono fun p hp => h78 (hbox p hp))
  · intro x hx
    obtain ⟨k, hk⟩ := hcomp x hx
    refine ⟨k, ?_⟩
    rintro y ⟨y', hy', rfl⟩
    obtain ⟨z, hz, rfl⟩ := hk hy'
    have hz1 : z ∈ solidTorus 1 := hN hz
    rw [hg₁ k _ ⟨z, hz1, rfl⟩, (hH k).1 z (hsrc k hz1)]
    exact ⟨_, hMN z hz, rfl⟩

namespace Whitehead

/-! ### Refined classification on the clasp arc -/

/-- On the `1/64`-tube over the clasp arc: the hook bump is `1` left of `9/64` or `0` right of `-9/64`. -/
theorem bHook_refined_of_mem_levelTube {q : Real.Angle × ℂ} (hq : q ∈ levelTube (1 / 64)) (hq1 : ‖q.1‖ ≤ 3 / 8) :
    (bHook q.1.toReal q.2 = 1 ∧ q.1.toReal ≤ 9 / 64) ∨ (bHook q.1.toReal q.2 = 0 ∧ -(9 / 64) ≤ q.1.toReal) := by
  have hu : |q.1.toReal| ≤ 3 / 8 := by rw [← norm_angle_eq_abs_toReal]; exact hq1
  simp only [levelTube, mem_iUnion] at hq
  obtain ⟨x, hx, hqx⟩ := hq
  have hd : dist q x ≤ 1 / 64 := mem_closedBall.1 hqx
  have hsmall : ∀ {t : ℝ} {w : ℂ}, |t| ≤ 3 / 8 → dist q (lpt t w) ≤ 1 / 64 → |q.1.toReal - t| ≤ 1 / 64 :=
    fun ht hd' => abs_toReal_sub_le hq1 ht (dist_lpt_le hd').1
  have hstrand : ∀ {t : ℝ} {w : ℂ}, 3 / 8 ≤ |t| → |t| ≤ π → dist q (lpt t w) ≤ 1 / 64 →
      (bHook q.1.toReal q.2 = 1 ∧ q.1.toReal ≤ 9 / 64) ∨ (bHook q.1.toReal q.2 = 0 ∧ -(9 / 64) ≤ q.1.toReal) := by
    intro t w ht1 ht2 hd'
    have h := le_abs_toReal_of_strand ht1 ht2 (dist_lpt_le hd').1
    rcases le_or_gt 0 q.1.toReal with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact Or.inr ⟨bHook_eq_zero_of_le _ (by linarith), by linarith⟩
    · rw [abs_of_neg h0] at h
      exact Or.inl ⟨bHook_eq_one_of_le _ (by linarith), by linarith⟩
  simp only [levelLoop, lStrandR, lStrandL, lHookALeg, lHookABar, lHookBLeg, lHookBBar, lConn, mem_union,
    mem_image, or_assoc] at hx
  rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ |
    ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · have h0 : 0 < t := by linarith [ht.1]
    exact hstrand (by rw [abs_of_pos h0]; exact ht.1) (by rw [abs_of_pos h0]; exact ht.2) hd
  · have h0 : 0 < t := by linarith [ht.1]
    exact hstrand (by rw [abs_of_pos h0]; exact ht.1) (by rw [abs_of_pos h0]; exact ht.2) hd
  · have h0 : t < 0 := by linarith [ht.2]
    exact hstrand (by rw [abs_of_neg h0]; linarith [ht.2]) (by rw [abs_of_neg h0]; linarith [ht.1]) hd
  · have h0 : t < 0 := by linarith [ht.2]
    exact hstrand (by rw [abs_of_neg h0]; linarith [ht.2]) (by rw [abs_of_neg h0]; linarith [ht.1]) hd
  · have h := hsmall (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩) hd
    rw [abs_le] at h
    exact Or.inl ⟨bHook_of_hookALeg hq1 ht.1 ht.2 (by simp [lq]) (by simp [lq]) hd, by linarith [ht.2]⟩
  · have h := hsmall (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩) hd
    rw [abs_le] at h
    exact Or.inl ⟨bHook_of_hookALeg hq1 ht.1 ht.2 (by simp [lq]) (by simp [lq]) hd, by linarith [ht.2]⟩
  · have h := hsmall ((abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)).le.trans (by norm_num)) hd
    rw [abs_le] at h
    exact Or.inl ⟨bHook_of_hookABar hq1 hd, by linarith⟩
  · have h := hsmall (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) hd
    rw [abs_le] at h
    exact Or.inr ⟨bHook_of_hookBLeg hq1 ht.1 ht.2 (by simp [liq]) (by simp [liq]) hd, by linarith [ht.1]⟩
  · have h := hsmall (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) hd
    rw [abs_le] at h
    exact Or.inr ⟨bHook_of_hookBLeg hq1 ht.1 ht.2 (by simp [liq]) (by simp [liq]) hd, by linarith [ht.1]⟩
  · have h := hsmall (by rw [abs_neg]; exact (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)).le.trans (by norm_num)) hd
    rw [abs_le] at h
    exact Or.inr ⟨bHook_of_hookBBar hq1 hd, by linarith⟩
  · have h := hsmall (abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)).le hd
    rw [abs_le] at h
    exact Or.inr ⟨bHook_of_conn hq1 hd, by linarith⟩
  · have h := hsmall (abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)).le hd
    rw [abs_le] at h
    exact Or.inr ⟨bHook_of_conn hq1 hd, by linarith⟩

/-! ### The local lift bump: `1` near hook A only -/

/-- The local bump on the real line: the hook bump, cut off by a ramp from `1` at `-3/8` to `0` at `-1/2`. -/
def βLoc (u : ℝ) (w : ℂ) : ℝ := min (bHook u w) (clamp01 ((u + 1 / 2) * 8))

theorem continuous_βLoc : Continuous fun p : ℝ × ℂ => βLoc p.1 p.2 :=
  continuous_bHook.min (continuous_clamp01.comp ((continuous_fst.add continuous_const).mul continuous_const))

theorem βLoc_nonneg (u : ℝ) (w : ℂ) : 0 ≤ βLoc u w := le_min (bHook_nonneg u w) (clamp01_nonneg _)
theorem βLoc_le_one (u : ℝ) (w : ℂ) : βLoc u w ≤ 1 := (min_le_left _ _).trans (bHook_le_one u w)

theorem βLoc_eq_zero {u : ℝ} (w : ℂ) (h : 1 / 2 ≤ |u|) : βLoc u w = 0 := by
  unfold βLoc
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [bHook_eq_zero_of_le w (by linarith)]
    exact min_eq_left (clamp01_nonneg _)
  · rw [abs_of_neg h0] at h
    rw [clamp01_of_nonpos (by nlinarith)]
    exact min_eq_right (bHook_nonneg u w)

theorem βLoc_of_le {u : ℝ} (w : ℂ) (h : -(3 / 8) ≤ u) : βLoc u w = bHook u w := by
  unfold βLoc
  rw [clamp01_of_one_le (by nlinarith)]
  exact min_eq_left (bHook_le_one u w)

theorem continuous_βLoc_toReal : Continuous fun q : Real.Angle × ℂ => βLoc q.1.toReal q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.1 = π
  · have hopen : {r : Real.Angle × ℂ | 1 / 2 < ‖r.1‖} ∈ 𝓝 q := by
      refine (continuous_fst.norm.continuousAt).preimage_mem_nhds (Ioi_mem_nhds ?_)
      rw [hq, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
      linarith [Real.two_le_pi]
    have hev : (fun r : Real.Angle × ℂ => βLoc r.1.toReal r.2) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hopen] with r hr
      exact βLoc_eq_zero _ (by rw [← norm_angle_eq_abs_toReal]; exact hr.le)
    exact continuousAt_const.congr hev.symm
  · have hg : ContinuousAt (fun r : Real.Angle × ℂ => (r.1.toReal, r.2)) q :=
      (ContinuousAt.comp (f := fun r : Real.Angle × ℂ => r.1) (continuousAt_toReal hq)
        continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    exact ContinuousAt.comp (f := fun r : Real.Angle × ℂ => (r.1.toReal, r.2)) continuous_βLoc.continuousAt hg

/-- The lift bump of the local unclasping. -/
def localBump : LevelBump where
  b q := taper ‖q.2‖ * βLoc q.1.toReal q.2
  continuous := (continuous_taper.comp continuous_snd.norm).mul continuous_βLoc_toReal
  nonneg q := mul_nonneg (taper_nonneg _) (βLoc_nonneg _ _)
  le_one q := by
    simpa using mul_le_mul (taper_le_one ‖q.2‖) (βLoc_le_one q.1.toReal q.2) (βLoc_nonneg _ _) zero_le_one
  vanish q hq := by rw [taper_of_le_abs (by rw [abs_norm]; exact hq), zero_mul]

theorem localBump_b_of_le {q : Real.Angle × ℂ} (hq : ‖q.2‖ ≤ 3 / 4) : localBump.b q = βLoc q.1.toReal q.2 := by
  show taper ‖q.2‖ * βLoc q.1.toReal q.2 = βLoc q.1.toReal q.2
  rw [taper_of_abs_le (by rw [abs_norm]; exact hq), one_mul]

/-! ### The local twist: rotate the lifted levels by `-1/2` -/

/-- The rotation angle: `-(1/2) · clamp01 (32 y₁)` on `|y₁|, ‖w‖ ≤ 3/4`, tapered to `0` near the boundary. -/
def ψLoc (y : ℝ × ℂ) : ℝ := -(1 / 2) * clamp01 (32 * y.1) * (taper y.1 * taper ‖y.2‖)

theorem continuous_ψLoc : Continuous ψLoc :=
  (continuous_const.mul (continuous_clamp01.comp (continuous_const.mul continuous_fst))).mul
    ((continuous_taper.comp continuous_fst).mul (continuous_taper.comp continuous_snd.norm))

/-- The local twist. -/
def localTwist : Ambient ≃ₜ Ambient := circleShear ψLoc continuous_ψLoc

theorem ψLoc_of_le {y : ℝ × ℂ} (h1 : |y.1| ≤ 3 / 4) (h2 : ‖y.2‖ ≤ 3 / 4) :
    ψLoc y = -(1 / 2) * clamp01 (32 * y.1) := by
  unfold ψLoc
  rw [taper_of_abs_le h1, taper_of_abs_le (by rw [abs_norm]; exact h2)]
  ring

theorem localTwist_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : localTwist p = p := by
  refine circleShear_apply_of_eq_zero _ _ ?_
  have h : 7 / 8 < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at h
  unfold ψLoc
  rcases h with h | h
  · rw [taper_of_le_abs h.le]; ring
  · rw [taper_of_le_abs (show 7 / 8 ≤ |‖p.2.2‖| by rw [abs_norm]; exact h.le)]; ring

end Whitehead

namespace Whitehead

/-! ### The local tube and the box fit -/

/-- **The local level tube**: the `1/64`-tube around the standard level-clasped loop over the levels `[-1/32, 0]`;
the levels above are free. -/
def localTube : Set Ambient := {p | levelProj p ∈ levelTube (1 / 64) ∧ -(1 / 32) ≤ p.2.1 ∧ p.2.1 ≤ 0}

/-- The local lift: raise the levels near hook A by `1/16`. -/
def localLift : Ambient ≃ₜ Ambient := levelLift localBump (1 / 16) (by norm_num) le_rfl

/-- The box of the local unclasping: centred at the antipode of `-1/4`, almost the whole circle. -/
def locθ₀ : Real.Angle := ((π - 1 / 4 : ℝ) : Real.Angle)
def locR₁ : ℝ := π - 1 / 64
def locR₂ : ℝ := 7 / 8
def locR₀ : ℝ := max ((π - 7 / 64) / (π - 1 / 64)) (17 / 56)

theorem locR₁_pos : 0 < locR₁ := by unfold locR₁; linarith [Real.two_le_pi]
theorem locR₁_lt_pi : locR₁ < π := by unfold locR₁; linarith
theorem locR₂_pos : 0 < locR₂ := by unfold locR₂; norm_num
theorem locR₀_lt_one : locR₀ < 1 := by
  unfold locR₀
  refine max_lt ?_ (by norm_num)
  rw [div_lt_one (by linarith [Real.two_le_pi])]
  linarith

theorem norm_snd_snd_le_of_mem_localTube {p : Ambient} (hp : p ∈ localTube) : ‖p.2.2‖ ≤ 17 / 64 := by
  have h := norm_snd_le_of_mem_levelTube hp.1
  have h' : ‖(levelProj p).2‖ = ‖p.2.2‖ := rfl
  linarith

theorem localTube_subset : localTube ⊆ solidTorus 1 := by
  intro p hp
  have hw := norm_snd_snd_le_of_mem_localTube hp
  show ‖p.2‖ ≤ 1
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  exact ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, by linarith⟩

/-- The angle after the lift and the twist, as a real number: `u - κ/2`, where `κ ∈ [0,1]` records how much of the
lift happened. It avoids the arc `(-23/64, -9/64)`. -/
theorem localAngle_mem {p : Ambient} (hp : p ∈ localTube) :
    let u := p.1.toReal
    let κ := clamp01 (32 * (p.2.1 + 1 / 16 * βLoc u p.2.2))
    (-π ≤ u - κ / 2 ∧ u - κ / 2 ≤ -(23 / 64)) ∨ (-(9 / 64) ≤ u - κ / 2 ∧ u - κ / 2 ≤ π) := by
  intro u κ
  have hu1 : -π < u := Real.Angle.neg_pi_lt_toReal _
  have hu2 : u ≤ π := Real.Angle.toReal_le_pi _
  have hy1 : -(1 / 32) ≤ p.2.1 := hp.2.1
  have hy2 : p.2.1 ≤ 0 := hp.2.2
  have hκ0 : 0 ≤ κ := clamp01_nonneg _
  have hκ1 : κ ≤ 1 := clamp01_le_one _
  have hπ := Real.two_le_pi
  rcases le_or_gt (1 / 2) |u| with hbig | hsmall
  · have hβ : βLoc u p.2.2 = 0 := βLoc_eq_zero _ hbig
    have hκ : κ = 0 := by
      show clamp01 (32 * (p.2.1 + 1 / 16 * βLoc u p.2.2)) = 0
      rw [hβ]; exact clamp01_of_nonpos (by linarith)
    rw [hκ]
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hbig; right; constructor <;> linarith
    · rw [abs_of_neg h0] at hbig; left; constructor <;> linarith
  · rcases le_or_gt |u| (3 / 8) with hclasp | hmid
    · have hq : (p.1, p.2.2) ∈ levelTube (1 / 64) := hp.1
      have hq1 : ‖p.1‖ ≤ 3 / 8 := by rw [norm_angle_eq_abs_toReal]; exact hclasp
      rw [abs_le] at hclasp
      have hβ : βLoc u p.2.2 = bHook u p.2.2 := βLoc_of_le _ hclasp.1
      rcases bHook_refined_of_mem_levelTube hq hq1 with ⟨h1, hu⟩ | ⟨h0, hu⟩
      · have h1' : bHook u p.2.2 = 1 := h1
        have hκ : κ = 1 := by
          show clamp01 (32 * (p.2.1 + 1 / 16 * βLoc u p.2.2)) = 1
          rw [hβ, h1']; exact clamp01_of_one_le (by linarith)
        rw [hκ]; left; constructor <;> linarith
      · have h0' : bHook u p.2.2 = 0 := h0
        have hκ : κ = 0 := by
          show clamp01 (32 * (p.2.1 + 1 / 16 * βLoc u p.2.2)) = 0
          rw [hβ, h0']; exact clamp01_of_nonpos (by linarith)
        rw [hκ]; right; constructor <;> linarith
    · rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at hmid hsmall
        have hβ : βLoc u p.2.2 = 0 := by
          rw [βLoc_of_le _ (by linarith)]; exact bHook_eq_zero_of_le _ (by linarith)
        have hκ : κ = 0 := by
          show clamp01 (32 * (p.2.1 + 1 / 16 * βLoc u p.2.2)) = 0
          rw [hβ]; exact clamp01_of_nonpos (by linarith)
        rw [hκ]; right; constructor <;> linarith
      · rw [abs_of_neg h0] at hmid hsmall
        left; constructor <;> linarith

/-- **The box fit**: after the local lift and twist, the local tube lies in the box of norm `≤ locR₀ < 1`. -/
theorem boxNorm_localTwist_localLift_le {p : Ambient} (hp : p ∈ localTube) :
    boxNorm locθ₀ locR₁ locR₂ (localTwist (localLift p)) ≤ locR₀ := by
  have hw := norm_snd_snd_le_of_mem_localTube hp
  have hy1 : -(1 / 32) ≤ p.2.1 := hp.2.1
  have hy2 : p.2.1 ≤ 0 := hp.2.2
  set β := βLoc p.1.toReal p.2.2 with hβdef
  have hβ0 : 0 ≤ β := βLoc_nonneg _ _
  have hβ1 : β ≤ 1 := βLoc_le_one _ _
  have hlift : localLift p = (p.1, (p.2.1 + 1 / 16 * β, p.2.2)) := by
    unfold localLift
    rw [levelLift_apply, localBump_b_of_le (q := (p.1, p.2.2)) (by linarith),
      tap_of_abs_le (by rw [abs_le]; constructor <;> linarith)]
  have hlev : |p.2.1 + 1 / 16 * β| ≤ 3 / 4 := by rw [abs_le]; constructor <;> nlinarith
  have htw : localTwist (localLift p) =
      (p.1 + ((-(1 / 2) * clamp01 (32 * (p.2.1 + 1 / 16 * β)) : ℝ) : Real.Angle), (p.2.1 + 1 / 16 * β, p.2.2)) := by
    rw [hlift]
    unfold localTwist
    rw [circleShear_apply, ψLoc_of_le hlev (by linarith)]
  rw [htw]
  set κ := clamp01 (32 * (p.2.1 + 1 / 16 * β)) with hκdef
  have hang : p.1 + ((-(1 / 2) * κ : ℝ) : Real.Angle) = ((p.1.toReal - κ / 2 : ℝ) : Real.Angle) := by
    rw [show p.1.toReal - κ / 2 = p.1.toReal + -(1 / 2) * κ by ring, Real.Angle.coe_add, Real.Angle.coe_toReal]
  have hmem := localAngle_mem hp
  simp only at hmem
  rw [← hβdef, ← hκdef] at hmem
  set v := p.1.toReal - κ / 2 with hvdef
  have hπ := Real.two_le_pi
  have hnorm : ‖((v : ℝ) : Real.Angle) - locθ₀‖ ≤ π - 7 / 64 := by
    unfold locθ₀
    rw [← Real.Angle.coe_sub]
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show v - (π - 1 / 4) = (v - (π - 1 / 4) + 2 * π) - 2 * π by ring, Real.Angle.coe_sub (v - (π - 1 / 4) + 2 * π),
        Real.Angle.coe_two_pi, sub_zero, norm_angle_coe (by rw [abs_le]; constructor <;> linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_le]
      constructor <;> linarith
  have hfib : ‖((p.2.1 + 1 / 16 * β : ℝ), p.2.2)‖ ≤ 17 / 64 := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨⟨by linarith, by nlinarith⟩, hw⟩
  show max (‖(p.1 + ((-(1 / 2) * κ : ℝ) : Real.Angle)) - locθ₀‖ / locR₁)
    (‖((p.2.1 + 1 / 16 * β : ℝ), p.2.2)‖ / locR₂) ≤ locR₀
  rw [hang]
  unfold locR₀
  refine max_le_max ?_ ?_
  · exact div_le_div_of_nonneg_right hnorm locR₁_pos.le
  · unfold locR₂
    rw [div_le_iff₀ (by norm_num)]
    linarith

end Whitehead

namespace Whitehead

/-! ### The local move -/

/-- **The local unclasping move**: lift, twist, then `k` box shrinks with factor `1/2`. -/
def localMove (k : ℕ) : Ambient ≃ₜ Ambient :=
  (localLift.trans localTwist).trans
    (boxShrinkIter locθ₀ locR₁_pos locR₁_lt_pi locR₂_pos (l := 1 / 2) (by norm_num) (by norm_num) k)

theorem localMove_apply (k : ℕ) (p : Ambient) :
    localMove k p = boxShrinkIter locθ₀ locR₁_pos locR₁_lt_pi locR₂_pos (l := 1 / 2) (by norm_num) (by norm_num) k
      (localTwist (localLift p)) := rfl

theorem localMove_apply_of_notMem (k : ℕ) {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : localMove k p = p := by
  have hl : localLift p = p := levelLift_apply_of_notMem localBump _ _ hp
  rw [localMove_apply, hl, localTwist_apply_of_notMem hp]
  refine boxShrinkIter_apply_of_notMem_box _ _ _ _ _ _ k ?_
  rintro ⟨-, h⟩
  exact hp (show ‖p.2‖ ≤ 7 / 8 from by unfold locR₂ at h; exact h.le)

theorem localMove_mem (k : ℕ) {p : Ambient} (hp : p ∈ solidTorus (7 / 8)) : localMove k p ∈ solidTorus (7 / 8) := by
  rw [localMove_apply]
  refine boxShrinkIter_mem_solidTorus _ _ _ _ _ _ k ?_
  unfold localTwist
  rw [circleShear_mem_solidTorus_iff]
  exact levelLift_mem_solidTorus localBump _ _ le_rfl hp

theorem mem_solidTorus_of_boxNorm_le_one {p : Ambient} (h : boxNorm locθ₀ locR₁ locR₂ p ≤ 1) :
    p ∈ solidTorus (7 / 8) := by
  have h2 : ‖p.2‖ / locR₂ ≤ 1 := (le_max_right _ _).trans h
  rw [div_le_one locR₂_pos] at h2
  unfold locR₂ at h2
  exact h2

/-- Enough box shrinks carry the moved local tube into the inner half box. -/
theorem exists_localMove_le_half : ∃ k : ℕ, ∀ p ∈ localTube, boxNorm locθ₀ locR₁ locR₂ (localMove k p) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_boxShrinkIter_le_half locθ₀ locR₁_pos locR₁_lt_pi locR₂_pos (l := 1 / 2)
    (by norm_num) (by norm_num) locR₀_lt_one
  exact ⟨k, fun p hp => by rw [localMove_apply]; exact hk _ (boxNorm_localTwist_localLift_le hp)⟩

end Whitehead

/-- **Local level stages shrink** (Freedman Theorem 7.4 Addendum D for level-type stages): if every stage carries
finitely many pairwise disjoint charted model tori and every component of the next stage lies in the charted local
level tube `localTube` (a Whitehead double times the lower part of the level interval, the levels above free), then
the stages shrink. -/
theorem shrinksInside_of_localLevelStages {X : Type*} [MetricSpace X] {T : ℕ → Set X}
    (hT : ∀ i, ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient X),
      (∀ k, solidTorus 1 ⊆ (φ k).source) ∧ (∀ k, φ k '' solidTorus 1 ⊆ T i) ∧
      (Pairwise fun k k' => Disjoint (φ k '' solidTorus 1) (φ k' '' solidTorus 1)) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ φ k '' localTube) :
    ShrinksInside T ∅ := by
  obtain ⟨k, hk⟩ := exists_localMove_le_half
  exact shrinksInside_of_chartedTubeMove localTube (localMove k) locθ₀ locR₁_pos locR₁_lt_pi locR₂_pos
    (fun p hp => mem_solidTorus_of_boxNorm_le_one hp) (fun p hp => localMove_apply_of_notMem k hp)
    (fun p hp => localMove_mem k hp) localTube_subset hk hT

end Poincare4D.BingShrinking
