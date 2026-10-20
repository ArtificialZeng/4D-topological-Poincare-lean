import ActualBoundaryPsiSourceCover

/-!
# CP2.4: the normalized pants map is onto the kept page

Same task (CL-ACTUAL-BOUNDARY-PSI), CP2.

* `mem_levelPants_of`: the level normalization pulls the reference pants back into the level pants. It fixes
  `‖q‖ ≥ 4` and moves the hole disks rigidly onto the reference holes.
* `pageStr_kept_ne_band`: a stretched kept point is never an interior band point. The band abscissa `xOfX` is strictly
  between the stretched edges.
* `kept_eq_gK`: every kept page point is `gK w` with `w ∈ Kpage`. This uses `gF_surj`; the fibre law handles the
  right band edge.
* `W_kept_mem`: the shear carries `π '' Kpage` into the floor-chart image `π '' Lpage`.
* **`lamN_onto`**: every kept page point is `Λ_n q` with `q ∈ refPants`.
* **`slab_eq_slabPoint`**: every slab point over a kept page point is a slab point `slabPoint Λ_n θ q` with
  `q ∈ levelPants θ`.

Not claimed: the target side, `χ`, CP2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open TorusCore (π Tor)

variable (s : Bool)

/-! ### The level normalization pulls the reference pants back -/

theorem mem_levelPants_of (θ : ℝ) {q : ℂ} (h : levelNormal s θ q ∈ refPants) : q ∈ levelPants s θ := by
  obtain ⟨h8, hh⟩ := h
  refine ⟨?_, ?_⟩
  · by_contra hq
    rw [mem_closedBall_zero_iff, not_le] at hq
    rw [levelNormal_of_far s θ (by linarith)] at h8
    exact absurd (mem_closedBall_zero_iff.1 h8) (not_le.mpr hq)
  · rintro (h1 | h3)
    · apply hh; left
      have hw : ‖q - holeI s θ‖ < 1 / 32 := by rw [← dist_eq_norm]; exact h1
      have hrot := levelNormal_near_holeI s θ (q - holeI s θ) hw.le
      rw [show holeI s θ + (q - holeI s θ) = q by ring] at hrot
      rw [mem_ball, dist_eq_norm, hrot,
        show (1 : ℂ) + rotI s θ (q - holeI s θ) - 1 = rotI s θ (q - holeI s θ) by ring, norm_rotI]
      exact hw
    · apply hh; right
      have hw : ‖q - holeIII s θ‖ < 1 / 32 := by rw [← dist_eq_norm]; exact h3
      have hrot := levelNormal_near_holeIII s θ (q - holeIII s θ) hw.le
      rw [show holeIII s θ + (q - holeIII s θ) = q by ring] at hrot
      rw [mem_ball, dist_eq_norm, hrot,
        show (-1 : ℂ) + rotIII s θ (q - holeIII s θ) - -1 = rotIII s θ (q - holeIII s θ) by ring, norm_rotIII]
      exact hw

/-! ### Kept page points are kept chart points -/

theorem pageStr_kept_ne_band {k : Page s} (hk : k ∈ keptPage s) {u : Icc (1 / 4 : ℝ) (3 / 4)}
    (h1 : 1 / 4 < (u : ℝ)) (h2 : (u : ℝ) < 3 / 4) (z : loopCircle) :
    pageStr s thF k ≠ bandPiece s (u, z) := by
  intro he
  have hlo : eL s thF < xOfX s u := by
    rw [← xOfX_left]; exact xOfX_strictMonoOn s ⟨le_rfl, by norm_num⟩ ⟨u.2.1, u.2.2⟩ h1
  have hhi : xOfX s u < eR s thF := by
    rw [← xOfX_right]; exact xOfX_strictMonoOn s ⟨u.2.1, u.2.2⟩ ⟨by norm_num, le_rfl⟩ h2
  by_cases hr : k ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [pageStr_chart] at he
    unfold bandPiece at he
    have hy := congrArg (fun p : loopCircle × Strip s => (p.2 : ℝ)) (pageChart_injective s he)
    simp only [stripStr] at hy
    have hkept := hk y rfl
    rcases le_or_gt 0 (y.2 : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at hkept
      have := (levelStr_strictMonoOn_right s thF).monotoneOn (Set.mem_Ici.mpr le_rfl) (show (y.2 : ℝ) ∈ Ici (rho s) from hkept)
        hkept
      rw [levelStr_rho] at this
      linarith
    · rw [abs_of_neg h0] at hkept
      have := (levelStr_strictMonoOn_left s thF).monotoneOn (show (y.2 : ℝ) ∈ Iic (-rho s) by
        show (y.2 : ℝ) ≤ -rho s; linarith) (Set.mem_Iic.mpr le_rfl) (by linarith)
      rw [levelStr_neg_rho] at this
      linarith
  · rw [pageStr_of_not_mem s thF hr] at he
    exact hr ⟨_, he.symm⟩

theorem kept_eq_gK (h : HRegion s) {k : Page s} (hk : k ∈ keptPage s) : ∃ w ∈ Kpage, gK s h w = k := by
  obtain ⟨w, hw, he⟩ := gF_surj s h (pageStr s thF k)
  have hinj : ∀ {a b : Page s}, pageStr s thF a = pageStr s thF b → a = b := fun hab =>
    (pageStrHomeo s thF_mem).injective hab
  by_cases hwK : w ∈ Kpage
  · exact ⟨w, hwK, hinj (by rw [← gF_K s h hwK]; exact he)⟩
  · have hwB : w ∈ Bstrip := hw.resolve_left hwK
    obtain ⟨b1, b2, b3, b4⟩ := hwB
    rcases lt_or_eq_of_le b2 with hlt | heq
    · -- an interior band point: impossible
      have h14 : 1 / 4 < w.re := by
        by_contra hle
        exact hwK (mem_Kpage_of_le hw (not_lt.mp hle))
      rw [gF_B s h ⟨b1, b2, b3, b4⟩] at he
      unfold bandLift at he
      exact absurd he.symm (pageStr_kept_ne_band s hk (u := clampBand w.re)
        (by rw [clampBand_val b1 b2]; exact h14) (by rw [clampBand_val b1 b2]; exact hlt) _)
    · -- the right band edge is the left kept edge through the fibre law
      have hw' : (⟨w.re - 1, w.im⟩ : ℂ) ∈ Kpage :=
        side_mem_Kpage (by rw [heq]; norm_num) b3 b4
      have hπ : π w = π ⟨w.re - 1, w.im⟩ := by
        apply TorusCore.π_eq_π_iff.mpr; refine ⟨1, 0, Complex.ext ?_ ?_⟩ <;> simp
      have hf := gF_fib s h w hw _ (Or.inl hw') hπ
      exact ⟨_, hw', hinj (by rw [← gF_K s h hw', ← hf]; exact he)⟩

variable (kW : ℤ)

/-- **The shear carries the kept lift region into the floor-chart image.** -/
theorem W_kept_mem {w : ℂ} (hw : w ∈ Kpage) :
    Wsh s kW (π w) ∈ TorusCore.floorChart '' TorusCore.floorPage := by
  rw [TorusCore.image_floorChart, Wsh_π]
  obtain ⟨hre1, hre2, him1, him2⟩ := Kpage_re hw
  obtain ⟨y0, hy0, hy1, n, hn⟩ := frac_rep (w.im + Gsh s kW w.re + 1 / 2)
  refine ⟨⟨w.re, y0 - 1 / 2⟩, ⟨abs_le.2 ⟨by linarith, hre2⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · by_contra hlt
    have hlt' := not_le.mp hlt
    simp only at hlt'
    have hre : -1 / 40 ≤ w.re ∧ w.re ≤ 1 / 40 := by constructor <;> nlinarith [sq_nonneg (y0 - 1 / 2)]
    have hy : |y0 - 1 / 2| < 1 / 40 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w.re]
    have hG : Gsh s kW w.re = 1 / 4 := by
      rw [Gsh_eq s kW (by linarith) (by linarith), G0_corner s kW hre.1 hre.2]
    rw [hG] at hn
    have hy' := abs_lt.mp hy
    have hn1 : n = 1 := by
      have h1 : (n : ℝ) < 2 := by linarith
      have h2 : (0 : ℝ) < n := by linarith
      have h1' : n < 2 := by exact_mod_cast h1
      have h2' : 0 < n := by exact_mod_cast h2
      omega
    subst hn1
    push_cast at hn
    -- then `w` is in the open corner disk about `c₀`
    have hball : w ∈ ball OutsideCells.Target.c0 (1 / 40) := by
      rw [mem_ball, dist_eq_norm]
      have hsq := OutsideCells.Target.normSq_sub_c0 w
      have hn0 := norm_nonneg (w - OutsideCells.Target.c0)
      have : w.re ^ 2 + (w.im - 3 / 4) ^ 2 < 1 / 1600 := by
        have : w.im - 3 / 4 = y0 - 1 / 2 := by linarith
        rw [this]; exact hlt'
      nlinarith
    rcases hw with ⟨-, -, -, h4⟩ | ⟨-, hb⟩
    · rw [mem_ball, dist_eq_norm] at hball
      have := Complex.abs_im_le_norm (w - OutsideCells.Target.c0)
      simp only [Complex.sub_im, OutsideCells.Target.c0] at this
      rw [abs_le] at this
      linarith [this.1]
    · exact hb hball
  · apply TorusCore.π_eq_π_iff.mpr
    refine ⟨0, -n, Complex.ext ?_ ?_⟩
    · simp
    · simp; linarith

/-- **The normalized pants map is onto the kept page.** -/
theorem lamN_onto (h : HRegion s) {k : Page s} (hk : k ∈ keptPage s) : ∃ q ∈ refPants, lamN s kW h q = k := by
  obtain ⟨w, hw, rfl⟩ := kept_eq_gK s h hk
  obtain ⟨q', hq', he⟩ := W_kept_mem s kW hw
  have hq'R : q' ∈ refPants := by rw [← floorPage_eq_refPants]; exact hq'
  refine ⟨levelNormal s TorusCore.thF' q', levelNormal_mem s hq'R, ?_⟩
  rw [lamN_of_mem s kW h (levelNormal_mem s hq'R)]
  apply Gtor_eq s h _ hw
  rw [lnInv_levelNormal, he, Homeomorph.symm_apply_apply]

/-- **Slab points over kept page points are slab points of `Λ_n`.** -/
theorem slab_eq_slabPoint (h : HRegion s) {θ : ℝ} {k : Page s} (hk : k ∈ keptPage s) :
    ∃ q ∈ levelPants s θ, lowerS s (slabMap s θ k : GlobalSelfPlumbing.Space s) = slabPoint s (lamNMap s kW h) θ q := by
  obtain ⟨q₀, hq₀, he⟩ := lamN_onto s kW h hk
  obtain ⟨q, hq⟩ := (levelNormal_bijective s θ).2 q₀
  refine ⟨q, mem_levelPants_of s θ (by rw [hq]; exact hq₀), ?_⟩
  unfold slabPoint
  show _ = lowerS s (slabMap s θ (lamN s kW h (levelNormal s θ q)) : GlobalSelfPlumbing.Space s)
  rw [hq, he]

end Poincare4D.ActualBoundaryPsi
