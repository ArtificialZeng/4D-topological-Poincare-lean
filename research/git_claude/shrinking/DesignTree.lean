import WhiteheadChartStages

/-!
# The design tree: ramified, signed, Cantor-level Whitehead stages (model side)

Freedman 1982 §5–§8: the 4-dimensional stages of the design are `X_n = ⋃_{|e| = n - 1} X^e_n × I_e`, where the
`X^e_n` are 3-dimensional ramified Whitehead stages with `±` clasps and the `I_e` are Cantor intervals. In the
model `Ambient = Real.Angle × ℝ × ℂ` this is a tree of charted solid tori:

* every torus has `r` parallel sub-tori `σ j` (in the `w`-direction of its chart), each carrying a sign;
* every sub-torus carries two children, the standard clasped Whitehead child `childD c` (`tubeChart` times a
  level map onto a lower or an upper sub-interval of the free levels, followed by the strand shift), reflected by
  `w ↦ w̄` for the sign `-`.

This file: the generalized children `childD c` and their properties (part 1); the placements; the tree and the
shrinking theorem (later parts).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real Filter

/-! ### Level maps of the children -/

/-- The level map `y ↦ c + (y - cz)/1024` of a child in the level sub-interval around `c`. -/
def lvlMap (c : ℝ) : ℝ ≃ₜ ℝ where
  toFun y := c + (y - cz) / 1024
  invFun y := cz + 1024 * (y - c)
  left_inv y := by dsimp only; ring
  right_inv y := by dsimp only; ring
  continuous_toFun := continuous_const.add ((continuous_id.sub continuous_const).div_const _)
  continuous_invFun := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

theorem lvlMap_apply (c y : ℝ) : lvlMap c y = c + (y - cz) / 1024 := rfl

/-- The two level centres: the plane level `cz` (lower child) and `-1/256` (upper child). -/
def lvlC (b : Bool) : ℝ := if b then -(1 / 256) else cz

theorem lvlC_bounds (b : Bool) : -(1 / 64) ≤ lvlC b ∧ lvlC b ≤ -(1 / 256) := by
  cases b <;> simp [lvlC, cz] <;> norm_num

theorem lvlMap_mem {b : Bool} {y : ℝ} (hy : |y| ≤ 2) : -(1 / 32) ≤ lvlMap (lvlC b) y ∧ lvlMap (lvlC b) y ≤ 0 := by
  have h := abs_le.1 hy
  have hc := lvlC_bounds b
  rw [lvlMap_apply]
  unfold cz
  constructor <;> linarith [h.1, h.2, hc.1, hc.2]

theorem lvlMap_lt {y y' : ℝ} (hy : |y| ≤ 2) (hy' : |y'| ≤ 2) : lvlMap (lvlC false) y < lvlMap (lvlC true) y' := by
  have h := abs_le.1 hy
  have h' := abs_le.1 hy'
  rw [lvlMap_apply, lvlMap_apply]
  simp only [lvlC, Bool.false_eq_true, ↓reduceIte]
  unfold cz
  linarith [h.1, h.2, h'.1, h'.2]

/-! ### The generalized child -/

/-- The unshifted child chart in the level sub-interval around `c`. -/
def child₀D (c : ℝ) : OpenPartialHomeomorph Ambient Ambient := levelProd tubeChart (lvlMap c)

/-- **The child chart** in the level sub-interval around `c`, with the second strand shifted. -/
def childD (c : ℝ) : OpenPartialHomeomorph Ambient Ambient := (child₀D c).trans shiftMap.toOpenPartialHomeomorph

theorem childD_apply (c : ℝ) (p : Ambient) : childD c p = shiftMap (child₀D c p) := rfl

theorem child₀D_apply (c : ℝ) (p : Ambient) :
    child₀D c p = ((tubeChart (p.1, p.2.2)).1, (lvlMap c p.2.1, (tubeChart (p.1, p.2.2)).2)) := rfl

theorem solidTorus_subset_childD_source (c : ℝ) : solidTorus 2 ⊆ (childD c).source := by
  intro p hp
  rw [childD, OpenPartialHomeomorph.trans_source]
  refine ⟨?_, by simp⟩
  have hp' : ‖p.2‖ ≤ 2 := hp
  show (p.1, p.2.2) ∈ tubeChart.source
  exact mem_tubeChart_source (show ‖p.2.2‖ < wtR by unfold wtR; linarith [norm_snd_snd_le (p := p)])

theorem child₀D_mem_localTube (b : Bool) {p : Ambient} (hp : p ∈ solidTorus 2) :
    child₀D (lvlC b) p ∈ localTube := by
  have hp' : ‖p.2‖ ≤ 2 := hp
  have hl := lvlMap_mem (b := b) ((abs_snd_fst_le (p := p)).trans hp')
  exact ⟨tubeChart_mem_levelTube ((norm_snd_snd_le (p := p)).trans hp'), hl.1, hl.2⟩

theorem childD_mem_relLocalTube (b : Bool) {p : Ambient} (hp : p ∈ solidTorus 2) :
    childD (lvlC b) p ∈ relLocalTube :=
  ⟨child₀D (lvlC b) p, child₀D_mem_localTube b hp, rfl⟩

theorem childD_mem_solidTorus (b : Bool) {p : Ambient} (hp : p ∈ solidTorus 2) :
    childD (lvlC b) p ∈ solidTorus 2 :=
  relLocalTube_subset_solidTorus (childD_mem_relLocalTube b hp)

/-- The lower and the upper child are disjoint. -/
theorem childD_disjoint {p p' : Ambient} (hp : p ∈ solidTorus 2) (hp' : p' ∈ solidTorus 2) :
    childD (lvlC false) p ≠ childD (lvlC true) p' := by
  intro h
  have hl := child₀D_mem_localTube false hp
  have hl' := child₀D_mem_localTube true hp'
  rw [childD_apply, childD_apply, shiftMap_apply_of_mem hl, shiftMap_apply_of_mem hl'] at h
  have h1 := congrArg Prod.fst h
  have h22 := congrArg (fun q : Ambient => q.2.2) h
  have h21 := congrArg (fun q : Ambient => q.2.1) h
  simp only at h1 h22 h21
  rw [h1, h22] at h21
  have hp2 : ‖p.2‖ ≤ 2 := hp
  have hp2' : ‖p'.2‖ ≤ 2 := hp'
  have hlt := lvlMap_lt ((abs_snd_fst_le (p := p)).trans hp2) ((abs_snd_fst_le (p := p')).trans hp2')
  have e1 : (child₀D (lvlC false) p).2.1 = lvlMap (lvlC false) p.2.1 := rfl
  have e2 : (child₀D (lvlC true) p').2.1 = lvlMap (lvlC true) p'.2.1 := rfl
  rw [e1, e2] at h21
  linarith

/-- On the plane slice the child acts by `w ↦ lq + r w` (levels by `lvlMap`). -/
theorem childD_apply_of_slice (b : Bool) {p : Ambient} (hp : p ∈ solidTorus 2) (hθ : p.1 = locθ₀) :
    childD (lvlC b) p = (locθ₀, (lvlMap (lvlC b) p.2.1, lq + (wtr : ℂ) * p.2.2)) := by
  have hloc := child₀D_mem_localTube b hp
  rw [childD_apply, shiftMap_apply_of_mem hloc]
  have h0 : child₀D (lvlC b) p = (locθ₀, (lvlMap (lvlC b) p.2.1, lq + (wtr : ℂ) * p.2.2)) := by
    rw [child₀D_apply, hθ, tubeChart_locθ₀]
  rw [h0]
  have hw : ‖(wtr : ℂ) * p.2.2‖ ≤ 1 / 64 := by
    have hp' : ‖p.2‖ ≤ 2 := hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
    unfold wtr; linarith [norm_snd_snd_le (p := p)]
  have hb : shiftB (locθ₀, lq + (wtr : ℂ) * p.2.2) = 0 :=
    shiftB_eq_zero_of_far (norm_two_lq_add_le (by rw [add_sub_cancel_left]; exact hw))
  simp only [hb, mul_zero, add_zero]

theorem childD_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) (hp2 : p ∈ solidTorus 2) :
    childD (lvlC false) p ∈ relPlane := by
  rw [childD_apply_of_slice false hp2 hp.1]
  refine ⟨rfl, ?_⟩
  show lvlMap (lvlC false) p.2.1 = cz
  rw [lvlMap_apply, hp.2]
  simp [lvlC]

theorem mem_relPlane_of_childD (b : Bool) {p : Ambient} (hp2 : p ∈ solidTorus 2)
    (h : childD (lvlC b) p ∈ relPlane) : p ∈ relPlane := by
  have hloc := child₀D_mem_localTube b hp2
  have hlq := norm_sub_lq_le_of_mem_relLocalTube_of_mem_relPlane (childD_mem_relLocalTube b hp2) h
  rw [childD_apply, shiftMap_apply_of_mem hloc] at h hlq
  obtain ⟨h1, h2⟩ := h
  have hθ : (tubeChart (p.1, p.2.2)).1 = locθ₀ := h1
  have hw : ‖(tubeChart (p.1, p.2.2)).2 - lq‖ ≤ 1 / 64 := hlq
  have hb : shiftB ((child₀D (lvlC b) p).1, (child₀D (lvlC b) p).2.2) = 0 :=
    shiftB_eq_zero_of_far (norm_two_lq_add_le hw)
  have h2' : lvlMap (lvlC b) p.2.1 + 1 / 16 * shiftB ((child₀D (lvlC b) p).1, (child₀D (lvlC b) p).2.2) = cz := h2
  rw [hb, mul_zero, add_zero, lvlMap_apply] at h2'
  have hp' : ‖p.2‖ ≤ 2 := hp2
  have hy := abs_le.1 ((abs_snd_fst_le (p := p)).trans hp')
  refine ⟨fst_eq_locθ₀_of_tubeChart (by
    show (p.1, p.2.2) ∈ tubeChart.source
    exact mem_tubeChart_source (show ‖p.2.2‖ < wtR by unfold wtR; linarith [norm_snd_snd_le (p := p)])) hθ hw, ?_⟩
  show p.2.1 = cz
  cases b
  · simp only [lvlC, Bool.false_eq_true, ↓reduceIte] at h2'; linarith
  · simp only [lvlC, ↓reduceIte] at h2'; unfold cz at h2' ⊢; linarith [hy.1, hy.2]

/-! ### Placements: parallel sub-tori and the reflection -/

/-- The parallel sub-torus map `(θ, y, w) ↦ (θ, y, v + ρ w)`. -/
def subTorus (v : ℂ) (ρ : ℝ) (hρ : ρ ≠ 0) : Ambient ≃ₜ Ambient where
  toFun p := (p.1, (p.2.1, v + (ρ : ℂ) * p.2.2))
  invFun p := (p.1, (p.2.1, (p.2.2 - v) / (ρ : ℂ)))
  left_inv p := by
    have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ this]
  right_inv p := by
    have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
    simp only [mul_div_cancel₀ _ this, add_sub_cancel]
  continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_snd))))
  continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (((continuous_snd.comp continuous_snd).sub continuous_const).div_const _))

theorem subTorus_apply (v : ℂ) (ρ : ℝ) (hρ : ρ ≠ 0) (p : Ambient) :
    subTorus v ρ hρ p = (p.1, (p.2.1, v + (ρ : ℂ) * p.2.2)) := rfl

/-- The reflection `(θ, y, w) ↦ (θ, y, w̄)` (the sign `-` of a clasp). -/
def reflW : Ambient ≃ₜ Ambient where
  toFun p := (p.1, (p.2.1, (starRingEnd ℂ) p.2.2))
  invFun p := (p.1, (p.2.1, (starRingEnd ℂ) p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (Complex.continuous_conj.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (Complex.continuous_conj.comp (continuous_snd.comp continuous_snd)))

theorem reflW_apply (p : Ambient) : reflW p = (p.1, (p.2.1, (starRingEnd ℂ) p.2.2)) := rfl

/-- The reflection, or the identity, according to the sign. -/
def signMap (s : Bool) : Ambient ≃ₜ Ambient := if s then reflW else Homeomorph.refl Ambient

theorem norm_snd_reflW (p : Ambient) : ‖(reflW p).2‖ = ‖p.2‖ := by
  rw [reflW_apply]
  simp only [Prod.norm_def, Complex.norm_conj]

theorem signMap_mem_solidTorus (s : Bool) {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) : signMap s p ∈ solidTorus r := by
  cases s
  · exact hp
  · show ‖(reflW p).2‖ ≤ r; rw [norm_snd_reflW]; exact hp

theorem signMap_fst (s : Bool) (p : Ambient) : (signMap s p).1 = p.1 := by cases s <;> rfl
theorem signMap_snd_fst (s : Bool) (p : Ambient) : (signMap s p).2.1 = p.2.1 := by cases s <;> rfl

theorem mem_relPlane_signMap_iff (s : Bool) (p : Ambient) : signMap s p ∈ relPlane ↔ p ∈ relPlane := by
  show (signMap s p).1 = locθ₀ ∧ (signMap s p).2.1 = cz ↔ p.1 = locθ₀ ∧ p.2.1 = cz
  rw [signMap_fst, signMap_snd_fst]

theorem norm_signMap_snd_snd_sub (s : Bool) (p q : Ambient) :
    ‖(signMap s p).2.2 - (signMap s q).2.2‖ = ‖p.2.2 - q.2.2‖ := by
  cases s
  · rfl
  · show ‖(starRingEnd ℂ) p.2.2 - (starRingEnd ℂ) q.2.2‖ = ‖p.2.2 - q.2.2‖
    rw [← map_sub, Complex.norm_conj]

/-! ### The sub-torus layout -/

/-- Centre of the `j`-th of `r` parallel sub-tori. -/
def vPos (r j : ℕ) : ℂ := ((-1 + (2 * j + 1) / r : ℝ) : ℂ)
/-- Radius scale of the parallel sub-tori. -/
def ρPos (r : ℕ) : ℝ := 1 / (4 * r)

theorem ρPos_pos {r : ℕ} (hr : 0 < r) : 0 < ρPos r := by
  unfold ρPos; have : (0 : ℝ) < r := by exact_mod_cast hr
  positivity

theorem ρPos_le {r : ℕ} (hr : 0 < r) : ρPos r ≤ 1 / 4 := by
  unfold ρPos
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem norm_vPos {r j : ℕ} (hj : j < r) : ‖vPos r j‖ ≤ 1 - 1 / r := by
  unfold vPos
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hr : (0 : ℝ) < r := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hj)
  have hj' : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · have : 1 / (r : ℝ) ≤ (2 * j + 1) / r := div_le_div_of_nonneg_right (by linarith) hr.le
    linarith
  · have : (2 * (j : ℝ) + 1) / r + 1 / r ≤ 2 := by
      rw [← add_div, div_le_iff₀ hr]; linarith
    linarith

theorem norm_vPos_add {r j : ℕ} (hj : j < r) : ‖vPos r j‖ + 2 * ρPos r ≤ 2 := by
  have h1 := norm_vPos hj
  have hr : (0 : ℝ) < r := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hj)
  have h2 : 2 * ρPos r ≤ 1 / r := by
    unfold ρPos; rw [show 2 * (1 / (4 * (r : ℝ))) = 1 / (2 * r) by field_simp; ring]
    exact one_div_le_one_div_of_le hr (by linarith)
  have h3 : 0 < 1 / (r : ℝ) := by positivity
  linarith

theorem norm_vPos_sub {r i j : ℕ} (hij : i ≠ j) : 2 / (r : ℝ) ≤ ‖vPos r i - vPos r j‖ := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0; simp
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  unfold vPos
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show -1 + (2 * (i : ℝ) + 1) / r - (-1 + (2 * j + 1) / r) = 2 * ((i : ℝ) - j) / r by field_simp; ring,
    abs_div, abs_mul, abs_two, abs_of_pos hr]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  rw [div_le_div_iff_of_pos_right hr]
  linarith

theorem subTorus_mem_solidTorus {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hv : ‖v‖ + 2 * ρ ≤ 2) {p : Ambient}
    (hp : p ∈ solidTorus 2) : subTorus v ρ hρ.ne' p ∈ solidTorus 2 := by
  have hp' : ‖p.2‖ ≤ 2 := hp
  show ‖((p.2.1, v + (ρ : ℂ) * p.2.2) : ℝ × ℂ)‖ ≤ 2
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(_root_.norm_fst_le p.2).trans hp', ?_⟩
  have h2 := (_root_.norm_snd_le p.2).trans hp'
  calc ‖v + (ρ : ℂ) * p.2.2‖ ≤ ‖v‖ + ‖(ρ : ℂ) * p.2.2‖ := norm_add_le _ _
    _ = ‖v‖ + ρ * ‖p.2.2‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    _ ≤ ‖v‖ + ρ * 2 := by gcongr
    _ ≤ 2 := by linarith

theorem dist_subTorus_le {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (p q : Ambient) :
    dist (subTorus v ρ hρ.ne' p) (subTorus v ρ hρ.ne' q) ≤ dist p q := by
  have h : dist (v + (ρ : ℂ) * p.2.2) (v + (ρ : ℂ) * q.2.2) ≤ dist p.2.2 q.2.2 := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    calc ρ * ‖p.2.2 - q.2.2‖ ≤ 1 * ‖p.2.2 - q.2.2‖ := by gcongr
      _ = ‖p.2.2 - q.2.2‖ := one_mul _
  calc dist (subTorus v ρ hρ.ne' p) (subTorus v ρ hρ.ne' q)
      = max (dist p.1 q.1) (max (dist p.2.1 q.2.1) (dist (v + (ρ : ℂ) * p.2.2) (v + (ρ : ℂ) * q.2.2))) := by
        rw [subTorus_apply, subTorus_apply, Prod.dist_eq, Prod.dist_eq]
    _ ≤ max (dist p.1 q.1) (max (dist p.2.1 q.2.1) (dist p.2.2 q.2.2)) := max_le_max le_rfl (max_le_max le_rfl h)
    _ = dist p q := by rw [Prod.dist_eq (x := p), Prod.dist_eq (x := p.2)]

theorem dist_signMap (s : Bool) (p q : Ambient) : dist (signMap s p) (signMap s q) = dist p q := by
  cases s
  · rfl
  · show dist (reflW p) (reflW q) = dist p q
    have h : dist ((starRingEnd ℂ) p.2.2) ((starRingEnd ℂ) q.2.2) = dist p.2.2 q.2.2 := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
    calc dist (reflW p) (reflW q)
        = max (dist p.1 q.1) (max (dist p.2.1 q.2.1) (dist ((starRingEnd ℂ) p.2.2) ((starRingEnd ℂ) q.2.2))) := by
          rw [reflW_apply, reflW_apply, Prod.dist_eq, Prod.dist_eq]
      _ = dist p q := by rw [h, Prod.dist_eq (x := p), Prod.dist_eq (x := p.2)]

/-! ### The design tree -/

/-- **A design tree**: tori `N k` at depth `k` (one root), ramification `r k a` with signs, and for every torus of
depth `k + 1` its parent position `(a, j)` and its level half `b`. -/
structure DesignTree where
  N : ℕ → Type
  fin : ∀ k, Fintype (N k)
  uniq : Unique (N 0)
  r : ∀ k, N k → ℕ
  sgn : ∀ k (a : N k), Fin (r k a) → Bool
  parent : ∀ k, N (k + 1) → (Σ a : N k, Fin (r k a)) × Bool
  parent_inj : ∀ k, Function.Injective (parent k)

namespace DesignTree

variable (D : DesignTree)

instance (k : ℕ) : Fintype (D.N k) := D.fin k

/-- The placement of the `j`-th sub-torus of torus `a`, reflected for the sign `-`. -/
def place (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) : Ambient ≃ₜ Ambient :=
  (signMap (D.sgn k a j)).trans (subTorus (vPos (D.r k a) j) (ρPos (D.r k a)) (ρPos_pos (Fin.pos j)).ne')

/-- **The model charts** of the tori: `χ (k + 1) a' = childD ≫ place ≫ χ k a`. -/
def χ : ∀ k, D.N k → OpenPartialHomeomorph Ambient Ambient
  | 0, _ => OpenPartialHomeomorph.refl Ambient
  | k + 1, a' => (childD (lvlC (D.parent k a').2)).trans
      ((D.place k (D.parent k a').1.1 (D.parent k a').1.2).toOpenPartialHomeomorph.trans
        (χ k (D.parent k a').1.1))

/-- The model charts of the sub-tori (the charts used by the stage criterion). -/
def ξ (k : ℕ) (i : Σ a : D.N k, Fin (D.r k a)) : OpenPartialHomeomorph Ambient Ambient :=
  (D.place k i.1 i.2).toOpenPartialHomeomorph.trans (D.χ k i.1)

theorem χ_succ_apply (k : ℕ) (a' : D.N (k + 1)) (p : Ambient) :
    D.χ (k + 1) a' p = D.χ k (D.parent k a').1.1
      (D.place k (D.parent k a').1.1 (D.parent k a').1.2 (childD (lvlC (D.parent k a').2) p)) := rfl

theorem ξ_apply (k : ℕ) (i : Σ a : D.N k, Fin (D.r k a)) (p : Ambient) :
    D.ξ k i p = D.χ k i.1 (D.place k i.1 i.2 p) := rfl

theorem place_apply (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) (p : Ambient) :
    D.place k a j p = subTorus (vPos (D.r k a) j) (ρPos (D.r k a)) (ρPos_pos (Fin.pos j)).ne'
      (signMap (D.sgn k a j) p) := rfl

theorem place_mem_solidTorus (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) {p : Ambient} (hp : p ∈ solidTorus 2) :
    D.place k a j p ∈ solidTorus 2 := by
  rw [place_apply]
  exact subTorus_mem_solidTorus (ρPos_pos (Fin.pos j)) (norm_vPos_add j.2) (signMap_mem_solidTorus _ hp)

theorem χ_spec : ∀ k (a : D.N k), solidTorus 2 ⊆ (D.χ k a).source ∧ ∀ p ∈ solidTorus 2, D.χ k a p ∈ solidTorus 2
  | 0, _ => ⟨fun _ _ => mem_univ _, fun _ hp => hp⟩
  | k + 1, a' => by
      obtain ⟨h1, h2⟩ := χ_spec k (D.parent k a').1.1
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · show p ∈ ((childD (lvlC (D.parent k a').2)).trans
          ((D.place k (D.parent k a').1.1 (D.parent k a').1.2).toOpenPartialHomeomorph.trans
            (D.χ k (D.parent k a').1.1))).source
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
        refine ⟨solidTorus_subset_childD_source _ hp, mem_univ _, ?_⟩
        exact h1 (D.place_mem_solidTorus _ _ _ (childD_mem_solidTorus _ hp))
      · rw [χ_succ_apply]
        exact h2 _ (D.place_mem_solidTorus _ _ _ (childD_mem_solidTorus _ hp))

theorem ξ_spec (k : ℕ) (i : Σ a : D.N k, Fin (D.r k a)) :
    solidTorus 2 ⊆ (D.ξ k i).source ∧ ∀ p ∈ solidTorus 2, D.ξ k i p ∈ solidTorus 2 := by
  obtain ⟨h1, h2⟩ := D.χ_spec k i.1
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · show p ∈ ((D.place k i.1 i.2).toOpenPartialHomeomorph.trans (D.χ k i.1)).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, h1 (D.place_mem_solidTorus _ _ _ hp)⟩
  · rw [ξ_apply]; exact h2 _ (D.place_mem_solidTorus _ _ _ hp)

theorem χ_injOn (k : ℕ) (a : D.N k) {p q : Ambient} (hp : p ∈ solidTorus 2) (hq : q ∈ solidTorus 2)
    (h : D.χ k a p = D.χ k a q) : p = q :=
  (D.χ k a).injOn ((D.χ_spec k a).1 hp) ((D.χ_spec k a).1 hq) h

theorem place_ne {k : ℕ} {a : D.N k} {j j' : Fin (D.r k a)} (hjj : j ≠ j') {p q : Ambient}
    (hp : p ∈ solidTorus 2) (hq : q ∈ solidTorus 2) : D.place k a j p ≠ D.place k a j' q := by
  intro h
  rw [place_apply, place_apply] at h
  have h2 := congrArg (fun x : Ambient => x.2.2) h
  simp only [subTorus_apply] at h2
  have hr : 0 < D.r k a := Fin.pos j
  have hρ := ρPos_pos hr
  set p' := signMap (D.sgn k a j) p
  set q' := signMap (D.sgn k a j') q
  have hp' : ‖p'.2.2‖ ≤ 2 := (norm_snd_snd_le (p := p')).trans (signMap_mem_solidTorus _ hp)
  have hq' : ‖q'.2.2‖ ≤ 2 := (norm_snd_snd_le (p := q')).trans (signMap_mem_solidTorus _ hq)
  have hdiff : vPos (D.r k a) j - vPos (D.r k a) j' = (ρPos (D.r k a) : ℂ) * (q'.2.2 - p'.2.2) := by
    linear_combination h2
  have hn := norm_vPos_sub (r := D.r k a) (fun h' => hjj (Fin.ext h'))
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hn
  have h4 : ‖q'.2.2 - p'.2.2‖ ≤ 4 := (_root_.norm_sub_le _ _).trans (by linarith)
  have hrr : (0 : ℝ) < D.r k a := by exact_mod_cast hr
  have : ρPos (D.r k a) * ‖q'.2.2 - p'.2.2‖ ≤ 1 / D.r k a := by
    calc ρPos (D.r k a) * ‖q'.2.2 - p'.2.2‖ ≤ ρPos (D.r k a) * 4 := by gcongr
      _ = 1 / D.r k a := by unfold ρPos; field_simp
  have h5 : 1 / (D.r k a : ℝ) < 2 / D.r k a := by rw [div_lt_div_iff_of_pos_right hrr]; norm_num
  linarith

theorem place_injective (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) : Function.Injective (D.place k a j) :=
  (D.place k a j).injective

/-- **The tori of one depth are disjoint.** -/
theorem χ_disjoint : ∀ k (a a' : D.N k), a ≠ a' → ∀ p ∈ solidTorus 2, ∀ q ∈ solidTorus 2,
    D.χ k a p ≠ D.χ k a' q
  | 0, a, a', hne, _, _, _, _ => absurd (D.uniq.instSubsingleton.elim a a') hne
  | k + 1, a, a', hne, p, hp, q, hq => by
      have hpar : D.parent k a ≠ D.parent k a' := fun h => hne (D.parent_inj k h)
      rw [χ_succ_apply, χ_succ_apply]
      generalize D.parent k a = P at hpar ⊢
      generalize D.parent k a' = P' at hpar ⊢
      obtain ⟨⟨b, j⟩, h⟩ := P
      obtain ⟨⟨b', j'⟩, h'⟩ := P'
      simp only
      have hP := D.place_mem_solidTorus k b j (childD_mem_solidTorus h hp)
      have hQ := D.place_mem_solidTorus k b' j' (childD_mem_solidTorus h' hq)
      by_cases hb : b = b'
      · subst hb
        intro heq
        have hinj := D.χ_injOn k b hP hQ heq
        by_cases hj : j = j'
        · subst hj
          have hc := D.place_injective k b j hinj
          have hh : h ≠ h' := fun hh => hpar (by rw [hh])
          cases h <;> cases h'
          · exact hh rfl
          · exact childD_disjoint hp hq hc
          · exact childD_disjoint hq hp hc.symm
          · exact hh rfl
        · exact D.place_ne hj (childD_mem_solidTorus _ hp) (childD_mem_solidTorus _ hq) hinj
      · exact χ_disjoint k b b' hb _ hP _ hQ

theorem place_mem_relPlane_iff (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) (p : Ambient) :
    D.place k a j p ∈ relPlane ↔ p ∈ relPlane := by
  rw [place_apply, subTorus_apply]
  exact mem_relPlane_signMap_iff _ _

theorem place_fst (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) (p : Ambient) : (D.place k a j p).1 = p.1 := by
  rw [place_apply, subTorus_apply, signMap_fst]

theorem dist_place_le (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) (p q : Ambient) :
    dist (D.place k a j p) (D.place k a j q) ≤ dist p q := by
  rw [place_apply, place_apply]
  exact (dist_subTorus_le (ρPos_pos (Fin.pos j)) ((ρPos_le (Fin.pos j)).trans (by norm_num)) _ _).trans
    (dist_signMap _ _ _).le

/-- **The plane meets a torus only in the image of the model plane.** -/
theorem χ_plane : ∀ k (a : D.N k), relPlane ∩ D.χ k a '' solidTorus 2 ⊆ D.χ k a '' (relPlane ∩ solidTorus 2)
  | 0, _ => by
      rintro x ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨hx, hp⟩, rfl⟩
  | k + 1, a' => by
      rintro x ⟨hx, p, hp, rfl⟩
      rw [χ_succ_apply] at hx
      have hq := D.place_mem_solidTorus k (D.parent k a').1.1 (D.parent k a').1.2
        (childD_mem_solidTorus (D.parent k a').2 hp)
      obtain ⟨q', ⟨hq'P, hq'S⟩, hq'e⟩ := χ_plane k (D.parent k a').1.1 ⟨hx, _, hq, rfl⟩
      have hinj := D.χ_injOn k _ hq'S hq hq'e
      rw [hinj, place_mem_relPlane_iff] at hq'P
      exact ⟨p, ⟨mem_relPlane_of_childD _ hp hq'P, hp⟩, rfl⟩

theorem ξ_plane (k : ℕ) (i : Σ a : D.N k, Fin (D.r k a)) :
    relPlane ∩ D.ξ k i '' solidTorus 2 ⊆ D.ξ k i '' (relPlane ∩ solidTorus 2) := by
  rintro x ⟨hx, p, hp, rfl⟩
  rw [ξ_apply] at hx
  have hq := D.place_mem_solidTorus k i.1 i.2 hp
  obtain ⟨q', ⟨hq'P, hq'S⟩, hq'e⟩ := D.χ_plane k i.1 ⟨hx, _, hq, rfl⟩
  have hinj := D.χ_injOn k _ hq'S hq hq'e
  rw [hinj, place_mem_relPlane_iff] at hq'P
  exact ⟨p, ⟨hq'P, hp⟩, rfl⟩

/-! ### The plane slice contracts -/

/-- The meridional slice `θ = locθ₀` of the model torus. -/
def slice : Set Ambient := {p | p ∈ solidTorus 2 ∧ p.1 = locθ₀}

theorem dist_snd_fst_le (p q : Ambient) : dist p.2.1 q.2.1 ≤ dist p q := by
  rw [Prod.dist_eq (x := p), Prod.dist_eq (x := p.2)]
  exact le_max_of_le_right (le_max_left _ _)

theorem dist_snd_snd_le (p q : Ambient) : dist p.2.2 q.2.2 ≤ dist p q := by
  rw [Prod.dist_eq (x := p), Prod.dist_eq (x := p.2)]
  exact le_max_of_le_right (le_max_right _ _)

theorem childD_slice (b : Bool) {p q : Ambient} (hp : p ∈ slice) (hq : q ∈ slice) :
    childD (lvlC b) p ∈ slice ∧ dist (childD (lvlC b) p) (childD (lvlC b) q) ≤ wtr * dist p q := by
  refine ⟨⟨childD_mem_solidTorus b hp.1, by rw [childD_apply_of_slice b hp.1 hp.2]⟩, ?_⟩
  rw [childD_apply_of_slice b hp.1 hp.2, childD_apply_of_slice b hq.1 hq.2, Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self]
  have h1 := dist_snd_fst_le p q
  have h2 := dist_snd_snd_le p q
  have hw : (0 : ℝ) < wtr := by norm_num [wtr]
  refine max_le (mul_nonneg hw.le dist_nonneg) (max_le ?_ ?_)
  · rw [Real.dist_eq, lvlMap_apply, lvlMap_apply,
      show lvlC b + (p.2.1 - cz) / 1024 - (lvlC b + (q.2.1 - cz) / 1024) = (p.2.1 - q.2.1) / 1024 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    rw [Real.dist_eq] at h1
    unfold wtr
    have : 0 ≤ |p.2.1 - q.2.1| := abs_nonneg _
    linarith
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw]
    rw [dist_eq_norm] at h2
    exact mul_le_mul_of_nonneg_left h2 hw.le

theorem place_slice (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) {p : Ambient} (hp : p ∈ slice) :
    D.place k a j p ∈ slice :=
  ⟨D.place_mem_solidTorus k a j hp.1, by rw [place_fst]; exact hp.2⟩

theorem χ_slice : ∀ k (a : D.N k), ∀ p ∈ slice, ∀ q ∈ slice,
    D.χ k a p ∈ slice ∧ dist (D.χ k a p) (D.χ k a q) ≤ wtr ^ k * dist p q
  | 0, _ => fun p hp q _ => ⟨hp, by
      show dist p q ≤ wtr ^ 0 * dist p q
      rw [pow_zero, one_mul]⟩
  | k + 1, a' => fun p hp q hq => by
      rw [χ_succ_apply, χ_succ_apply]
      obtain ⟨hcp, hcd⟩ := childD_slice (D.parent k a').2 hp hq
      have hcq := (childD_slice (D.parent k a').2 hq hp).1
      have hpp := D.place_slice k (D.parent k a').1.1 (D.parent k a').1.2 hcp
      have hpq := D.place_slice k (D.parent k a').1.1 (D.parent k a').1.2 hcq
      obtain ⟨h1, h2⟩ := χ_slice k (D.parent k a').1.1 _ hpp _ hpq
      refine ⟨h1, h2.trans ?_⟩
      have hd := D.dist_place_le k (D.parent k a').1.1 (D.parent k a').1.2
        (childD (lvlC (D.parent k a').2) p) (childD (lvlC (D.parent k a').2) q)
      have hw0 : 0 ≤ wtr ^ k := pow_nonneg (by norm_num [wtr]) k
      calc wtr ^ k * dist _ _ ≤ wtr ^ k * (wtr * dist p q) := mul_le_mul_of_nonneg_left (hd.trans hcd) hw0
        _ = wtr ^ (k + 1) * dist p q := by rw [pow_succ]; ring

theorem mem_slice_of_mem_Dz {q : Ambient} (hq : q ∈ Dz) : q ∈ slice := ⟨mem_solidTorus_of_mem_Dz hq, hq.1.1⟩

theorem ξ_Dz (k : ℕ) (i : Σ a : D.N k, Fin (D.r k a)) {q q' : Ambient} (hq : q ∈ Dz) (hq' : q' ∈ Dz) :
    D.ξ k i q ∈ slice ∧ dist (D.ξ k i q) (D.ξ k i q') ≤ wtr ^ k * dist q q' := by
  rw [ξ_apply, ξ_apply]
  have hp := D.place_slice k i.1 i.2 (mem_slice_of_mem_Dz hq)
  have hp' := D.place_slice k i.1 i.2 (mem_slice_of_mem_Dz hq')
  obtain ⟨h1, h2⟩ := D.χ_slice k i.1 _ hp _ hp'
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (D.dist_place_le k i.1 i.2 q q')
    (pow_nonneg (by norm_num [wtr]) k))⟩

end DesignTree

/-! ### Components of a finite disjoint union of closed sets -/

theorem connectedComponentIn_iUnion_subset {Z ι : Type*} [TopologicalSpace Z] [Finite ι] {C : ι → Set Z}
    (hC : ∀ i, IsClosed (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j)) {i : ι} {x : Z} (hx : x ∈ C i) :
    connectedComponentIn (⋃ j, C j) x ⊆ C i := by
  set V := ⋃ j ∈ ({i}ᶜ : Set ι), C j with hVdef
  have hV : IsClosed V := (Set.toFinite _).isClosed_biUnion fun j _ => hC j
  have hK : IsPreconnected (connectedComponentIn (⋃ j, C j) x) := isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (⋃ j, C j) x ⊆ C i ∪ V := by
    refine (connectedComponentIn_subset _ _).trans ?_
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    by_cases hji : j = i
    · subst hji; exact Or.inl hj
    · exact Or.inr (mem_biUnion (show j ∈ ({i}ᶜ : Set ι) from hji) hj)
  have hdisj : connectedComponentIn (⋃ j, C j) x ∩ (C i ∩ V) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, hy1, hy2⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy2
    exact Set.disjoint_left.1 (hd (Ne.symm hj)) hy1 hyj
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK (C i) V (hC i) hV hsub hdisj with h | h
  · exact h
  · exfalso
    have hxK : x ∈ connectedComponentIn (⋃ j, C j) x := mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h hxK)
    exact Set.disjoint_left.1 (hd (Ne.symm hj)) hx hxj

/-! ### The design stages and their shrinking -/

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X]

/-- The torus `a` of depth `k`, charted in `X` by the root chart `e`. -/
def torus (e : OpenPartialHomeomorph Ambient X) (k : ℕ) (a : D.N k) : Set X :=
  ((D.χ k a).trans e) '' solidTorus 2

/-- **The design stage** of depth `k`: the union of the tori of depth `k`. -/
def stage (e : OpenPartialHomeomorph Ambient X) (k : ℕ) : Set X := ⋃ a : D.N k, D.torus e k a

/-- Indices of the sub-tori of depth `k`, enumerated. -/
abbrev subIdx (k : ℕ) : Type := Σ a : D.N k, Fin (D.r k a)

section Root

variable (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)
include he

omit he in
theorem stage_succ_subset (k : ℕ) : D.stage e (k + 1) ⊆ D.stage e k := by
  intro x hx
  obtain ⟨a', p, hp, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨(D.parent k a').1.1, _, D.place_mem_solidTorus k _ (D.parent k a').1.2
    (childD_mem_solidTorus (D.parent k a').2 hp), ?_⟩
  rfl

theorem isClosed_torus (k : ℕ) (a : D.N k) : IsClosed (D.torus e k a) := by
  have hsrc : solidTorus 2 ⊆ ((D.χ k a).trans e).source := by
    intro p hp
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(D.χ_spec k a).1 hp, he ((D.χ_spec k a).2 p hp)⟩
  exact ((isCompact_solidTorus 2).image_of_continuousOn
    (((D.χ k a).trans e).continuousOn.mono hsrc)).isClosed

theorem torus_disjoint (k : ℕ) : Pairwise fun a a' : D.N k => Disjoint (D.torus e k a) (D.torus e k a') := by
  intro a a' hne
  refine Set.disjoint_left.2 ?_
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqe⟩
  have hqe' : e (D.χ k a' q) = e (D.χ k a p) := hqe
  have h := e.injOn (he ((D.χ_spec k a').2 q hq)) (he ((D.χ_spec k a).2 p hp)) hqe'
  exact D.χ_disjoint k a a' hne p hp q hq h.symm

theorem ξe_source (k : ℕ) (i : D.subIdx k) : solidTorus 2 ⊆ ((D.ξ k i).trans e).source := by
  intro p hp
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨(D.ξ_spec k i).1 hp, he ((D.ξ_spec k i).2 p hp)⟩

/-- **Lemma 8.1 for the design stages** (any design tree, any root chart): the stages shrink inside each other by
homeomorphisms of `X` fixing the root plane disk. -/
theorem shrinksInside_rel_stage : ShrinksInside (D.stage e) (e '' (relPlane ∩ solidTorus 2)) := by
  classical
  refine shrinksInside_rel_of_localLevelStages (T := D.stage e) (A := e '' (relPlane ∩ solidTorus 2))
    (D.stage_succ_subset e) (n := fun k => Fintype.card (D.subIdx k))
    (fun k m => (D.ξ k ((Fintype.equivFin (D.subIdx k)).symm m)).trans e)
    (fun k m => D.ξe_source e he k _) ?_ ?_ ?_ ?_ ?_
  · -- the sub-tori lie in the stage
    rintro k m _ ⟨p, hp, rfl⟩
    set i := (Fintype.equivFin (D.subIdx k)).symm m
    exact mem_iUnion.2 ⟨i.1, _, D.place_mem_solidTorus k i.1 i.2 hp, rfl⟩
  · -- the sub-tori of one depth are disjoint
    intro k m m' hmm'
    set i := (Fintype.equivFin (D.subIdx k)).symm m with hi
    set i' := (Fintype.equivFin (D.subIdx k)).symm m' with hi'
    have hii : i ≠ i' := fun h => hmm' ((Fintype.equivFin (D.subIdx k)).symm.injective h)
    refine Set.disjoint_left.2 ?_
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqe⟩
    have hqe' : e (D.ξ k i' q) = e (D.ξ k i p) := hqe
    have h := e.injOn (he ((D.ξ_spec k i').2 q hq)) (he ((D.ξ_spec k i).2 p hp)) hqe'
    rw [ξ_apply, ξ_apply] at h
    obtain ⟨a, j⟩ := i
    obtain ⟨a', j'⟩ := i'
    by_cases ha : a = a'
    · subst ha
      have hj : j ≠ j' := fun hj => hii (by rw [hj])
      have := D.χ_injOn k a (D.place_mem_solidTorus k a j' hq) (D.place_mem_solidTorus k a j hp) h
      exact D.place_ne hj hp hq this.symm
    · exact D.χ_disjoint k a a' ha _ (D.place_mem_solidTorus k a j hp) _ (D.place_mem_solidTorus k a' j' hq) h.symm
  · -- the plane disk
    rintro k m x ⟨⟨p, ⟨hpP, hpS⟩, rfl⟩, q, hqS, hq⟩
    set i := (Fintype.equivFin (D.subIdx k)).symm m
    have hq' : e (D.ξ k i q) = e p := hq
    have hinj : D.ξ k i q = p := e.injOn (he ((D.ξ_spec k i).2 q hqS)) (he hpS) hq'
    obtain ⟨q', ⟨hq'P, hq'S⟩, hq'e⟩ := D.ξ_plane k i ⟨hinj ▸ hpP, q, hqS, rfl⟩
    refine ⟨q', ⟨hq'P, hq'S⟩, ?_⟩
    show e (D.ξ k i q') = e p
    rw [hq'e, hinj]
  · -- the components of the next stage lie in charted shifted children
    intro k x hx
    obtain ⟨a', hxa'⟩ := mem_iUnion.1 hx
    have hcomp := connectedComponentIn_iUnion_subset (D.isClosed_torus e he (k + 1))
      (D.torus_disjoint e he (k + 1)) hxa'
    refine ⟨Fintype.equivFin (D.subIdx k) (D.parent k a').1, hcomp.trans ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨childD (lvlC (D.parent k a').2) p, childD_mem_relLocalTube _ hp, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rfl
  · -- the charted plane disks become small at deep stages
    intro ε hε
    have hc : ContinuousOn e (solidTorus 2) := e.continuousOn.mono he
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_solidTorus 2).uniformContinuousOn_of_continuous hc) ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 32 * δ by positivity) (show wtr < 1 by norm_num [wtr])
    refine ⟨K, fun k hk m q hq q' hq' => ?_⟩
    set i := (Fintype.equivFin (D.subIdx k)).symm m
    obtain ⟨h1, h2⟩ := D.ξ_Dz k i hq hq'
    have h1' := (D.ξ_Dz k i hq' hq).1
    have h3 := dist_le_of_mem_Dz hq hq'
    have hpow : wtr ^ k ≤ wtr ^ K := pow_le_pow_of_le_one (by norm_num [wtr]) (by norm_num [wtr]) hk
    have hd : dist (D.ξ k i q) (D.ξ k i q') < δ :=
      calc dist (D.ξ k i q) (D.ξ k i q') ≤ wtr ^ k * dist q q' := h2
        _ ≤ wtr ^ K * (1 / 32) := mul_le_mul hpow h3 dist_nonneg (pow_nonneg (by norm_num [wtr]) K)
        _ < 32 * δ * (1 / 32) := by gcongr
        _ = δ := by ring
    exact hδ' _ h1.1 _ h1'.1 hd

/-- **Step 1 for the design stages**: shrinking without a fixed set. -/
theorem shrinksInside_stage : ShrinksInside (D.stage e) ∅ := by
  intro i ε hε
  obtain ⟨j, h, -, h2, h3, h4⟩ := D.shrinksInside_rel_stage e he i ε hε
  exact ⟨j, h, fun x hx => absurd hx (notMem_empty x), h2, h3, h4⟩

end Root

end DesignTree

/-! ### Nonvacuity: uniform design trees -/

/-- **The uniform design tree** with ramification `r ≥ 1` and signs `s`: the tori of depth `k` are the words of
length `k` in `Fin r × Bool` (sub-torus position, level half); every torus has `r` sub-tori, each with two level
children. For `r = 1` this is the Cantor-level (unramified) Whitehead design. -/
def uniformTree (r : ℕ) (s : Fin r → Bool) : DesignTree where
  N k := Fin k → Fin r × Bool
  fin _ := inferInstance
  uniq := Pi.uniqueOfIsEmpty _
  r _ _ := r
  sgn _ _ j := s j
  parent k w := (⟨fun i => w i.castSucc, (w (Fin.last k)).1⟩, (w (Fin.last k)).2)
  parent_inj k w w' h := by
    simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hl : w (Fin.last k) = w' (Fin.last k) := Prod.ext h2 h3
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun h1 j

theorem shrinksInside_rel_uniformTree {X : Type*} [MetricSpace X] (r : ℕ) (s : Fin r → Bool)
    (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source) :
    ShrinksInside ((uniformTree r s).stage e) (e '' (relPlane ∩ solidTorus 2)) :=
  (uniformTree r s).shrinksInside_rel_stage e he

/-- The model itself: the uniform design in `Ambient` (root chart the identity) shrinks relative to the plane. -/
theorem shrinksInside_rel_uniformTree_model (r : ℕ) (s : Fin r → Bool) :
    ShrinksInside ((uniformTree r s).stage (OpenPartialHomeomorph.refl Ambient))
      ((OpenPartialHomeomorph.refl Ambient) '' (relPlane ∩ solidTorus 2)) :=
  (uniformTree r s).shrinksInside_rel_stage _ (fun _ _ => mem_univ _)

end Poincare4D.BingShrinking.Whitehead
