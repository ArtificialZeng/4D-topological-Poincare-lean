import ReferencePairModel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Topology Filter Metric

namespace Poincare4D.ActualOpenCollaredFootprint

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Two open normal tubes with an OPEN-MARGIN seam.** `α₂` is the outgoing tube `(N, y)`, `α₃` the incoming tube
`(m, w)`, both open embeddings on normal radius `< lam`. They meet EXACTLY along the seam `y = κ w`, `m = ρ N`, for
every normal parameter below `lam`, not only on the closed unit box. -/
structure TwoTubes (W S₂ S₃ : Type*) [TopologicalSpace W] [TopologicalSpace S₂] [TopologicalSpace S₃] where
  lam : ℝ
  one_lt : 1 < lam
  α₂ : E2 → S₂ → W
  α₃ : S₃ → E2 → W
  κ : E2 → S₂
  ρ : E2 → S₃
  emb₂ : IsOpenEmbedding (fun p : ball (0:E2) lam × S₂ => α₂ p.1 p.2)
  emb₃ : IsOpenEmbedding (fun p : S₃ × ball (0:E2) lam => α₃ p.1 p.2)
  embκ : IsOpenEmbedding (fun w : ball (0:E2) lam => κ w)
  embρ : IsOpenEmbedding (fun N : ball (0:E2) lam => ρ N)
  seam : ∀ (N w : E2) (y : S₂) (m : S₃), ‖N‖ < lam → ‖w‖ < lam → (α₂ N y = α₃ m w ↔ y = κ w ∧ m = ρ N)

namespace TwoTubes
variable {W S₂ S₃ : Type*} [TopologicalSpace W] [TopologicalSpace S₂] [TopologicalSpace S₃]
variable (T : TwoTubes W S₂ S₃)

theorem mem_ball_of_le {r : ℝ} {v : E2} (hv : ‖v‖ ≤ r) (hr : r < T.lam) : v ∈ ball (0:E2) T.lam := by
  rw [mem_ball_zero_iff]; linarith

theorem α₂_inj {N N' : E2} {y y' : S₂} (hN : ‖N‖ < T.lam) (hN' : ‖N'‖ < T.lam)
    (h : T.α₂ N y = T.α₂ N' y') : N = N' ∧ y = y' := by
  have := T.emb₂.injective (a₁ := (⟨N, mem_ball_zero_iff.mpr hN⟩, y)) (a₂ := (⟨N', mem_ball_zero_iff.mpr hN'⟩, y')) h
  exact ⟨congrArg (fun q : ball (0:E2) T.lam × S₂ => (q.1 : E2)) this, congrArg Prod.snd this⟩

theorem α₃_inj {w w' : E2} {m m' : S₃} (hw : ‖w‖ < T.lam) (hw' : ‖w'‖ < T.lam)
    (h : T.α₃ m w = T.α₃ m' w') : m = m' ∧ w = w' := by
  have := T.emb₃.injective (a₁ := (m, ⟨w, mem_ball_zero_iff.mpr hw⟩)) (a₂ := (m', ⟨w', mem_ball_zero_iff.mpr hw'⟩)) h
  exact ⟨congrArg Prod.fst this, congrArg (fun q : S₃ × ball (0:E2) T.lam => (q.2 : E2)) this⟩

theorem κ_inj {w w' : E2} (hw : ‖w‖ < T.lam) (hw' : ‖w'‖ < T.lam) (h : T.κ w = T.κ w') : w = w' := by
  have := T.embκ.injective (a₁ := ⟨w, mem_ball_zero_iff.mpr hw⟩) (a₂ := ⟨w', mem_ball_zero_iff.mpr hw'⟩) h
  exact congrArg Subtype.val this

theorem ρ_inj {N N' : E2} (hN : ‖N‖ < T.lam) (hN' : ‖N'‖ < T.lam) (h : T.ρ N = T.ρ N') : N = N' := by
  have := T.embρ.injective (a₁ := ⟨N, mem_ball_zero_iff.mpr hN⟩) (a₂ := ⟨N', mem_ball_zero_iff.mpr hN'⟩) h
  exact congrArg Subtype.val this

/-- The actual closed union `X`, its open part `Xo`, and the `ε`-extended open union. -/
def X : Set W := {p | ∃ N y, ‖N‖ ≤ 1 ∧ T.α₂ N y = p} ∪ {p | ∃ m w, ‖w‖ ≤ 1 ∧ T.α₃ m w = p}
def Xo : Set W := {p | ∃ N y, ‖N‖ < 1 ∧ T.α₂ N y = p} ∪ {p | ∃ m w, ‖w‖ < 1 ∧ T.α₃ m w = p}
def Om (ε : ℝ) : Set W := {p | ∃ N y, ‖N‖ < 1 + ε ∧ T.α₂ N y = p} ∪ {p | ∃ m w, ‖w‖ < 1 + ε ∧ T.α₃ m w = p}

theorem isOpen_tube₂ {r : ℝ} (hr : r ≤ T.lam) : IsOpen {p : W | ∃ N y, ‖N‖ < r ∧ T.α₂ N y = p} := by
  have h := T.emb₂.isOpenMap {q : ball (0:E2) T.lam × S₂ | ‖(q.1 : E2)‖ < r}
    (isOpen_lt ((continuous_subtype_val.comp continuous_fst).norm) continuous_const)
  convert h using 1
  ext p
  constructor
  · rintro ⟨N, y, hN, rfl⟩
    exact ⟨(⟨N, mem_ball_zero_iff.mpr (lt_of_lt_of_le hN hr)⟩, y), hN, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, hq, rfl⟩

theorem isOpen_tube₃ {r : ℝ} (hr : r ≤ T.lam) : IsOpen {p : W | ∃ m w, ‖w‖ < r ∧ T.α₃ m w = p} := by
  have h := T.emb₃.isOpenMap {q : S₃ × ball (0:E2) T.lam | ‖(q.2 : E2)‖ < r}
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).norm) continuous_const)
  convert h using 1
  ext p
  constructor
  · rintro ⟨m, w, hw, rfl⟩
    exact ⟨(m, ⟨w, mem_ball_zero_iff.mpr (lt_of_lt_of_le hw hr)⟩), hw, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, hq, rfl⟩

theorem isOpen_Xo : IsOpen T.Xo := (T.isOpen_tube₂ T.one_lt.le).union (T.isOpen_tube₃ T.one_lt.le)

theorem isOpen_Om {ε : ℝ} (hε : 1 + ε ≤ T.lam) : IsOpen (T.Om ε) := (T.isOpen_tube₂ hε).union (T.isOpen_tube₃ hε)

/-! ## The four compact rim pieces, parametrized WITHOUT inverse maps -/

/-- The transition width (half the margin). -/
def ell : ℝ := (T.lam - 1) / 2
/-- The collar width (a quarter of the margin). -/
def eps : ℝ := (T.lam - 1) / 4

theorem ell_pos : 0 < T.ell := by unfold ell; linarith [T.one_lt]
theorem eps_pos : 0 < T.eps := by unfold eps; linarith [T.one_lt]
theorem eps_lt_ell : T.eps < T.ell := by unfold eps ell; linarith [T.one_lt]
theorem one_add_ell_lt : 1 + T.ell < T.lam := by unfold ell; linarith [T.one_lt]
theorem ell_add_eps : 1 + T.ell + T.eps < T.lam := by unfold ell eps; linarith [T.one_lt]

/-- Outgoing rim, CAP part: `(u, w)` with `‖u‖ = 1`, `1 ≤ ‖w‖ ≤ 1 + ell`; the point is `α₂ u (κ w)`. -/
def P2c : Set (E2 × E2) := {q | ‖q.1‖ = 1 ∧ 1 ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ 1 + T.ell}
/-- Outgoing rim, FAR part: `(u, y)` with `y` off the open `(1 + ell)`-cap. -/
def P2f : Set (E2 × S₂) := {q | ‖q.1‖ = 1 ∧ ∀ w : E2, ‖w‖ < 1 + T.ell → q.2 ≠ T.κ w}
/-- Incoming rim, CAP part: `(N, w)` with `1 ≤ ‖N‖ ≤ 1 + ell`, `‖w‖ = 1`; the point is `α₃ (ρ N) w`. -/
def P3c : Set (E2 × E2) := {q | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1 + T.ell ∧ ‖q.2‖ = 1}
/-- Incoming rim, FAR part. -/
def P3f : Set (S₃ × E2) := {q | (∀ N : E2, ‖N‖ < 1 + T.ell → q.1 ≠ T.ρ N) ∧ ‖q.2‖ = 1}

/-! ## The corner transition: `σ r s = s + r (1 - s/ell)₊` and the radial reparametrization `ω` -/

/-- The radial push profile: `r` at the corner `s = 0`, the identity for `s ≥ ell`, linear between. -/
def σ (r s : ℝ) : ℝ := s + r * max 0 (1 - s / T.ell)

theorem σ_low {r s : ℝ} (hs : s ≤ T.ell) : T.σ r s = s * (1 - r / T.ell) + r := by
  have h : 0 ≤ 1 - s / T.ell := by rw [sub_nonneg, div_le_one T.ell_pos]; exact hs
  unfold σ; rw [max_eq_right h]
  field_simp
  ring

theorem σ_high {r s : ℝ} (hs : T.ell ≤ s) : T.σ r s = s := by
  have h : 1 - s / T.ell ≤ 0 := by rw [sub_nonpos, one_le_div T.ell_pos]; exact hs
  unfold σ; rw [max_eq_left h, mul_zero, add_zero]

theorem σ_zero (s : ℝ) : T.σ 0 s = s := by unfold σ; ring

theorem σ_corner (r : ℝ) : T.σ r 0 = r := by rw [T.σ_low T.ell_pos.le]; ring

theorem σ_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ T.σ r s := by
  unfold σ; have := le_max_left 0 (1 - s / T.ell); nlinarith

theorem le_σ {r s : ℝ} (hr : 0 ≤ r) : s ≤ T.σ r s := by
  unfold σ; have := le_max_left 0 (1 - s / T.ell); nlinarith

theorem σ_pos {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : 0 < r ∨ 0 < s) : 0 < T.σ r s := by
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · rw [← hs0, T.σ_corner]
    rcases h with h | h
    · exact h
    · rw [← hs0] at h; exact absurd h (lt_irrefl 0)
  · exact lt_of_lt_of_le hs0 (T.le_σ hr)

theorem ell_mul (r : ℝ) : T.ell * (1 - r / T.ell) = T.ell - r := by
  have hne := T.ell_pos.ne'
  have h3 : T.ell * (r / T.ell) = r := by field_simp
  rw [mul_sub, mul_one, h3]

theorem σ_lt_ell {r s : ℝ} (hr : r < T.ell) (_hs0 : 0 ≤ s) (hs : s < T.ell) : T.σ r s < T.ell := by
  rw [T.σ_low hs.le]
  have h1 : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; exact hr
  have h2 := T.ell_mul r
  nlinarith

theorem σ_le {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 ≤ s) : T.σ r s ≤ max (s + r) T.ell := by
  rcases le_or_gt s T.ell with hl | hl
  · rw [T.σ_low hl]
    have : s * (1 - r / T.ell) ≤ s := by
      have : 0 ≤ s * (r / T.ell) := mul_nonneg hs0 (div_nonneg hr T.ell_pos.le)
      nlinarith
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [T.σ_high hl.le]; exact le_trans (by linarith) (le_max_left _ _)

theorem σ_strictMono {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') :
    T.σ r s < T.σ r s' := by
  have h1 : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; exact hr
  rcases le_or_gt s' T.ell with h' | h'
  · rw [T.σ_low (hss.le.trans h'), T.σ_low h']; nlinarith
  · rcases le_or_gt s T.ell with h | h
    · rw [T.σ_low h, T.σ_high h'.le]
      have : s * (1 - r / T.ell) + r ≤ T.ell := by
        have h2 := T.ell_mul r
        nlinarith
      linarith
    · rw [T.σ_high h.le, T.σ_high h'.le]; exact hss

theorem σ_inj {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : T.σ r s = T.σ r s') : s = s' := by
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact absurd h (T.σ_strictMono hr0 hr hs h1).ne
  · exact h1
  · exact absurd h.symm (T.σ_strictMono hr0 hr hs' h1).ne

/-- The radial reparametrization of the cap annulus. -/
def ω (r : ℝ) (w : E2) : E2 := ((1 + T.σ r (‖w‖ - 1)) / max ‖w‖ (1/2)) • w

theorem ω_eq {r : ℝ} {w : E2} (hw : 1 ≤ ‖w‖) : T.ω r w = ((1 + T.σ r (‖w‖ - 1)) / ‖w‖) • w := by
  unfold ω; rw [max_eq_left (by linarith)]

theorem ω_norm {r : ℝ} (hr : 0 ≤ r) {w : E2} (hw : 1 ≤ ‖w‖) : ‖T.ω r w‖ = 1 + T.σ r (‖w‖ - 1) := by
  have h0 : 0 ≤ ‖w‖ - 1 := by linarith
  have h1 := T.σ_nonneg hr h0
  have h2 : 0 ≤ (1 + T.σ r (‖w‖ - 1)) / ‖w‖ := div_nonneg (by linarith) (by linarith)
  rw [T.ω_eq hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, div_mul_cancel₀ _ (by linarith)]

theorem ω_corner (r : ℝ) {w : E2} (hw : ‖w‖ = 1) : T.ω r w = (1 + r) • w := by
  rw [T.ω_eq hw.ge, hw, sub_self, T.σ_corner, div_one]

theorem ω_zero {w : E2} (hw : 1 ≤ ‖w‖) : T.ω 0 w = w := by
  rw [T.ω_eq hw, T.σ_zero, show 1 + (‖w‖ - 1) = ‖w‖ by ring, div_self (by linarith), one_smul]

theorem ω_high (r : ℝ) {w : E2} (hw : 1 + T.ell ≤ ‖w‖) : T.ω r w = w := by
  rw [T.ω_eq (by linarith [T.ell_pos]), T.σ_high (by linarith), show 1 + (‖w‖ - 1) = ‖w‖ by ring,
    div_self (by linarith [T.ell_pos]), one_smul]

theorem ω_inj {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {w w' : E2} (hw : 1 ≤ ‖w‖) (hw' : 1 ≤ ‖w'‖)
    (h : T.ω r w = T.ω r w') : w = w' := by
  have hn := congrArg norm h
  rw [T.ω_norm hr0 hw, T.ω_norm hr0 hw'] at hn
  have hs := T.σ_inj hr0 hr (by linarith) (by linarith) (by linarith : T.σ r (‖w‖ - 1) = T.σ r (‖w'‖ - 1))
  have hnn : ‖w‖ = ‖w'‖ := by linarith
  rw [T.ω_eq hw, T.ω_eq hw', hnn] at h
  have h0 : 0 ≤ ‖w'‖ - 1 := by linarith
  have h1 := T.σ_nonneg hr0 h0
  have hc : (1 + T.σ r (‖w'‖ - 1)) / ‖w'‖ ≠ 0 := div_ne_zero (by linarith) (by linarith)
  exact smul_right_injective E2 hc h

theorem ω_norm_le {r : ℝ} (hr : 0 ≤ r) (hre : r ≤ T.eps) {w : E2} (hw : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 + T.ell) :
    ‖T.ω r w‖ < T.lam := by
  rw [T.ω_norm hr hw]
  have h := T.σ_le hr (show 0 ≤ ‖w‖ - 1 by linarith)
  have h2 : max (‖w‖ - 1 + r) T.ell ≤ T.ell + T.eps := max_le (by linarith) (by linarith [T.eps_pos])
  linarith [T.ell_add_eps]

theorem continuous_ω : Continuous fun q : ℝ × E2 => T.ω q.1 q.2 := by
  have hn : Continuous fun q : ℝ × E2 => 1 + T.σ q.1 (‖q.2‖ - 1) := by unfold σ; fun_prop
  have hd : Continuous fun q : ℝ × E2 => max ‖q.2‖ (1/2 : ℝ) := by fun_prop
  have hf : Continuous fun q : ℝ × E2 => (1 + T.σ q.1 (‖q.2‖ - 1)) / max ‖q.2‖ (1/2 : ℝ) :=
    hn.div hd (fun q => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')
  exact hf.smul continuous_snd


/-! ## The collar parameter space: the four rim pieces, each with its collar radius `r ∈ [0, eps]` -/

def Q2c : Set ((E2 × E2) × ℝ) := {x | x.1 ∈ T.P2c ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}
def Q2f : Set ((E2 × S₂) × ℝ) := {x | x.1 ∈ T.P2f ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}
def Q3c : Set ((E2 × E2) × ℝ) := {x | x.1 ∈ T.P3c ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}
def Q3f : Set ((S₃ × E2) × ℝ) := {x | x.1 ∈ T.P3f ∧ 0 ≤ x.2 ∧ x.2 ≤ T.eps}

/-- The collar parameter space. -/
abbrev QQ := (T.Q2c ⊕ T.Q2f) ⊕ (T.Q3c ⊕ T.Q3f)

def Φ2c (q : T.Q2c) : W := T.α₂ ((1 + q.1.2) • q.1.1.1) (T.κ (T.ω q.1.2 q.1.1.2))
def Φ2f (q : T.Q2f) : W := T.α₂ ((1 + q.1.2) • q.1.1.1) q.1.1.2
def Φ3c (q : T.Q3c) : W := T.α₃ (T.ρ (T.ω q.1.2 q.1.1.1)) ((1 + q.1.2) • q.1.1.2)
def Φ3f (q : T.Q3f) : W := T.α₃ q.1.1.1 ((1 + q.1.2) • q.1.1.2)

/-- **The collar map.** Far from the corner it pushes the normal radius; on the cap annulus it ALSO moves the sphere
parameter by `ω`, so that at the double-rim corner both pushes are the same diagonal (min-collar) push. -/
def Φ : T.QQ → W := Sum.elim (Sum.elim T.Φ2c T.Φ2f) (Sum.elim T.Φ3c T.Φ3f)

/-- The rim point (radius forgotten). -/
def base : T.QQ → W :=
  Sum.elim (Sum.elim (fun q : T.Q2c => T.α₂ q.1.1.1 (T.κ q.1.1.2)) (fun q : T.Q2f => T.α₂ q.1.1.1 q.1.1.2))
    (Sum.elim (fun q : T.Q3c => T.α₃ (T.ρ q.1.1.1) q.1.1.2) (fun q : T.Q3f => T.α₃ q.1.1.1 q.1.1.2))

/-- The collar radius. -/
def rad : T.QQ → ℝ :=
  Sum.elim (Sum.elim (fun q : T.Q2c => q.1.2) (fun q : T.Q2f => q.1.2))
    (Sum.elim (fun q : T.Q3c => q.1.2) (fun q : T.Q3f => q.1.2))

theorem rad_nonneg (q : T.QQ) : 0 ≤ T.rad q := by
  rcases q with (q | q) | (q | q) <;> exact q.2.2.1

theorem rad_le (q : T.QQ) : T.rad q ≤ T.eps := by
  rcases q with (q | q) | (q | q) <;> exact q.2.2.2

theorem norm_push {r : ℝ} (hr : 0 ≤ r) {u : E2} (hu : ‖u‖ = 1) : ‖(1 + r) • u‖ = 1 + r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hu, mul_one]

theorem push_lt {r : ℝ} (hr : 0 ≤ r) (hre : r ≤ T.eps) {u : E2} (hu : ‖u‖ = 1) : ‖(1 + r) • u‖ < T.lam := by
  rw [norm_push hr hu]; linarith [T.ell_add_eps, T.ell_pos]

theorem push_lt_ell {r : ℝ} (hr : 0 ≤ r) (hre : r ≤ T.eps) {u : E2} (hu : ‖u‖ = 1) :
    ‖(1 + r) • u‖ < 1 + T.ell := by
  rw [norm_push hr hu]; linarith [T.eps_lt_ell]

theorem lt_lam_of_le_ell {v : E2} (hv : ‖v‖ ≤ 1 + T.ell) : ‖v‖ < T.lam := lt_of_le_of_lt hv T.one_add_ell_lt

theorem unit_of_push {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') {u u' : E2} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (h : (1 + r) • u = (1 + r') • u') : r = r' ∧ u = u' := by
  have hn := congrArg norm h
  rw [norm_push hr hu, norm_push hr' hu'] at hn
  have hrr : r = r' := by linarith
  subst hrr
  exact ⟨rfl, smul_right_injective E2 (by linarith : (1 + r) ≠ 0) h⟩

/-- Cap-annulus norm bound after the push. -/
theorem ω_ge_ell {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T.ell) {w : E2} (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 + T.ell)
    (h : 1 + T.ell ≤ ‖T.ω r w‖) : ‖w‖ = 1 + T.ell := by
  rw [T.ω_norm hr0 hw1] at h
  by_contra hne
  have hlt : ‖w‖ - 1 < T.ell := by
    have : ‖w‖ < 1 + T.ell := lt_of_le_of_ne hw2 hne
    linarith
  have := T.σ_lt_ell hr (by linarith) hlt
  linarith


/-! ## The fibres of the collar map: same rim point and same radius -/

theorem far2 {y : S₂} (hy : ∀ w : E2, ‖w‖ < 1 + T.ell → y ≠ T.κ w) {w : E2} (hw : ‖w‖ < 1 + T.ell) :
    y ≠ T.κ w := hy w hw

/-- The corner computation: two pushes meeting through the seam force the corner and equal radii. -/
theorem corner_solve {r r' : ℝ} (hr0 : 0 ≤ r) (hre : r ≤ T.eps) (hr0' : 0 ≤ r') (hre' : r' ≤ T.eps)
    {w N : E2} (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1 + T.ell) (hN1 : 1 ≤ ‖N‖) (hN2 : ‖N‖ ≤ 1 + T.ell)
    (h1 : ‖T.ω r w‖ = 1 + r') (h2 : ‖T.ω r' N‖ = 1 + r) : ‖w‖ = 1 ∧ ‖N‖ = 1 ∧ r = r' := by
  rw [T.ω_norm hr0 hw1, T.σ_low (by linarith)] at h1
  rw [T.ω_norm hr0' hN1, T.σ_low (by linarith)] at h2
  have hk : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; linarith [T.eps_lt_ell]
  have hk' : 0 < 1 - r' / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; linarith [T.eps_lt_ell]
  have hs : 0 ≤ ‖w‖ - 1 := by linarith
  have hs' : 0 ≤ ‖N‖ - 1 := by linarith
  have hsum : (‖w‖ - 1) * (1 - r / T.ell) + (‖N‖ - 1) * (1 - r' / T.ell) = 0 := by linarith
  have ha : (‖w‖ - 1) * (1 - r / T.ell) = 0 := by nlinarith [mul_nonneg hs hk.le, mul_nonneg hs' hk'.le]
  have hb : (‖N‖ - 1) * (1 - r' / T.ell) = 0 := by linarith
  have hw : ‖w‖ - 1 = 0 := (mul_eq_zero.mp ha).resolve_right hk.ne'
  have hN : ‖N‖ - 1 = 0 := (mul_eq_zero.mp hb).resolve_right hk'.ne'
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hw] at h1; linarith

theorem fib_2c_2c (c c' : T.Q2c) (h : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inl c'))) :
    T.rad (.inl (.inl c)) = T.rad (.inl (.inl c')) ∧ T.base (.inl (.inl c)) = T.base (.inl (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', w'⟩, r'⟩, ⟨hu', hw1', hw2'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₂ ((1 + r') • u') (T.κ (T.ω r' w')) at h
  obtain ⟨h1, h2⟩ := T.α₂_inj (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hu') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hu hu' h1
  have h3 := T.κ_inj (T.ω_norm_le hr0 hre hw1 hw2) (T.ω_norm_le hr0 hre hw1' hw2') h2
  have h4 := T.ω_inj hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hw1 hw1' h3
  subst h4
  exact ⟨rfl, rfl⟩

theorem fib_2c_2f (c : T.Q2c) (c' : T.Q2f) (h : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inr c'))) :
    T.rad (.inl (.inl c)) = T.rad (.inl (.inr c')) ∧ T.base (.inl (.inl c)) = T.base (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₂ ((1 + r') • u') y' at h
  obtain ⟨h1, h2⟩ := T.α₂_inj (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hu') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hu hu' h1
  have hge : 1 + T.ell ≤ ‖T.ω r w‖ := by
    by_contra hlt
    exact hy' (T.ω r w) (not_le.mp hlt) h2.symm
  have hwe := T.ω_ge_ell hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hw1 hw2 hge
  rw [T.ω_high r hwe.ge] at h2
  refine ⟨rfl, ?_⟩
  change T.α₂ u (T.κ w) = T.α₂ u y'
  rw [h2]

theorem fib_2f_2f (c c' : T.Q2f) (h : T.Φ (.inl (.inr c)) = T.Φ (.inl (.inr c'))) :
    T.rad (.inl (.inr c)) = T.rad (.inl (.inr c')) ∧ T.base (.inl (.inr c)) = T.base (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) y = T.α₂ ((1 + r') • u') y' at h
  obtain ⟨h1, h2⟩ := T.α₂_inj (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hu') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hu hu' h1
  subst h2
  exact ⟨rfl, rfl⟩

theorem fib_3c_3c (c c' : T.Q3c) (h : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inl c'))) :
    T.rad (.inr (.inl c)) = T.rad (.inr (.inl c')) ∧ T.base (.inr (.inl c)) = T.base (.inr (.inl c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) = T.α₃ (T.ρ (T.ω r' N')) ((1 + r') • w') at h
  obtain ⟨h2, h1⟩ := T.α₃_inj (T.push_lt hr0 hre hw) (T.push_lt hr0' hre' hw') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hw hw' h1
  have h3 := T.ρ_inj (T.ω_norm_le hr0 hre hN1 hN2) (T.ω_norm_le hr0 hre hN1' hN2') h2
  have h4 := T.ω_inj hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hN1 hN1' h3
  subst h4
  exact ⟨rfl, rfl⟩

theorem fib_3c_3f (c : T.Q3c) (c' : T.Q3f) (h : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inr c'))) :
    T.rad (.inr (.inl c)) = T.rad (.inr (.inr c')) ∧ T.base (.inr (.inl c)) = T.base (.inr (.inr c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨h2, h1⟩ := T.α₃_inj (T.push_lt hr0 hre hw) (T.push_lt hr0' hre' hw') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hw hw' h1
  have hge : 1 + T.ell ≤ ‖T.ω r N‖ := by
    by_contra hlt
    exact hm' (T.ω r N) (not_le.mp hlt) h2.symm
  have hNe := T.ω_ge_ell hr0 (lt_of_le_of_lt hre T.eps_lt_ell) hN1 hN2 hge
  rw [T.ω_high r hNe.ge] at h2
  refine ⟨rfl, ?_⟩
  change T.α₃ (T.ρ N) w = T.α₃ m' w
  rw [h2]

theorem fib_3f_3f (c c' : T.Q3f) (h : T.Φ (.inr (.inr c)) = T.Φ (.inr (.inr c'))) :
    T.rad (.inr (.inr c)) = T.rad (.inr (.inr c')) ∧ T.base (.inr (.inr c)) = T.base (.inr (.inr c')) := by
  obtain ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₃ m ((1 + r) • w) = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨h2, h1⟩ := T.α₃_inj (T.push_lt hr0 hre hw) (T.push_lt hr0' hre' hw') h
  obtain ⟨rfl, rfl⟩ := unit_of_push hr0 hr0' hw hw' h1
  subst h2
  exact ⟨rfl, rfl⟩

theorem fib_2c_3c (c : T.Q2c) (c' : T.Q3c) (h : T.Φ (.inl (.inl c)) = T.Φ (.inr (.inl c'))) :
    T.rad (.inl (.inl c)) = T.rad (.inr (.inl c')) ∧ T.base (.inl (.inl c)) = T.base (.inr (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₃ (T.ρ (T.ω r' N')) ((1 + r') • w') at h
  obtain ⟨h1, h2⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  have h3 := T.κ_inj (T.ω_norm_le hr0 hre hw1 hw2) (T.push_lt hr0' hre' hw') h1
  have h4 := T.ρ_inj (T.ω_norm_le hr0' hre' hN1' hN2') (T.push_lt hr0 hre hu) h2
  have hn3 : ‖T.ω r w‖ = 1 + r' := by rw [h3, norm_push hr0' hw']
  have hn4 : ‖T.ω r' N'‖ = 1 + r := by rw [h4, norm_push hr0 hu]
  obtain ⟨hw, hN, rfl⟩ := T.corner_solve hr0 hre hr0' hre' hw1 hw2 hN1' hN2' hn3 hn4
  rw [T.ω_corner r hw] at h3
  rw [T.ω_corner r hN] at h4
  have hww : w = w' := smul_right_injective E2 (by linarith : (1 + r) ≠ 0) h3
  have hNu : N' = u := smul_right_injective E2 (by linarith : (1 + r) ≠ 0) h4
  subst hww hNu
  refine ⟨rfl, ?_⟩
  change T.α₂ N' (T.κ w) = T.α₃ (T.ρ N') w
  exact (T.seam _ _ _ _ (by rw [hN]; exact T.one_lt) (by rw [hw]; exact T.one_lt)).mpr ⟨rfl, rfl⟩

theorem fib_2c_3f (c : T.Q2c) (c' : T.Q3f) (h : T.Φ (.inl (.inl c)) = T.Φ (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  exact hm' _ (T.push_lt_ell hr0 hre hu) h2

theorem fib_2f_3c (c : T.Q2f) (c' : T.Q3c) (h : T.Φ (.inl (.inr c)) = T.Φ (.inr (.inl c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) y = T.α₃ (T.ρ (T.ω r' N')) ((1 + r') • w') at h
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  exact hy _ (T.push_lt_ell hr0' hre' hw') h1

theorem fib_2f_3f (c : T.Q2f) (c' : T.Q3f) (h : T.Φ (.inl (.inr c)) = T.Φ (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ ((1 + r) • u) y = T.α₃ m' ((1 + r') • w') at h
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (T.push_lt hr0' hre' hw')).mp h
  exact hy _ (T.push_lt_ell hr0' hre' hw') h1

/-- **Fibres of the collar map.** -/
theorem Φ_fibre {q q' : T.QQ} (h : T.Φ q = T.Φ q') : T.rad q = T.rad q' ∧ T.base q = T.base q' := by
  rcases q with (c | c) | (c | c) <;> rcases q' with (c' | c') | (c' | c')
  · exact T.fib_2c_2c c c' h
  · exact T.fib_2c_2f c c' h
  · exact T.fib_2c_3c c c' h
  · exact (T.fib_2c_3f c c' h).elim
  · obtain ⟨h1, h2⟩ := T.fib_2c_2f c' c h.symm; exact ⟨h1.symm, h2.symm⟩
  · exact T.fib_2f_2f c c' h
  · exact (T.fib_2f_3c c c' h).elim
  · exact (T.fib_2f_3f c c' h).elim
  · obtain ⟨h1, h2⟩ := T.fib_2c_3c c' c h.symm; exact ⟨h1.symm, h2.symm⟩
  · exact (T.fib_2f_3c c' c h.symm).elim
  · exact T.fib_3c_3c c c' h
  · exact T.fib_3c_3f c c' h
  · exact (T.fib_2c_3f c' c h.symm).elim
  · exact (T.fib_2f_3f c' c h.symm).elim
  · obtain ⟨h1, h2⟩ := T.fib_3c_3f c' c h.symm; exact ⟨h1.symm, h2.symm⟩
  · exact T.fib_3f_3f c c' h


/-! ## The collar map is constant on rim fibres -/

theorem one_lt_lam' : (1:ℝ) < T.lam := T.one_lt

theorem con_2c_2c (c c' : T.Q2c) (hr : T.rad (.inl (.inl c)) = T.rad (.inl (.inl c')))
    (hb : T.base (.inl (.inl c)) = T.base (.inl (.inl c'))) : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', w'⟩, r'⟩, ⟨hu', hw1', hw2'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u (T.κ w) = T.α₂ u' (T.κ w') at hb
  obtain ⟨rfl, h2⟩ := T.α₂_inj (by rw [hu]; exact T.one_lt) (by rw [hu']; exact T.one_lt) hb
  have := T.κ_inj (T.lt_lam_of_le_ell hw2) (T.lt_lam_of_le_ell hw2') h2
  subst hr this
  rfl

theorem con_2c_2f (c : T.Q2c) (c' : T.Q2f) (hr : T.rad (.inl (.inl c)) = T.rad (.inl (.inr c')))
    (hb : T.base (.inl (.inl c)) = T.base (.inl (.inr c'))) : T.Φ (.inl (.inl c)) = T.Φ (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u (T.κ w) = T.α₂ u' y' at hb
  obtain ⟨rfl, h2⟩ := T.α₂_inj (by rw [hu]; exact T.one_lt) (by rw [hu']; exact T.one_lt) hb
  have hwe : ‖w‖ = 1 + T.ell := by
    by_contra hne
    exact hy' w (lt_of_le_of_ne hw2 hne) h2.symm
  subst hr
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₂ ((1 + r) • u) y'
  rw [T.ω_high r hwe.ge, h2]

theorem con_2c_3c (c : T.Q2c) (c' : T.Q3c) (hr : T.rad (.inl (.inl c)) = T.rad (.inr (.inl c')))
    (hb : T.base (.inl (.inl c)) = T.base (.inr (.inl c'))) : T.Φ (.inl (.inl c)) = T.Φ (.inr (.inl c')) := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u (T.κ w) = T.α₃ (T.ρ N') w' at hb
  obtain ⟨h1, h2⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  have hww : w = w' := T.κ_inj (T.lt_lam_of_le_ell hw2) (by rw [hw']; exact T.one_lt) h1
  have hNu : N' = u := T.ρ_inj (T.lt_lam_of_le_ell hN2') (by rw [hu]; exact T.one_lt) h2
  have hu1 : ‖u‖ = 1 := hu
  subst hr
  have hw1' : ‖w‖ = 1 := by rw [hww]; exact hw'
  change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) = T.α₃ (T.ρ (T.ω r N')) ((1 + r) • w')
  rw [hNu, ← hww, T.ω_corner r hw1', T.ω_corner r hu1]
  exact (T.seam _ _ _ _ (T.push_lt hr0 hre hu1) (T.push_lt hr0 hre hw1')).mpr ⟨rfl, rfl⟩

theorem con_2c_3f (c : T.Q2c) (c' : T.Q3f) (hb : T.base (.inl (.inl c)) = T.base (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ u (T.κ w) = T.α₃ m' w' at hb
  obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  exact hm' u (by rw [hu]; linarith [T.ell_pos]) h2

theorem con_2f_3c (c : T.Q2f) (c' : T.Q3c) (hb : T.base (.inl (.inr c)) = T.base (.inr (.inl c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ u y = T.α₃ (T.ρ N') w' at hb
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  exact hy w' (by rw [hw']; linarith [T.ell_pos]) h1

theorem con_2f_3f (c : T.Q2f) (c' : T.Q3f) (hb : T.base (.inl (.inr c)) = T.base (.inr (.inr c'))) : False := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change T.α₂ u y = T.α₃ m' w' at hb
  obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (by rw [hw']; exact T.one_lt)).mp hb
  exact hy w' (by rw [hw']; linarith [T.ell_pos]) h1

theorem con_2f_2f (c c' : T.Q2f) (hr : T.rad (.inl (.inr c)) = T.rad (.inl (.inr c')))
    (hb : T.base (.inl (.inr c)) = T.base (.inl (.inr c'))) : T.Φ (.inl (.inr c)) = T.Φ (.inl (.inr c')) := by
  obtain ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨u', y'⟩, r'⟩, ⟨hu', hy'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₂ u y = T.α₂ u' y' at hb
  obtain ⟨rfl, rfl⟩ := T.α₂_inj (by rw [hu]; exact T.one_lt) (by rw [hu']; exact T.one_lt) hb
  subst hr
  rfl

theorem con_3c_3c (c c' : T.Q3c) (hr : T.rad (.inr (.inl c)) = T.rad (.inr (.inl c')))
    (hb : T.base (.inr (.inl c)) = T.base (.inr (.inl c'))) : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inl c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨N', w'⟩, r'⟩, ⟨hN1', hN2', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₃ (T.ρ N) w = T.α₃ (T.ρ N') w' at hb
  obtain ⟨h2, rfl⟩ := T.α₃_inj (by rw [hw]; exact T.one_lt) (by rw [hw']; exact T.one_lt) hb
  have := T.ρ_inj (T.lt_lam_of_le_ell hN2) (T.lt_lam_of_le_ell hN2') h2
  subst hr this
  rfl

theorem con_3c_3f (c : T.Q3c) (c' : T.Q3f) (hr : T.rad (.inr (.inl c)) = T.rad (.inr (.inr c')))
    (hb : T.base (.inr (.inl c)) = T.base (.inr (.inr c'))) : T.Φ (.inr (.inl c)) = T.Φ (.inr (.inr c')) := by
  obtain ⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₃ (T.ρ N) w = T.α₃ m' w' at hb
  obtain ⟨h2, rfl⟩ := T.α₃_inj (by rw [hw]; exact T.one_lt) (by rw [hw']; exact T.one_lt) hb
  have hNe : ‖N‖ = 1 + T.ell := by
    by_contra hne
    exact hm' N (lt_of_le_of_ne hN2 hne) h2.symm
  subst hr
  change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) = T.α₃ m' ((1 + r) • w)
  rw [T.ω_high r hNe.ge, h2]

theorem con_3f_3f (c c' : T.Q3f) (hr : T.rad (.inr (.inr c)) = T.rad (.inr (.inr c')))
    (hb : T.base (.inr (.inr c)) = T.base (.inr (.inr c'))) : T.Φ (.inr (.inr c)) = T.Φ (.inr (.inr c')) := by
  obtain ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩ := c
  obtain ⟨⟨⟨m', w'⟩, r'⟩, ⟨hm', hw'⟩, hr0', hre'⟩ := c'
  change r = r' at hr
  change T.α₃ m w = T.α₃ m' w' at hb
  obtain ⟨rfl, rfl⟩ := T.α₃_inj (by rw [hw]; exact T.one_lt) (by rw [hw']; exact T.one_lt) hb
  subst hr
  rfl

/-- **The collar map descends to the rim:** equal rim point and radius give the same collar point. -/
theorem Φ_congr {q q' : T.QQ} (hr : T.rad q = T.rad q') (hb : T.base q = T.base q') : T.Φ q = T.Φ q' := by
  rcases q with (c | c) | (c | c) <;> rcases q' with (c' | c') | (c' | c')
  · exact T.con_2c_2c c c' hr hb
  · exact T.con_2c_2f c c' hr hb
  · exact T.con_2c_3c c c' hr hb
  · exact (T.con_2c_3f c c' hb).elim
  · exact (T.con_2c_2f c' c hr.symm hb.symm).symm
  · exact T.con_2f_2f c c' hr hb
  · exact (T.con_2f_3c c c' hb).elim
  · exact (T.con_2f_3f c c' hb).elim
  · exact (T.con_2c_3c c' c hr.symm hb.symm).symm
  · exact (T.con_2f_3c c' c hb.symm).elim
  · exact T.con_3c_3c c c' hr hb
  · exact T.con_3c_3f c c' hr hb
  · exact (T.con_2c_3f c' c hb.symm).elim
  · exact (T.con_2f_3f c' c hb.symm).elim
  · exact (T.con_3c_3f c' c hr.symm hb.symm).symm
  · exact T.con_3f_3f c c' hr hb

theorem Φ_eq_iff {q q' : T.QQ} : T.Φ q = T.Φ q' ↔ T.rad q = T.rad q' ∧ T.base q = T.base q' :=
  ⟨T.Φ_fibre, fun h => T.Φ_congr h.1 h.2⟩


/-! ## The collar fills `Om ∖ Xo`, and leaves `X` for `r > 0` -/

theorem unit_exists {v : E2} (hv : 1 ≤ ‖v‖) : ∃ u : E2, ‖u‖ = 1 ∧ (1 + (‖v‖ - 1)) • u = v := by
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
  · rw [show 1 + (‖v‖ - 1) = ‖v‖ by ring, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]

/-- Inverting the transition: every `v` with `1 + r ≤ ‖v‖ < 1 + ell` is `ω r v₁` for a cap-annulus `v₁`. -/
theorem ω_solve {r : ℝ} (hr0 : 0 ≤ r) (_hr : r ≤ T.eps) {v : E2} (hv1 : 1 + r ≤ ‖v‖) (hv2 : ‖v‖ < 1 + T.ell) :
    ∃ v₁ : E2, 1 ≤ ‖v₁‖ ∧ ‖v₁‖ ≤ 1 + T.ell ∧ T.ω r v₁ = v := by
  have hk : 0 < 1 - r / T.ell := by rw [sub_pos, div_lt_one T.ell_pos]; linarith [T.eps_lt_ell]
  have hv0 : 0 < ‖v‖ := by linarith
  set s := (‖v‖ - 1 - r) / (1 - r / T.ell) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hk.le
  have hsk : s * (1 - r / T.ell) = ‖v‖ - 1 - r := by rw [hs]; field_simp
  have hsl : s ≤ T.ell := by
    have h2 := T.ell_mul r
    by_contra hlt
    push Not at hlt
    have : T.ell * (1 - r / T.ell) < s * (1 - r / T.ell) := mul_lt_mul_of_pos_right hlt hk
    linarith
  set v₁ := ((1 + s) / ‖v‖) • v with hv₁
  have hn : ‖v₁‖ = 1 + s := by
    rw [hv₁, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hv0), div_mul_cancel₀ _ hv0.ne']
  refine ⟨v₁, by linarith, by linarith, ?_⟩
  rw [T.ω_eq (by linarith), hn, show 1 + s - 1 = s by ring, T.σ_low hsl, hsk, hv₁, smul_smul]
  have h1s : (1 + s) ≠ 0 := by linarith
  rw [show (1 + (‖v‖ - 1 - r + r)) = ‖v‖ by ring, div_mul_div_comm, mul_comm ‖v‖ (1 + s),
    div_self (mul_ne_zero h1s hv0.ne'), one_smul]

theorem base_mem_X (q : T.QQ) : T.base q ∈ T.X := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, _, _⟩, _⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, _⟩, _⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨_, _, hw⟩, _⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨_, hw⟩, _⟩)
  · exact Or.inl ⟨u, T.κ w, hu.le, rfl⟩
  · exact Or.inl ⟨u, y, hu.le, rfl⟩
  · exact Or.inr ⟨T.ρ N, w, hw.le, rfl⟩
  · exact Or.inr ⟨m, w, hw.le, rfl⟩

/-- A push of radius `r > 0` leaves the closed union. -/
theorem Φ_not_mem_X {q : T.QQ} (hq : 0 < T.rad q) : T.Φ q ∉ T.X := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  all_goals change 0 < r at hq
  · change T.α₂ ((1 + r) • u) (T.κ (T.ω r w)) ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hu) h
      have := congrArg norm h1
      rw [norm_push hr0 hu] at this; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (lt_of_le_of_lt hw' T.one_lt)).mp h.symm
      have h3 := T.κ_inj (T.ω_norm_le hr0 hre hw1 hw2) (lt_of_le_of_lt hw' T.one_lt) h1
      have hn := congrArg norm h3
      rw [T.ω_norm hr0 hw1] at hn
      have := T.σ_pos hr0 (show 0 ≤ ‖w‖ - 1 by linarith) (Or.inl hq)
      linarith
  · change T.α₂ ((1 + r) • u) y ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hu) h
      have := congrArg norm h1
      rw [norm_push hr0 hu] at this; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (T.push_lt hr0 hre hu) (lt_of_le_of_lt hw' T.one_lt)).mp h.symm
      exact hy w' (by linarith [T.ell_pos]) h1
  · change T.α₃ (T.ρ (T.ω r N)) ((1 + r) • w) ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hw)).mp h
      have h3 := T.ρ_inj (T.ω_norm_le hr0 hre hN1 hN2) (lt_of_le_of_lt hN' T.one_lt) h2
      have hn := congrArg norm h3
      rw [T.ω_norm hr0 hN1] at hn
      have := T.σ_pos hr0 (show 0 ≤ ‖N‖ - 1 by linarith) (Or.inl hq)
      linarith
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_of_le_of_lt hw' T.one_lt) (T.push_lt hr0 hre hw) h
      have := congrArg norm h1
      rw [norm_push hr0 hw] at this; linarith
  · change T.α₃ m ((1 + r) • w) ∉ T.X
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_of_le_of_lt hN' T.one_lt) (T.push_lt hr0 hre hw)).mp h
      exact hm N' (by linarith [T.ell_pos]) h2
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_of_le_of_lt hw' T.one_lt) (T.push_lt hr0 hre hw) h
      have := congrArg norm h1
      rw [norm_push hr0 hw] at this; linarith

theorem Φ_rad_zero {q : T.QQ} (hq : T.rad q = 0) : T.Φ q = T.base q := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  all_goals change r = 0 at hq
  all_goals subst hq
  · change T.α₂ ((1 + 0) • u) (T.κ (T.ω 0 w)) = T.α₂ u (T.κ w)
    rw [T.ω_zero hw1, add_zero, one_smul]
  · change T.α₂ ((1 + 0) • u) y = T.α₂ u y
    rw [add_zero, one_smul]
  · change T.α₃ (T.ρ (T.ω 0 N)) ((1 + 0) • w) = T.α₃ (T.ρ N) w
    rw [T.ω_zero hN1, add_zero, one_smul]
  · change T.α₃ m ((1 + 0) • w) = T.α₃ m w
    rw [add_zero, one_smul]

theorem base_not_mem_Xo (q : T.QQ) : T.base q ∉ T.Xo := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  · change T.α₂ u (T.κ w) ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_trans hN' T.one_lt) (by rw [hu]; exact T.one_lt) h
      rw [h1] at hN'; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (lt_trans hw' T.one_lt)).mp h.symm
      have := T.κ_inj (T.lt_lam_of_le_ell hw2) (lt_trans hw' T.one_lt) h1
      rw [this] at hw1; linarith
  · change T.α₂ u y ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨h1, _⟩ := T.α₂_inj (lt_trans hN' T.one_lt) (by rw [hu]; exact T.one_lt) h
      rw [h1] at hN'; linarith
    · obtain ⟨h1, _⟩ := (T.seam _ _ _ _ (by rw [hu]; exact T.one_lt) (lt_trans hw' T.one_lt)).mp h.symm
      exact hy w' (by linarith [T.ell_pos]) h1
  · change T.α₃ (T.ρ N) w ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_trans hN' T.one_lt) (by rw [hw]; exact T.one_lt)).mp h
      have := T.ρ_inj (T.lt_lam_of_le_ell hN2) (lt_trans hN' T.one_lt) h2
      rw [this] at hN1; linarith
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_trans hw' T.one_lt) (by rw [hw]; exact T.one_lt) h
      rw [h1] at hw'; linarith
  · change T.α₃ m w ∉ T.Xo
    rintro (⟨N', y', hN', h⟩ | ⟨m', w', hw', h⟩)
    · obtain ⟨_, h2⟩ := (T.seam _ _ _ _ (lt_trans hN' T.one_lt) (by rw [hw]; exact T.one_lt)).mp h
      exact hm N' (by linarith [T.ell_pos]) h2
    · obtain ⟨_, h1⟩ := T.α₃_inj (lt_trans hw' T.one_lt) (by rw [hw]; exact T.one_lt) h
      rw [h1] at hw'; linarith

theorem Φ_not_mem_Xo (q : T.QQ) : T.Φ q ∉ T.Xo := by
  rcases eq_or_lt_of_le (T.rad_nonneg q) with h | h
  · rw [T.Φ_rad_zero h.symm]; exact T.base_not_mem_Xo q
  · exact fun hx => T.Φ_not_mem_X h ((Or.elim hx (fun ⟨N, y, hN, e⟩ => Or.inl ⟨N, y, hN.le, e⟩)
      (fun ⟨m, w, hw, e⟩ => Or.inr ⟨m, w, hw.le, e⟩)))

theorem Φ_mem_Om {q : T.QQ} (hq : T.rad q < T.eps) : T.Φ q ∈ T.Om T.eps := by
  rcases q with (⟨⟨⟨u, w⟩, r⟩, ⟨hu, hw1, hw2⟩, hr0, hre⟩ | ⟨⟨⟨u, y⟩, r⟩, ⟨hu, hy⟩, hr0, hre⟩) |
    (⟨⟨⟨N, w⟩, r⟩, ⟨hN1, hN2, hw⟩, hr0, hre⟩ | ⟨⟨⟨m, w⟩, r⟩, ⟨hm, hw⟩, hr0, hre⟩)
  all_goals change r < T.eps at hq
  · exact Or.inl ⟨_, _, by rw [norm_push hr0 hu]; linarith, rfl⟩
  · exact Or.inl ⟨_, _, by rw [norm_push hr0 hu]; linarith, rfl⟩
  · exact Or.inr ⟨_, _, by rw [norm_push hr0 hw]; linarith, rfl⟩
  · exact Or.inr ⟨_, _, by rw [norm_push hr0 hw]; linarith, rfl⟩


/-- A cap-2 parameter with push radius `r`, solving for the cap point. -/
theorem exists_cap2 {r : ℝ} (hr0 : 0 ≤ r) (hre : r < T.eps) {u w₀ : E2} (hu : ‖u‖ = 1)
    (hw1 : 1 + r ≤ ‖w₀‖) (hw2 : ‖w₀‖ < 1 + T.ell) :
    ∃ q : T.QQ, T.rad q < T.eps ∧ T.Φ q = T.α₂ ((1 + r) • u) (T.κ w₀) := by
  obtain ⟨w₁, h1, h2, h3⟩ := T.ω_solve hr0 hre.le hw1 hw2
  exact ⟨.inl (.inl ⟨((u, w₁), r), ⟨hu, h1, h2⟩, hr0, hre.le⟩), hre, by
    change T.α₂ ((1 + r) • u) (T.κ (T.ω r w₁)) = _
    rw [h3]⟩

theorem exists_cap3 {r : ℝ} (hr0 : 0 ≤ r) (hre : r < T.eps) {w N₀ : E2} (hw : ‖w‖ = 1)
    (hN1 : 1 + r ≤ ‖N₀‖) (hN2 : ‖N₀‖ < 1 + T.ell) :
    ∃ q : T.QQ, T.rad q < T.eps ∧ T.Φ q = T.α₃ (T.ρ N₀) ((1 + r) • w) := by
  obtain ⟨N₁, h1, h2, h3⟩ := T.ω_solve hr0 hre.le hN1 hN2
  exact ⟨.inr (.inl ⟨((N₁, w), r), ⟨h1, h2, hw⟩, hr0, hre.le⟩), hre, by
    change T.α₃ (T.ρ (T.ω r N₁)) ((1 + r) • w) = _
    rw [h3]⟩

/-- **The collar fills `Om ∖ Xo`.** -/
theorem exists_Φ {p : W} (hp : p ∈ T.Om T.eps) (hpo : p ∉ T.Xo) : ∃ q : T.QQ, T.rad q < T.eps ∧ T.Φ q = p := by
  have hεl := T.eps_lt_ell
  rcases hp with ⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩
  · -- outgoing chart
    have hN1 : 1 ≤ ‖N‖ := by
      by_contra h; exact hpo (Or.inl ⟨N, y, not_le.mp h, rfl⟩)
    obtain ⟨u, hu, hNu⟩ := unit_exists hN1
    set r := ‖N‖ - 1 with hr
    have hr0 : 0 ≤ r := by linarith
    have hre : r < T.eps := by linarith
    by_cases hy : ∃ w₀ : E2, ‖w₀‖ < 1 + T.ell ∧ y = T.κ w₀
    · obtain ⟨w₀, hw₀, rfl⟩ := hy
      have hw₀1 : 1 ≤ ‖w₀‖ := by
        by_contra h
        have h' : ‖w₀‖ < 1 := not_le.mp h
        have hs := (T.seam N w₀ (T.κ w₀) (T.ρ N) (by linarith [T.ell_add_eps, T.ell_pos])
          (by linarith [T.one_add_ell_lt])).mpr ⟨rfl, rfl⟩
        exact hpo (Or.inr ⟨T.ρ N, w₀, h', hs.symm⟩)
      rcases le_or_gt (1 + r) ‖w₀‖ with hrw | hrw
      · obtain ⟨q, hq, hΦ⟩ := T.exists_cap2 hr0 hre hu hrw hw₀
        exact ⟨q, hq, by rw [hΦ, hNu]⟩
      · -- the incoming collar near the corner
        obtain ⟨wh, hwh, hwu⟩ := unit_exists hw₀1
        have hseam := (T.seam N w₀ (T.κ w₀) (T.ρ N) (by linarith [T.ell_add_eps, T.ell_pos])
          (by linarith [T.one_add_ell_lt])).mpr ⟨rfl, rfl⟩
        obtain ⟨q, hq, hΦ⟩ := T.exists_cap3 (r := ‖w₀‖ - 1) (by linarith) (by linarith) hwh
          (show 1 + (‖w₀‖ - 1) ≤ ‖N‖ by linarith) (by linarith)
        exact ⟨q, hq, by rw [hΦ, hwu, hseam]⟩
    · push Not at hy
      exact ⟨.inl (.inr ⟨((u, y), r), ⟨hu, fun w₀ hw₀ => hy w₀ hw₀⟩, hr0, hre.le⟩), hre, by
        change T.α₂ ((1 + r) • u) y = _
        rw [hNu]⟩
  · -- incoming chart
    have hw1 : 1 ≤ ‖w‖ := by
      by_contra h; exact hpo (Or.inr ⟨m, w, not_le.mp h, rfl⟩)
    obtain ⟨wh, hwh, hwu⟩ := unit_exists hw1
    set r := ‖w‖ - 1 with hr
    have hr0 : 0 ≤ r := by linarith
    have hre : r < T.eps := by linarith
    by_cases hm : ∃ N₀ : E2, ‖N₀‖ < 1 + T.ell ∧ m = T.ρ N₀
    · obtain ⟨N₀, hN₀, rfl⟩ := hm
      have hN₀1 : 1 ≤ ‖N₀‖ := by
        by_contra h
        have h' : ‖N₀‖ < 1 := not_le.mp h
        have hs := (T.seam N₀ w (T.κ w) (T.ρ N₀) (by linarith [T.one_add_ell_lt])
          (by linarith [T.ell_add_eps, T.ell_pos])).mpr ⟨rfl, rfl⟩
        exact hpo (Or.inl ⟨N₀, T.κ w, h', hs⟩)
      rcases le_or_gt (1 + r) ‖N₀‖ with hrN | hrN
      · obtain ⟨q, hq, hΦ⟩ := T.exists_cap3 hr0 hre hwh hrN hN₀
        exact ⟨q, hq, by rw [hΦ, hwu]⟩
      · obtain ⟨u, hu, hNu⟩ := unit_exists hN₀1
        have hseam := (T.seam N₀ w (T.κ w) (T.ρ N₀) (by linarith [T.one_add_ell_lt])
          (by linarith [T.ell_add_eps, T.ell_pos])).mpr ⟨rfl, rfl⟩
        obtain ⟨q, hq, hΦ⟩ := T.exists_cap2 (r := ‖N₀‖ - 1) (by linarith) (by linarith) hu
          (show 1 + (‖N₀‖ - 1) ≤ ‖w‖ by linarith) (by linarith)
        exact ⟨q, hq, by rw [hΦ, hNu, hseam]⟩
    · push Not at hm
      exact ⟨.inr (.inr ⟨((m, wh), r), ⟨fun N₀ hN₀ => hm N₀ hN₀, hwh⟩, hr0, hre.le⟩), hre, by
        change T.α₃ m ((1 + r) • wh) = _
        rw [hwu]⟩


/-! ## Continuity and compactness of the collar parameter space -/

theorem continuous_ω_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → E2} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => T.ω (f x) (g x) := by
  have hn : Continuous fun x => 1 + T.σ (f x) (‖g x‖ - 1) := by
    unfold σ
    exact continuous_const.add ((hg.norm.sub continuous_const).add (hf.mul (continuous_const.max
      (continuous_const.sub ((hg.norm.sub continuous_const).div_const _)))))
  have hd : Continuous fun x => max ‖g x‖ (1/2 : ℝ) := hg.norm.max continuous_const
  have hq : Continuous fun x => (1 + T.σ (f x) (‖g x‖ - 1)) / max ‖g x‖ (1/2 : ℝ) :=
    hn.div hd (fun x => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')
  exact hq.smul hg

theorem continuous_Φ2c : Continuous T.Φ2c := by
  have hA : Continuous fun q : T.Q2c => (⟨(1 + q.1.2) • q.1.1.1, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.1)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hB : Continuous fun q : T.Q2c => (⟨T.ω q.1.2 q.1.1.2, mem_ball_zero_iff.mpr
      (T.ω_norm_le q.2.2.1 q.2.2.2 q.2.1.2.1 q.2.1.2.2)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk
    exact T.continuous_ω_comp (by fun_prop) (by fun_prop)
  exact T.emb₂.continuous.comp (hA.prodMk (T.embκ.continuous.comp hB))

theorem continuous_Φ2f : Continuous T.Φ2f := by
  have hA : Continuous fun q : T.Q2f => (⟨(1 + q.1.2) • q.1.1.1, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.1)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hY : Continuous fun q : T.Q2f => q.1.1.2 := (continuous_snd.comp continuous_fst).comp continuous_subtype_val
  exact T.emb₂.continuous.comp (hA.prodMk hY)

theorem continuous_Φ3c : Continuous T.Φ3c := by
  have hA : Continuous fun q : T.Q3c => (⟨(1 + q.1.2) • q.1.1.2, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.2.2)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hB : Continuous fun q : T.Q3c => (⟨T.ω q.1.2 q.1.1.1, mem_ball_zero_iff.mpr
      (T.ω_norm_le q.2.2.1 q.2.2.2 q.2.1.1 q.2.1.2.1)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk
    exact T.continuous_ω_comp (by fun_prop) (by fun_prop)
  exact T.emb₃.continuous.comp ((T.embρ.continuous.comp hB).prodMk hA)

theorem continuous_Φ3f : Continuous T.Φ3f := by
  have hA : Continuous fun q : T.Q3f => (⟨(1 + q.1.2) • q.1.1.2, mem_ball_zero_iff.mpr
      (T.push_lt q.2.2.1 q.2.2.2 q.2.1.2)⟩ : ball (0:E2) T.lam) := by
    apply Continuous.subtype_mk; fun_prop
  have hM : Continuous fun q : T.Q3f => q.1.1.1 := (continuous_fst.comp continuous_fst).comp continuous_subtype_val
  exact T.emb₃.continuous.comp (hM.prodMk hA)

theorem continuous_Φ : Continuous T.Φ :=
  (T.continuous_Φ2c.sumElim T.continuous_Φ2f).sumElim (T.continuous_Φ3c.sumElim T.continuous_Φ3f)

theorem continuous_rad : Continuous T.rad :=
  ((continuous_snd.comp continuous_subtype_val).sumElim (continuous_snd.comp continuous_subtype_val)).sumElim
    ((continuous_snd.comp continuous_subtype_val).sumElim (continuous_snd.comp continuous_subtype_val))

theorem isOpen_capImage₂ : IsOpen {y : S₂ | ∃ w : E2, ‖w‖ < 1 + T.ell ∧ y = T.κ w} := by
  have h := T.embκ.isOpenMap {w : ball (0:E2) T.lam | ‖(w : E2)‖ < 1 + T.ell}
    (isOpen_lt (continuous_subtype_val.norm) continuous_const)
  convert h using 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_ball_zero_iff.mpr (lt_trans hw T.one_add_ell_lt)⟩, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem isOpen_capImage₃ : IsOpen {m : S₃ | ∃ N : E2, ‖N‖ < 1 + T.ell ∧ m = T.ρ N} := by
  have h := T.embρ.isOpenMap {w : ball (0:E2) T.lam | ‖(w : E2)‖ < 1 + T.ell}
    (isOpen_lt (continuous_subtype_val.norm) continuous_const)
  convert h using 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_ball_zero_iff.mpr (lt_trans hw T.one_add_ell_lt)⟩, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem isCompact_Icc_eps : IsCompact (Icc (0:ℝ) T.eps) := isCompact_Icc

theorem isCompact_Q2c : IsCompact T.Q2c := by
  have hK : IsCompact ((sphere (0:E2) 1 ×ˢ closedBall (0:E2) (1 + T.ell)) ×ˢ Icc (0:ℝ) T.eps) :=
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.1‖ := by fun_prop
    have c2 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.2‖ := by fun_prop
    have c3 : Continuous fun x : (E2 × E2) × ℝ => x.2 := continuous_snd
    exact ((isClosed_eq c1 continuous_const).inter ((isClosed_le continuous_const c2).inter
      (isClosed_le c2 continuous_const))).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨mem_sphere_zero_iff_norm.mpr h1, mem_closedBall_zero_iff.mpr h3⟩, h4, h5⟩

theorem isCompact_Q3c : IsCompact T.Q3c := by
  have hK : IsCompact ((closedBall (0:E2) (1 + T.ell) ×ˢ sphere (0:E2) 1) ×ˢ Icc (0:ℝ) T.eps) :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.1‖ := by fun_prop
    have c2 : Continuous fun x : (E2 × E2) × ℝ => ‖x.1.2‖ := by fun_prop
    have c3 : Continuous fun x : (E2 × E2) × ℝ => x.2 := continuous_snd
    exact ((isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
      (isClosed_eq c2 continuous_const))).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨mem_closedBall_zero_iff.mpr h2, mem_sphere_zero_iff_norm.mpr h3⟩, h4, h5⟩

theorem isCompact_Q2f [CompactSpace S₂] : IsCompact T.Q2f := by
  have hK : IsCompact ((sphere (0:E2) 1 ×ˢ (univ : Set S₂)) ×ˢ Icc (0:ℝ) T.eps) :=
    ((isCompact_sphere _ _).prod isCompact_univ).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : Continuous fun x : (E2 × S₂) × ℝ => ‖x.1.1‖ := by fun_prop
    have c3 : Continuous fun x : (E2 × S₂) × ℝ => x.2 := continuous_snd
    have hcl : IsClosed {x : (E2 × S₂) × ℝ | ∀ w : E2, ‖w‖ < 1 + T.ell → x.1.2 ≠ T.κ w} := by
      have := (T.isOpen_capImage₂.isClosed_compl).preimage (continuous_snd.comp continuous_fst :
        Continuous fun x : (E2 × S₂) × ℝ => x.1.2)
      convert this using 1
      ext x
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_compl_iff, not_exists, not_and]
      exact ⟨fun h w hw e => h w hw e, fun h w hw e => h w hw e⟩
    exact ((isClosed_eq c1 continuous_const).inter hcl).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨h1, _⟩, h4, h5⟩
    exact ⟨⟨mem_sphere_zero_iff_norm.mpr h1, mem_univ _⟩, h4, h5⟩

theorem isCompact_Q3f [CompactSpace S₃] : IsCompact T.Q3f := by
  have hK : IsCompact (((univ : Set S₃) ×ˢ sphere (0:E2) 1) ×ˢ Icc (0:ℝ) T.eps) :=
    (isCompact_univ.prod (isCompact_sphere _ _)).prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have c2 : Continuous fun x : (S₃ × E2) × ℝ => ‖x.1.2‖ := by fun_prop
    have c3 : Continuous fun x : (S₃ × E2) × ℝ => x.2 := continuous_snd
    have hcl : IsClosed {x : (S₃ × E2) × ℝ | ∀ N : E2, ‖N‖ < 1 + T.ell → x.1.1 ≠ T.ρ N} := by
      have := (T.isOpen_capImage₃.isClosed_compl).preimage (continuous_fst.comp continuous_fst :
        Continuous fun x : (S₃ × E2) × ℝ => x.1.1)
      convert this using 1
      ext x
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_compl_iff, not_exists, not_and]
      exact ⟨fun h w hw e => h w hw e, fun h w hw e => h w hw e⟩
    exact (hcl.inter (isClosed_eq c2 continuous_const)).inter ((isClosed_le continuous_const c3).inter
      (isClosed_le c3 continuous_const))
  · rintro x ⟨⟨_, h2⟩, h4, h5⟩
    exact ⟨⟨mem_univ _, mem_sphere_zero_iff_norm.mpr h2⟩, h4, h5⟩

instance compactSpace_QQ [CompactSpace S₂] [CompactSpace S₃] : CompactSpace T.QQ := by
  have := isCompact_iff_compactSpace.mp T.isCompact_Q2c
  have := isCompact_iff_compactSpace.mp T.isCompact_Q2f
  have := isCompact_iff_compactSpace.mp T.isCompact_Q3c
  have := isCompact_iff_compactSpace.mp T.isCompact_Q3f
  infer_instance

end TwoTubes
end Poincare4D.ActualOpenCollaredFootprint
