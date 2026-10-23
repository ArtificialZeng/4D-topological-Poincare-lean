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

/-- The disjoint sum of the four rim pieces. -/
abbrev PP := (T.P2c ⊕ T.P2f) ⊕ (T.P3c ⊕ T.P3f)

/-- The rim point of a parameter. -/
def base : T.PP → W
  | .inl (.inl q) => T.α₂ q.1.1 (T.κ q.1.2)
  | .inl (.inr q) => T.α₂ q.1.1 q.1.2
  | .inr (.inl q) => T.α₃ (T.ρ q.1.1) q.1.2
  | .inr (.inr q) => T.α₃ q.1.1 q.1.2

end TwoTubes
end Poincare4D.ActualOpenCollaredFootprint
