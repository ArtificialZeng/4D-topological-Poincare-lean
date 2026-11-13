import CappedLayersTarget

/-! Round layer cover of ℝ⁴ with radii off a prescribed countable set, its pullback
along homeomorphisms, and preconnectedness of the round pieces. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaCappedLayers
open Poincare4D.BetaLocalization

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A radius in (n+1,n+2) off a countable set of reals. -/
theorem exists_radius (N : Set ℝ) (hN : N.Countable) (n : ℕ) :
    ∃ ρ : ℝ, ρ ∉ N ∧ (n : ℝ) + 1 < ρ ∧ ρ < n + 2 := by
  obtain ⟨z,hz,h1,h2⟩ := (hN.dense_compl ℝ).exists_between
    (show (n : ℝ) + 1 < n + 2 by linarith)
  exact ⟨z,hz,h1,h2⟩

/-- Inner radius of the n-th band; the first band has no inner wall. -/
def lo (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => -1
  | k+1 => ρ k

def band (ρ : ℕ → ℝ) (n : ℕ) : Set E4 := {v | lo ρ n ≤ ‖v‖ ∧ ‖v‖ ≤ ρ n}
def wall (ρ : ℕ → ℝ) (n : ℕ) : Set E4 := {v | ‖v‖ = lo ρ n ∨ ‖v‖ = ρ n}

section
variable (ρ : ℕ → ℝ) (h1 : ∀ n : ℕ, (n : ℝ) + 1 < ρ n) (h2 : ∀ n, ρ n < n + 2)
include h1 h2

theorem rho_lt {i j : ℕ} (hij : i < j) : ρ i < ρ j := by
  have := h2 i; have := h1 j
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  linarith

theorem rho_le {i j : ℕ} (hij : i ≤ j) : ρ i ≤ ρ j := by
  rcases hij.lt_or_eq with h | h
  · exact (rho_lt ρ h1 h2 h).le
  · rw [h]

theorem rho_le_lo {i j : ℕ} (hij : i < j) : ρ i ≤ lo ρ j := by
  cases j with
  | zero => omega
  | succ k => exact rho_le ρ h1 h2 (by omega)

theorem lo_lt (n : ℕ) : lo ρ n < ρ n := by
  cases n with
  | zero => have := h1 0; simp [lo] at *; linarith
  | succ k => exact rho_lt ρ h1 h2 (by omega)

/-- The round cover of ℝ⁴. -/
def roundCover : LayerCover E4 where
  band := band ρ
  wall := wall ρ
  closed n := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  compact n := (isCompact_closedBall (0 : E4) (ρ n)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun v hv => by simpa using hv.2)
  cover := by
    apply eq_univ_of_forall
    intro v
    have hex : ∃ n, ‖v‖ ≤ ρ n := by
      refine ⟨⌈‖v‖⌉₊,?_⟩
      have := h1 ⌈‖v‖⌉₊
      have := Nat.le_ceil ‖v‖
      linarith
    classical
    let n := Nat.find hex
    refine mem_iUnion.2 ⟨n,?_,Nat.find_spec hex⟩
    cases hn : n with
    | zero => simp only [lo]; linarith [norm_nonneg v]
    | succ k =>
      have hk : k < Nat.find hex := by omega
      have := Nat.find_min hex hk
      simp only [lo]
      linarith
  locallyFinite := by
    intro v
    refine ⟨ball v 1,ball_mem_nhds v one_pos,?_⟩
    apply (Set.finite_lt_nat (⌈‖v‖⌉₊ + 2)).subset
    rintro n ⟨w,hw,hwv⟩
    have hd : ‖w‖ < ‖v‖ + 1 := by
      have := norm_sub_norm_le w v
      rw [mem_ball,dist_eq_norm] at hwv
      linarith
    change n < ⌈‖v‖⌉₊ + 2
    cases n with
    | zero => omega
    | succ k =>
      have hl := hw.1
      simp only [lo] at hl
      have := h1 k
      have := Nat.le_ceil ‖v‖
      have : (k : ℝ) < ⌈‖v‖⌉₊ := by linarith
      have : k < ⌈‖v‖⌉₊ := by exact_mod_cast this
      omega
  overlap := by
    intro i j hij v ⟨hi,hj⟩
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · right
      have := rho_le_lo ρ h1 h2 h
      exact le_antisymm hi.2 (this.trans hj.1)
    · left
      have := rho_le_lo ρ h1 h2 h
      exact le_antisymm (hj.2.trans this) hi.1

omit h1 h2 in
theorem wall_norm (n : ℕ) (v : E4) (hv : v ∈ wall ρ n) : ∃ k, ‖v‖ = ρ k := by
  rcases hv with hv | hv
  · cases n with
    | zero => simp [lo] at hv; linarith [norm_nonneg v]
    | succ k => exact ⟨k,hv⟩
  · exact ⟨n,hv⟩
end

/-- Pull back a layer cover along a homeomorphism. -/
def LayerCover.comap {Y Z : Type} [MetricSpace Y] [MetricSpace Z] (G : LayerCover Z)
    (e : Y ≃ₜ Z) : LayerCover Y where
  band n := e ⁻¹' G.band n
  wall n := e ⁻¹' G.wall n
  closed n := (G.closed n).preimage e.continuous
  compact n := e.isCompact_preimage.2 (G.compact n)
  cover := by rw [← preimage_iUnion,G.cover,preimage_univ]
  locallyFinite := G.locallyFinite.preimage_continuous e.continuous
  overlap i j hij x hx := G.overlap i j hij hx

theorem one_lt_rank : (1 : Cardinal) < Module.rank ℝ E4 := by
  have := Module.lt_rank_of_lt_finrank (R := ℝ) (M := E4) (n := 1)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  simpa using this

/-- Norm-shells over a preconnected set of positive radii are preconnected. -/
theorem isPreconnected_norm_preimage (I : Set ℝ) (hI : IsPreconnected I)
    (hpos : ∀ t ∈ I, 0 < t) : IsPreconnected {v : E4 | ‖v‖ ∈ I} := by
  have he : {v : E4 | ‖v‖ ∈ I} = (fun p : E4 × ℝ => p.2 • p.1) '' (sphere (0 : E4) 1 ×ˢ I) := by
    ext v
    constructor
    · intro hv
      have hn : 0 < ‖v‖ := hpos _ hv
      refine ⟨(‖v‖⁻¹ • v,‖v‖),⟨?_,hv⟩,?_⟩
      · simp [norm_smul,hn.ne']
      · simp [smul_smul,hn.ne']
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      have : ‖t • u‖ = t := by rw [norm_smul,hu',mul_one,Real.norm_eq_abs,abs_of_pos (hpos t ht)]
      change ‖t • u‖ ∈ I
      rw [this]; exact ht
  rw [he]
  exact ((isPreconnected_sphere one_lt_rank 0 1).prod hI).image _
    (continuous_snd.smul continuous_fst).continuousOn

theorem isPreconnected_inner (a : ℝ) : IsPreconnected {v : E4 | ‖v‖ < a} := by
  have : {v : E4 | ‖v‖ < a} = ball 0 a := by ext v; simp
  rw [this]; exact (convex_ball 0 a).isPreconnected

theorem isPreconnected_shell (a b : ℝ) : IsPreconnected {v : E4 | a < ‖v‖ ∧ ‖v‖ < b} := by
  rcases lt_or_ge a 0 with ha | ha
  · have : {v : E4 | a < ‖v‖ ∧ ‖v‖ < b} = {v : E4 | ‖v‖ < b} := by
      ext v; simp only [mem_ofPred_eq]
      exact ⟨fun h => h.2,fun h => ⟨ha.trans_le (norm_nonneg v),h⟩⟩
    rw [this]; exact isPreconnected_inner b
  · exact isPreconnected_norm_preimage (Ioo a b) isPreconnected_Ioo
      (fun t ht => ha.trans_lt ht.1)

theorem isPreconnected_outer (b : ℝ) (hb : 0 ≤ b) : IsPreconnected {v : E4 | b < ‖v‖} :=
  isPreconnected_norm_preimage (Ioi b) isPreconnected_Ioi (fun _ ht => hb.trans_lt ht)
end Poincare4D.BetaCappedLayers
