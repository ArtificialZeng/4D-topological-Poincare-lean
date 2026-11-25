import H2PRadialRetract
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Uniform approximation of any continuous map `I × I → E5G` avoiding a point
`q₀ ∈ ball y0 δ` via bilinear hat interpolation on an `N × N` grid. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Finset
open scoped RealInnerProductSpace

namespace Poincare4D.H2N

private def hat1D (N : ℕ) (k : Fin (N + 1)) (t : unitInterval) : ℝ :=
  max 0 (1 - |(N : ℝ) * (t : ℝ) - (k : ℝ)|)

private theorem hat1D_nonneg (N : ℕ) (k : Fin (N + 1)) (t : unitInterval) :
    0 ≤ hat1D N k t := le_max_left _ _

private theorem hat1D_continuous (N : ℕ) (k : Fin (N + 1)) : Continuous (hat1D N k) := by
  unfold hat1D
  exact continuous_const.max (continuous_const.sub
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)

private def gridPt (N : ℕ) (hN : 0 < N) (k : Fin (N + 1)) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.2 hN)).2 (Nat.cast_le.2 (Nat.lt_succ_iff.1 k.isLt))⟩

private def gridCell (N : ℕ) (hN : 0 < N) (t : unitInterval) : Fin N :=
  ⟨min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1), by omega⟩

private theorem gridCell_bounds (N : ℕ) (hN : 0 < N) (t : unitInterval) :
    ((gridCell N hN t : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧
    (N : ℝ) * (t : ℝ) ≤ ((gridCell N hN t : ℕ) : ℝ) + 1 := by
  have hnn : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.property.1
  have hle : (N : ℝ) * (t : ℝ) ≤ (N : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg N)
  dsimp only [gridCell]
  by_cases h : Nat.floor ((N : ℝ) * (t : ℝ)) ≤ N - 1
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right (le_of_not_ge h)]
    have hge : N ≤ Nat.floor ((N : ℝ) * (t : ℝ)) := by omega
    have hNle : (N : ℝ) ≤ (N : ℝ) * (t : ℝ) := (Nat.cast_le.2 hge).trans (Nat.floor_le hnn)
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      have := Nat.sub_add_cancel hN; exact_mod_cast this
    constructor <;> linarith

private theorem hat1D_eq_zero_of_ne (N : ℕ) (hN : 0 < N) (t : unitInterval) (k : Fin (N + 1))
    (h0 : k.val ≠ (gridCell N hN t).val) (h1 : k.val ≠ (gridCell N hN t).val + 1) :
    hat1D N k t = 0 := by
  obtain ⟨hb1, hb2⟩ := gridCell_bounds N hN t
  unfold hat1D; apply max_eq_left; rw [sub_nonpos]
  have hlt_or : k.val + 1 ≤ (gridCell N hN t).val ∨ (gridCell N hN t).val + 2 ≤ k.val := by omega
  rcases hlt_or with hl | hr
  · have hcast : (k : ℝ) + 1 ≤ ((gridCell N hN t : ℕ) : ℝ) := by exact_mod_cast hl
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hcast : ((gridCell N hN t : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hr
    rw [abs_of_nonpos (by linarith)]; linarith

private theorem hat1D_pair_sum (N : ℕ) (hN : 0 < N) (t : unitInterval) :
    let i := gridCell N hN t
    let i0 : Fin (N + 1) := ⟨i.val, by omega⟩
    let i1 : Fin (N + 1) := ⟨i.val + 1, by omega⟩
    hat1D N i0 t + hat1D N i1 t = 1 := by
  obtain ⟨hb1, hb2⟩ := gridCell_bounds N hN t
  dsimp only [hat1D]
  have h0 : |(N : ℝ) * (t : ℝ) - ((gridCell N hN t : ℕ) : ℝ)| = (N : ℝ) * (t : ℝ) - ((gridCell N hN t : ℕ) : ℝ) :=
    abs_of_nonneg (by linarith)
  have h1 : |(N : ℝ) * (t : ℝ) - (((gridCell N hN t).val + 1 : ℕ) : ℝ)| =
      ((gridCell N hN t : ℕ) : ℝ) + 1 - (N : ℝ) * (t : ℝ) := by
    push_cast; rw [abs_of_nonpos (by linarith)]; ring
  rw [h0, h1, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private def gridBilinear (N : ℕ) (hN : 0 < N) (g : unitInterval × unitInterval → E5G)
    (p : unitInterval × unitInterval) : E5G :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    (hat1D N i p.1 * hat1D N j p.2) • g (gridPt N hN i, gridPt N hN j)

private theorem gridBilinear_continuous (N : ℕ) (hN : 0 < N) (g : unitInterval × unitInterval → E5G) :
    Continuous (gridBilinear N hN g) := by
  unfold gridBilinear
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((hat1D_continuous N i).comp continuous_fst).mul
    ((hat1D_continuous N j).comp continuous_snd)).smul continuous_const

private theorem gridBilinear_cell_eq (N : ℕ) (hN : 0 < N) (g : unitInterval × unitInterval → E5G)
    (p : unitInterval × unitInterval) :
    let i := gridCell N hN p.1
    let j := gridCell N hN p.2
    let i0 : Fin (N + 1) := ⟨i.val, by omega⟩
    let i1 : Fin (N + 1) := ⟨i.val + 1, by omega⟩
    let j0 : Fin (N + 1) := ⟨j.val, by omega⟩
    let j1 : Fin (N + 1) := ⟨j.val + 1, by omega⟩
    gridBilinear N hN g p =
      (hat1D N i0 p.1 * hat1D N j0 p.2) • g (gridPt N hN i0, gridPt N hN j0) +
      (hat1D N i0 p.1 * hat1D N j1 p.2) • g (gridPt N hN i0, gridPt N hN j1) +
      (hat1D N i1 p.1 * hat1D N j0 p.2) • g (gridPt N hN i1, gridPt N hN j0) +
      (hat1D N i1 p.1 * hat1D N j1 p.2) • g (gridPt N hN i1, gridPt N hN j1) := by
  dsimp only [gridBilinear]
  let i := gridCell N hN p.1; let j := gridCell N hN p.2
  let i0 : Fin (N + 1) := ⟨i.val, by omega⟩; let i1 : Fin (N + 1) := ⟨i.val + 1, by omega⟩
  let j0 : Fin (N + 1) := ⟨j.val, by omega⟩; let j1 : Fin (N + 1) := ⟨j.val + 1, by omega⟩
  have hi_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hj_ne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hsum_j (a : Fin (N + 1)) :
      ∑ b : Fin (N + 1), (hat1D N a p.1 * hat1D N b p.2) • g (gridPt N hN a, gridPt N hN b) =
        (hat1D N a p.1 * hat1D N j0 p.2) • g (gridPt N hN a, gridPt N hN j0) +
        (hat1D N a p.1 * hat1D N j1 p.2) • g (gridPt N hN a, gridPt N hN j1) := by
    rw [← Finset.sum_subset (s₁ := {j0, j1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hj_ne]
    · intro b _ hb
      have hb0 : b.val ≠ j.val := fun h => hb (Finset.mem_insert.2 (Or.inl (Fin.ext h)))
      have hb1 : b.val ≠ j.val + 1 := fun h => hb (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h))))
      rw [hat1D_eq_zero_of_ne N hN p.2 b hb0 hb1, mul_zero, zero_smul]
  simp_rw [hsum_j]
  rw [← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hi_ne]; abel
  · intro a _ ha
    have ha0 : a.val ≠ i.val := fun h => ha (Finset.mem_insert.2 (Or.inl (Fin.ext h)))
    have ha1 : a.val ≠ i.val + 1 := fun h => ha (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h))))
    simp only [hat1D_eq_zero_of_ne N hN p.1 a ha0 ha1, zero_mul, zero_smul, zero_add]

private theorem exists_nonzero_orth_of_three (u₁ u₂ u₃ : E5G) :
    ∃ w : E5G, w ≠ 0 ∧ ⟪w, u₁⟫ = 0 ∧ ⟪w, u₂⟫ = 0 ∧ ⟪w, u₃⟫ = 0 := by
  let S : Submodule ℝ E5G := Submodule.span ℝ ({u₁, u₂, u₃} : Set E5G)
  have hfin : Module.finrank ℝ S ≤ 3 := by
    have h1 := finrank_span_le_card (R := ℝ) (M := E5G) ({u₁, u₂, u₃} : Set E5G)
    have h2 : ({u₁, u₂, u₃} : Finset E5G).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have h3 : (({u₁, u₂, u₃} : Set E5G).toFinset).card ≤ 3 := by simpa using h2
    exact h1.trans (by simpa using h3)
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  have h5 : Module.finrank ℝ E5G = 5 := finrank_euclideanSpace_fin
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have horth : Sᗮ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  exact ⟨w, hw0,
    real_inner_comm u₁ w ▸ hwS u₁ (Submodule.subset_span (by simp)),
    real_inner_comm u₂ w ▸ hwS u₂ (Submodule.subset_span (by simp)),
    real_inner_comm u₃ w ▸ hwS u₃ (Submodule.subset_span (by simp))⟩

private theorem dense_open_ne_inner (w : E5G) (hw : w ≠ 0) (c : ℝ) :
    IsOpen {y : E5G | ⟪w, y⟫ ≠ c} ∧ Dense {y : E5G | ⟪w, y⟫ ≠ c} := by
  refine ⟨isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const, ?_⟩
  rw [Metric.dense_iff]
  intro y r hr
  by_cases h : ⟪w, y⟫ = c
  · let z := y + (r / (2 * ‖w‖)) • w
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z - y = (r / (2 * ‖w‖)) • w by dsimp [z]; abel,
        norm_smul, Real.norm_of_nonneg (by positivity),
        show r / (2 * ‖w‖) * ‖w‖ = r / 2 by field_simp [hwn.ne']]; linarith
    · change ⟪w, z⟫ ≠ c
      rw [show ⟪w, z⟫ = ⟪w, y⟫ + (r / (2 * ‖w‖)) * ‖w‖ ^ 2 by
        dsimp [z]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq], h]
      have hpos : 0 < (r / (2 * ‖w‖)) * ‖w‖ ^ 2 := by positivity
      linarith
  · exact ⟨y, Metric.mem_ball_self hr, h⟩

/-- Any continuous `g : I × I → E5G` can be uniformly approximated within `ε` by a
continuous map `P` whose range misses a point `q₀ ∈ ball y0 δ`. -/
theorem exists_grid_approx_avoid (g : unitInterval × unitInterval → E5G) (hg : Continuous g)
    (y0 : E5G) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ P : unitInterval × unitInterval → E5G, Continuous P ∧
      (∀ p, ‖P p - g p‖ < ε) ∧ ∃ q₀ ∈ Metric.ball y0 δ, q₀ ∉ range P := by
  have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuous_iff.1 hunif ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / η)
  have hN : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    have : (0 : ℝ) < 1 / η := by positivity
    linarith
  have hN_inv : (1 : ℝ) / (N : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hN), mul_comm, ← div_lt_iff₀ hη]; exact hN_gt
  refine ⟨gridBilinear N hN g, gridBilinear_continuous N hN g, ?_, ?_⟩
  · intro p
    rw [gridBilinear_cell_eq N hN g p]
    let i := gridCell N hN p.1; let j := gridCell N hN p.2
    let i0 : Fin (N + 1) := ⟨i.val, by omega⟩; let i1 : Fin (N + 1) := ⟨i.val + 1, by omega⟩
    let j0 : Fin (N + 1) := ⟨j.val, by omega⟩; let j1 : Fin (N + 1) := ⟨j.val + 1, by omega⟩
    let a0 := hat1D N i0 p.1; let a1 := hat1D N i1 p.1
    let b0 := hat1D N j0 p.2; let b1 := hat1D N j1 p.2
    have ha : a0 + a1 = 1 := hat1D_pair_sum N hN p.1
    have hb : b0 + b1 = 1 := hat1D_pair_sum N hN p.2
    have hsum1 : a0 * b0 + a0 * b1 + a1 * b0 + a1 * b1 = 1 := by nlinarith
    have hdist_pt : ∀ (a : Fin (N + 1)) (b : Fin (N + 1)),
        (a = i0 ∨ a = i1) → (b = j0 ∨ b = j1) →
        ‖g (gridPt N hN a, gridPt N hN b) - g p‖ < ε := by
      intro a b ha' hb'
      rw [← dist_eq_norm]; apply hη_spec
      rw [Prod.dist_eq, max_lt_iff]
      have h1d (t : unitInterval) (k : Fin (N + 1))
          (hk : k.val = (gridCell N hN t).val ∨ k.val = (gridCell N hN t).val + 1) :
          dist (gridPt N hN k) t < η := by
        obtain ⟨hb1, hb2⟩ := gridCell_bounds N hN t
        change |(k : ℝ) / (N : ℝ) - (t : ℝ)| < η
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
        have hdiff : |(k : ℝ) - (N : ℝ) * (t : ℝ)| ≤ 1 := by
          rcases hk with h' | h'
          · rw [h', abs_of_nonpos (by linarith)]; linarith
          · rw [h']; push_cast; rw [abs_of_nonneg (by linarith)]; linarith
        have hdiv : |(k : ℝ) / (N : ℝ) - (t : ℝ)| = |(k : ℝ) - (N : ℝ) * (t : ℝ)| / (N : ℝ) := by
          rw [show (k : ℝ) / (N : ℝ) - (t : ℝ) = ((k : ℝ) - (N : ℝ) * (t : ℝ)) / (N : ℝ) by field_simp [hNpos.ne'],
            abs_div, abs_of_pos hNpos]
        rw [hdiv]; exact (div_le_div_of_nonneg_right hdiff hNpos.le).trans_lt hN_inv
      exact ⟨h1d p.1 a (ha'.imp (congrArg Fin.val) (congrArg Fin.val)),
             h1d p.2 b (hb'.imp (congrArg Fin.val) (congrArg Fin.val))⟩
    have hrew : (a0 * b0) • g (gridPt N hN i0, gridPt N hN j0) +
        (a0 * b1) • g (gridPt N hN i0, gridPt N hN j1) +
        (a1 * b0) • g (gridPt N hN i1, gridPt N hN j0) +
        (a1 * b1) • g (gridPt N hN i1, gridPt N hN j1) - g p =
        (a0 * b0) • (g (gridPt N hN i0, gridPt N hN j0) - g p) +
        (a0 * b1) • (g (gridPt N hN i0, gridPt N hN j1) - g p) +
        (a1 * b0) • (g (gridPt N hN i1, gridPt N hN j0) - g p) +
        (a1 * b1) • (g (gridPt N hN i1, gridPt N hN j1) - g p) := by
      have hgp : (a0 * b0 + a0 * b1 + a1 * b0 + a1 * b1) • g p = g p := by rw [hsum1, one_smul]
      conv_lhs => rw [← hgp]
      simp only [smul_sub, add_smul]; abel
    rw [hrew]
    have hnn00 : 0 ≤ a0 * b0 := mul_nonneg (hat1D_nonneg _ _ _) (hat1D_nonneg _ _ _)
    have hnn01 : 0 ≤ a0 * b1 := mul_nonneg (hat1D_nonneg _ _ _) (hat1D_nonneg _ _ _)
    have hnn10 : 0 ≤ a1 * b0 := mul_nonneg (hat1D_nonneg _ _ _) (hat1D_nonneg _ _ _)
    have hnn11 : 0 ≤ a1 * b1 := mul_nonneg (hat1D_nonneg _ _ _) (hat1D_nonneg _ _ _)
    let d00 := g (gridPt N hN i0, gridPt N hN j0) - g p; let d01 := g (gridPt N hN i0, gridPt N hN j1) - g p
    let d10 := g (gridPt N hN i1, gridPt N hN j0) - g p; let d11 := g (gridPt N hN i1, gridPt N hN j1) - g p
    have htri : ‖(a0 * b0) • d00 + (a0 * b1) • d01 + (a1 * b0) • d10 + (a1 * b1) • d11‖ ≤
        (a0 * b0) * ‖d00‖ + (a0 * b1) * ‖d01‖ + (a1 * b0) * ‖d10‖ + (a1 * b1) * ‖d11‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
        rw [norm_smul, Real.norm_of_nonneg (by assumption)]
    let M := max (max ‖d00‖ ‖d01‖) (max ‖d10‖ ‖d11‖)
    have hm : M < ε := max_lt (max_lt (hdist_pt i0 j0 (Or.inl rfl) (Or.inl rfl))
      (hdist_pt i0 j1 (Or.inl rfl) (Or.inr rfl)))
      (max_lt (hdist_pt i1 j0 (Or.inr rfl) (Or.inl rfl)) (hdist_pt i1 j1 (Or.inr rfl) (Or.inr rfl)))
    have hleM : (a0 * b0) * ‖d00‖ + (a0 * b1) * ‖d01‖ + (a1 * b0) * ‖d10‖ + (a1 * b1) * ‖d11‖ ≤
        (a0 * b0 + a0 * b1 + a1 * b0 + a1 * b1) * M := by
      have c1 : ‖d00‖ ≤ M := (le_max_left _ _).trans (le_max_left _ _); have c2 : ‖d01‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have c3 : ‖d10‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _); have c4 : ‖d11‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      nlinarith
    exact (htri.trans hleM).trans_lt (by rw [hsum1, one_mul]; exact hm)
  · have hcell (ij : Fin N × Fin N) :
        ∃ w : E5G, w ≠ 0 ∧ ∀ p : unitInterval × unitInterval,
          gridCell N hN p.1 = ij.1 → gridCell N hN p.2 = ij.2 →
          ⟪w, gridBilinear N hN g p⟫ = ⟪w, g (gridPt N hN ⟨ij.1.val, by omega⟩, gridPt N hN ⟨ij.2.val, by omega⟩)⟫ := by
      let i0 : Fin (N + 1) := ⟨ij.1.val, by omega⟩; let i1 : Fin (N + 1) := ⟨ij.1.val + 1, by omega⟩
      let j0 : Fin (N + 1) := ⟨ij.2.val, by omega⟩; let j1 : Fin (N + 1) := ⟨ij.2.val + 1, by omega⟩
      let v00 := g (gridPt N hN i0, gridPt N hN j0); let v01 := g (gridPt N hN i0, gridPt N hN j1)
      let v10 := g (gridPt N hN i1, gridPt N hN j0); let v11 := g (gridPt N hN i1, gridPt N hN j1)
      obtain ⟨w, hw0, hw1, hw2, hw3⟩ := exists_nonzero_orth_of_three (v01 - v00) (v10 - v00) (v11 - v00)
      have hv01 : ⟪w, v01⟫ = ⟪w, v00⟫ := by rw [inner_sub_right] at hw1; linarith
      have hv10 : ⟪w, v10⟫ = ⟪w, v00⟫ := by rw [inner_sub_right] at hw2; linarith
      have hv11 : ⟪w, v11⟫ = ⟪w, v00⟫ := by rw [inner_sub_right] at hw3; linarith
      refine ⟨w, hw0, fun p hp1 hp2 => ?_⟩
      rw [gridBilinear_cell_eq N hN g p]
      have ha : hat1D N i0 p.1 + hat1D N i1 p.1 = 1 := by simpa only [i0, i1, ← hp1] using hat1D_pair_sum N hN p.1
      have hb : hat1D N j0 p.2 + hat1D N j1 p.2 = 1 := by simpa only [j0, j1, ← hp2] using hat1D_pair_sum N hN p.2
      simp only [hp1, hp2, inner_add_right, inner_smul_right]
      change (hat1D N i0 p.1 * hat1D N j0 p.2) * ⟪w, v00⟫ + (hat1D N i0 p.1 * hat1D N j1 p.2) * ⟪w, v01⟫ +
        (hat1D N i1 p.1 * hat1D N j0 p.2) * ⟪w, v10⟫ + (hat1D N i1 p.1 * hat1D N j1 p.2) * ⟪w, v11⟫ = ⟪w, v00⟫
      rw [hv01, hv10, hv11]
      have hsum1 : hat1D N i0 p.1 * hat1D N j0 p.2 + hat1D N i0 p.1 * hat1D N j1 p.2 +
          hat1D N i1 p.1 * hat1D N j0 p.2 + hat1D N i1 p.1 * hat1D N j1 p.2 = 1 := by nlinarith
      linear_combination ⟪w, v00⟫ * hsum1
    choose W hW0 hWeq using hcell
    let C (ij : Fin N × Fin N) : ℝ :=
      ⟪W ij, g (gridPt N hN ⟨ij.1.val, by omega⟩, gridPt N hN ⟨ij.2.val, by omega⟩)⟫
    have hdense_fin : ∀ s : Finset (Fin N × Fin N),
        IsOpen (⋂ ij ∈ s, {y : E5G | ⟪W ij, y⟫ ≠ C ij}) ∧
        Dense (⋂ ij ∈ s, {y : E5G | ⟪W ij, y⟫ ≠ C ij}) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [isOpen_univ, dense_univ]
      | insert a s ha ih =>
        rw [Finset.set_biInter_insert]
        obtain ⟨ho, hd⟩ := dense_open_ne_inner (W a) (hW0 a) (C a)
        exact ⟨ho.inter ih.1, hd.inter_of_isOpen_left ih.2 ho⟩
    obtain ⟨_, hdense⟩ := hdense_fin Finset.univ
    obtain ⟨q₀, hqB, hqI⟩ := hdense.inter_open_nonempty (Metric.ball y0 δ) Metric.isOpen_ball
      ⟨y0, Metric.mem_ball_self hδ⟩
    refine ⟨q₀, hqB, ?_⟩
    rintro ⟨p, hp⟩
    have hne : ⟪W (gridCell N hN p.1, gridCell N hN p.2), q₀⟫ ≠ C (gridCell N hN p.1, gridCell N hN p.2) := by
      have := mem_iInter₂.1 hqI (gridCell N hN p.1, gridCell N hN p.2) (Finset.mem_univ _)
      exact this
    exact hne (by rw [← hp]; exact hWeq (gridCell N hN p.1, gridCell N hN p.2) p rfl rfl)

end Poincare4D.H2N
