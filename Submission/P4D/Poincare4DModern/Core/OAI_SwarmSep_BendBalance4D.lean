import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Balanced Smooth Asymmetric Contraction (`OAI_SwarmSep_AsymBalance4D`)

Upgrades `asymmetricContractSurfaceStageA` (`BKKPR17_18AsymContract4D`) to prove exact algebraic
balance (`discSelfInterSignSum orient C.disc = 0`), transversality, finiteness, and triple-freeness
whenever the input `A`-caps `C_A j` are pairwise disjoint, transverse, finite, and triple-free!

## Architecture
1. **`exists_pairwise_disjoint_open_nhds_of_compact`**: Metric-space separation of finitely many
   pairwise disjoint compact sets via `Metric.infDist`, plus `mobiusNeg2D` / `mobiusPos2D` collar
   norm bounds and 4-block double-point cancellation.
2. **`torusBendCap4D_exact`**: Collar-injective upgrade of `torusBendCap4D` using
   `glueSmooth4DAlongSeamWithInner_injOn` and sign-separated open channels `0 < sgn * (torusThickInvPhi) 1`.
3. **`contractPuncturedTorusA_balanced`**: Contracts a single handle using `C_A.exists_collar_inj_half` +
   `disc_parallelOffset_signs_tripleFree` + `thinNormal` + `torusBendCap4D_exact` +
   `radZoom (a := 42)` + `glueCapsIntoPuncturedBase4D_exact`, decomposing every double point into
   the exact 4-block `(D0, D0), (D1, D1), (D0, D1), (D1, D0)` cancellation `(+s)+(+s)+(-s)+(-s) = 0`.
4. **`asymmetricContractSurfaceStageA_balanced`** & **`asymmetricContractSurfaceStageB_balanced`**:
   Glues the `g` pairwise-disjoint balanced handle contractions into `S.baseMap` via
   `glueCapsIntoPuncturedBase4D_exact`, yielding a balanced, transverse, finite, triple-free
   `SmoothCap4D b` fixing an outer collar of `S.baseMap`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 1 — Compact Separation, Möbius Collar Bounds & 4-Block Cancellation -/

section CompactSeparationAndHelpers

/-- Separate finitely many pairwise disjoint compact sets `K j ⊆ U` (`U` open) in a metric space
by pairwise disjoint open neighborhoods `V j ⊆ U`. -/
lemma exists_pairwise_disjoint_open_nhds_of_compact
    {M : Type} [MetricSpace M] {g : ℕ} (K : Fin g → Set M) (U : Set M)
    (hU : IsOpen U) (hK_cpt : ∀ j, IsCompact (K j)) (hK_sub : ∀ j, K j ⊆ U)
    (hK_pw : Pairwise fun j l => Disjoint (K j) (K l)) :
    ∃ V : Fin g → Set M, (∀ j, IsOpen (V j)) ∧ (∀ j, K j ⊆ V j) ∧ (∀ j, V j ⊆ U) ∧
      Pairwise fun j l => Disjoint (V j) (V l) := by
  classical
  let K_rest : Fin g → Set M := fun j => ⋃ (l : Fin g) (_ : l ≠ j), K l
  have hKrest_cl : ∀ j, IsClosed (K_rest j) := fun j =>
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => (hK_cpt l).isClosed
  let V : Fin g → Set M := fun j =>
    if (K j).Nonempty then
      if (K_rest j).Nonempty then
        U ∩ {x : M | Metric.infDist x (K j) < Metric.infDist x (K_rest j)}
      else U
    else ∅
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [V]; split_ifs
    · exact hU.inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · exact hU
    · exact isOpen_empty
  · intro j x hx
    have hne_j : (K j).Nonempty := ⟨x, hx⟩
    dsimp only [V]; rw [ite_eq_left hne_j]; split_ifs with hne
    · refine ⟨hK_sub j hx, ?_⟩
      change Metric.infDist x (K j) < Metric.infDist x (K_rest j)
      rw [Metric.infDist_zero_of_mem hx]
      refine ((hKrest_cl j).notMem_iff_infDist_pos hne).mp ?_
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨l, hlj, hxl⟩
      exact Set.disjoint_left.mp (hK_pw hlj) hxl hx
    · exact hK_sub j hx
  · intro j; dsimp only [V]; split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
    · exact empty_subset U
  · intro j l hjl
    rw [Set.disjoint_left]; intro x hxj hxl
    by_cases hKj : (K j).Nonempty
    · by_cases hKl : (K l).Nonempty
      · have hne_j : (K_rest j).Nonempty := hKl.mono (subset_iUnion₂_of_subset l hjl.symm Subset.rfl)
        have hne_l : (K_rest l).Nonempty := hKj.mono (subset_iUnion₂_of_subset j hjl Subset.rfl)
        have hj' : Metric.infDist x (K j) < Metric.infDist x (K_rest j) := by
          dsimp only [V] at hxj; rw [ite_eq_left hKj, ite_eq_left hne_j] at hxj; exact hxj.2
        have hl' : Metric.infDist x (K l) < Metric.infDist x (K_rest l) := by
          dsimp only [V] at hxl; rw [ite_eq_left hKl, ite_eq_left hne_l] at hxl; exact hxl.2
        have h1 : Metric.infDist x (K_rest j) ≤ Metric.infDist x (K l) :=
          Metric.infDist_le_infDist_of_subset (subset_iUnion₂_of_subset l hjl.symm Subset.rfl) hKl
        have h2 : Metric.infDist x (K_rest l) ≤ Metric.infDist x (K j) :=
          Metric.infDist_le_infDist_of_subset (subset_iUnion₂_of_subset j hjl Subset.rfl) hKj
        linarith
      · dsimp only [V] at hxl; rw [ite_eq_right hKl] at hxl; exact hxl
    · dsimp only [V] at hxj; rw [ite_eq_right hKj] at hxj; exact hxj

/-- Collar norm bound for `mobiusNeg2D`: `19/20 ≤ ‖u‖ ≤ 1 → 1/3 < ‖mobiusNeg2D u‖`. -/
lemma mobiusNeg2D_norm_gt_third_of_ge {u : Euc2} (hlo : 19 / 20 ≤ ‖u‖) (hhi : ‖u‖ ≤ 1) :
    1 / 3 < ‖mobiusNeg2D u‖ := by
  have hsq := mobiusNeg2D_norm_sq (by linarith : ‖u‖ < 3 / 2)
  have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hhi
  have hd : 1 ≤ (u 0 + 2) ^ 2 + u 1 ^ 2 := by nlinarith [(abs_le.mp hu0).1, sq_nonneg (u 1)]
  have hu2 : (19 / 20 : ℝ) ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 := by
    rw [← euc2_norm_sq_expand]; nlinarith
  have h1 : (1 / 3 : ℝ) ^ 2 < ‖mobiusNeg2D u‖ ^ 2 := by
    rw [hsq, lt_div_iff₀ (by linarith : (0 : ℝ) < (u 0 + 2) ^ 2 + u 1 ^ 2)]
    nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2]
  nlinarith [norm_nonneg (mobiusNeg2D u)]

/-- Collar norm bound for `mobiusPos2D`: `19/20 ≤ ‖u‖ ≤ 1 → 1/3 < ‖mobiusPos2D u‖`. -/
lemma mobiusPos2D_norm_gt_third_of_ge {u : Euc2} (hlo : 19 / 20 ≤ ‖u‖) (hhi : ‖u‖ ≤ 1) :
    1 / 3 < ‖mobiusPos2D u‖ := by
  have hsq := mobiusPos2D_norm_sq (by linarith : ‖u‖ < 5 / 4)
  have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hhi
  have hd : 1 ≤ (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := by nlinarith [(abs_le.mp hu0).2, sq_nonneg (u 1)]
  have hu2 : (19 / 20 : ℝ) ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 := by
    rw [← euc2_norm_sq_expand]; nlinarith
  have h1 : (1 / 3 : ℝ) ^ 2 < ‖mobiusPos2D u‖ ^ 2 := by
    rw [hsq, lt_div_iff₀ (by linarith : (0 : ℝ) < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2)]
    nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2]
  nlinarith [norm_nonneg (mobiusPos2D u)]

/-- Local germ identity of `discCoreMap4D` under `SmoothCap4D.reparamDiscAuto` on `ClosedD2`. -/
lemma discCoreMap4D_reparamDiscAuto_ev
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (ψ : DiscAuto2D)
    {u : Euc2} (hu : ‖u‖ ≤ 1) :
    discCoreMap4D (C.reparamDiscAuto ψ).disc =ᶠ[𝓝 u] discCoreMap4D C.disc ∘ ψ.toFun := by
  have hmem : {x : Euc2 | ‖x‖ < 21 / 20} ∈ 𝓝 u :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖u‖ < 21 / 20 by linarith)
  filter_upwards [hmem] with x hx
  change C.disc.extMap (ψ.lift4DGlob (euc2ProdToEuc4 (x, 0))) = C.disc.extMap (euc2ProdToEuc4 (ψ.toFun x, 0))
  rw [ψ.lift4DGlob_eq_on_disc (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact le_of_lt hx),
    euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Exact 4-block cancellation: if `e : (Fin 2 × Fin 2) × S₀ ≃ orderedDPSet4D core` sends each
`(k₁, k₂, p)` to a point with sign `(if k₁ = k₂ then 1 else -1) * s p`, then the total ordered
double-point sign sum is `0` (and hence `selfInterSignSum4D = 0`). -/
lemma orderedDP_sum_zero_of_four_blocks
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {core : Euc2 → M}
    {S₀ : Type*} [Fintype S₀]
    (hfin : (orderedDPSet4D core).Finite)
    (e : (Fin 2 × Fin 2) × S₀ ≃ orderedDPSet4D core)
    (s : S₀ → ℤ)
    (hsgn : ∀ (k₁ k₂ : Fin 2) (p : S₀),
      manifoldTransverseSign4D orient core core (e ((k₁, k₂), p)).1.1 (e ((k₁, k₂), p)).1.2 =
        (if k₁ = k₂ then (1 : ℤ) else -1) * s p) :
    ∑ q ∈ hfin.toFinset, manifoldTransverseSign4D orient core core q.1 q.2 = 0 := by
  classical
  let _ : Fintype (orderedDPSet4D core) := hfin.fintype
  have hsum_eq : ∑ q ∈ hfin.toFinset, manifoldTransverseSign4D orient core core q.1 q.2 =
      ∑ q : orderedDPSet4D core, manifoldTransverseSign4D orient core core q.1.1 q.1.2 := by
    rw [← Finset.sum_coe_sort hfin.toFinset]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x => hfin.mem_toFinset) (fun _ => by simp)
      (fun _ _ => rfl)
  rw [hsum_eq, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ p : S₀,
      ∑ k : Fin 2 × Fin 2, manifoldTransverseSign4D orient core core (e (k, p)).1.1 (e (k, p)).1.2 = 0 := by
    intro p
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hsgn 0 0 p, hsgn 0 1 p, hsgn 1 0 p, hsgn 1 1 p]
    simp only [↓reduceIte, Fin.reduceEq]
    ring
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ => hinner p

/-- Ordered double-point sum equals `0` implies `discSelfInterSignSum = 0`. -/
lemma discSelfInterSignSum_eq_zero_of_sum_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hfin : (orderedDPSet4D (discCoreMap4D D)).Finite)
    (hsum : ∑ q ∈ hfin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) q.1 q.2 = 0) :
    discSelfInterSignSum orient D = 0 := by
  change selfInterSignSum4D orient D.extMap = 0
  unfold selfInterSignSum4D
  have hfin' : (orderedDPSet4D (fun x => D.extMap (euc2ProdToEuc4 (x, 0)))).Finite := hfin
  rw [dite_eq_left hfin']
  have hsum' : ∑ p ∈ hfin'.toFinset,
      manifoldTransverseSign4D orient (fun x => D.extMap (euc2ProdToEuc4 (x, 0)))
        (fun x => D.extMap (euc2ProdToEuc4 (x, 0))) p.1 p.2 = 0 := hsum
  rw [hsum']; norm_num

/-- Helper: `SmoothCap4D.thinNormal` preserves collar injectivity on `{1/2 ≤ ‖p.1‖}`. -/
lemma SmoothCap4D.thinNormal_collar_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hcol : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = C.disc.framing q → p = q) :
    ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing p = (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing q →
      p = q := by
  intro p q hp hEq
  let s₁ : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc2)‖
  let s₂ : ℝ := thinNormalScale ρ r₀ ‖(q.1 : Euc2)‖
  have hs₁0 : 0 < s₁ := lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
  have hs₁1 : s₁ ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  have hs₂0 : 0 < s₂ := lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
  have hs₂1 : s₂ ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let p' : StandardHandle := (p.1, ⟨s₁ • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  let q' : StandardHandle := (q.1, ⟨s₂ • q.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs₂0]
    nlinarith [mem_closedBall_zero_iff.mp q.2.2]⟩)
  have hpair : p' = q' := hcol p' q' hp hEq
  have hu : p.1 = q.1 := (Prod.mk.inj hpair).1
  have hv_sc : s₁ • p.2.1 = s₂ • q.2.1 := congrArg Subtype.val (Prod.mk.inj hpair).2
  have hsEq : s₁ = s₂ := by dsimp only [s₁, s₂]; rw [hu]
  rw [← hsEq] at hv_sc
  have hv : p.2.1 = q.2.1 := smul_right_injective Euc2 hs₁0.ne' hv_sc
  exact Prod.ext hu (Subtype.ext hv)

end CompactSeparationAndHelpers

/-! ## Section 2 — Sign-Separated Collar-Injective Bent Cap (`torusBendCap4D_exact`) -/

section TorusBendCapExact

/-- Sign `±1` indexed by `pos : Bool` (`true ↦ 1`, `false ↦ -1`). -/
def bendSgn (pos : Bool) : ℝ := if pos then 1 else -1

/-- Boundary of `bendSubCap4D C_A pos`, avoiding dependent `if`-casts. -/
def bendSubCap4D_bdy {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) : Bool → FramedDiskBoundary M K
  | true => (b.subDiscW0 (α := -(1 / 2)) (ρ := bendRho) bendRho_pos
      (by rw [abs_neg, abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth])).flipV0
  | false => b.subDiscW0 (α := 1 / 2) (ρ := bendRho) bendRho_pos
      (by rw [abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth])

/-- Explicit `w₀`-shifted parallel sub-cap for `pos : Bool` (`true ↦ +1`, `false ↦ -1`). -/
def bendSubCap4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C_A : SmoothCap4D b) : (pos : Bool) → SmoothCap4D (bendSubCap4D_bdy b pos)
  | true => (C_A.subCapW0 (α := -(1 / 2)) (ρ := bendRho) bendRho_pos
      (by rw [abs_neg, abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth])).flipV0
  | false => C_A.subCapW0 (α := 1 / 2) (ρ := bendRho) bendRho_pos
      (by rw [abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth])

/-- Helper: explicit framing formula for `bendSubCap4D C_A pos`. -/
private lemma bendSubCap4D_framing_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C_A : SmoothCap4D b) (pos : Bool) (p : StandardHandle) :
    ∃ v : ClosedD2,
      (bendSubCap4D C_A pos).disc.framing p = C_A.disc.framing (p.1, v) ∧
      v.1 0 = -(bendSgn pos * (1 / 2)) - bendSgn pos * (bendRho * p.2.1 0) ∧
      v.1 1 = bendRho * p.2.1 1 ∧
      bendSgn pos * v.1 0 ≤ -(3 / 8 : ℝ) := by
  have h1 : |p.2.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hbr := bendRho_pos
  have hbr8 := bendRho_le_eighth
  cases pos
  · let v : ClosedD2 := ⟨WithLp.toLp 2 ![(1 / 2) + bendRho * p.2.1 0, bendRho * p.2.1 1], by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![(1 / 2) + bendRho * p.2.1 0, bendRho * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![1 / 2, 0] + bendRho • p.2.1 := by
        ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2) + bendRho • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ + ‖bendRho • p.2.1‖ := norm_add_le _ _
        _ = 1 / 2 + bendRho * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ = 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![1 / 2, 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                rw [euc2_norm_sq_expand]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![1 / 2, 0] : Euc2)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hbr]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · change C_A.disc.framing (p.1, _) = C_A.disc.framing (p.1, v)
      congr 1
    · simp [v, bendSgn]
    · simp [v]
    · simp only [v, bendSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Matrix.cons_val_zero]
      nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  · let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(1 / 2) + bendRho * (-p.2.1 0), bendRho * p.2.1 1], by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![-(1 / 2) + bendRho * (-p.2.1 0), bendRho * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![-(1 / 2), 0] + bendRho • flipV0_2D p.2.1 := by
        ext i; fin_cases i <;> simp [flipV0_2D]
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2) + bendRho • flipV0_2D p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ + ‖bendRho • flipV0_2D p.2.1‖ := norm_add_le _ _
        _ = 1 / 2 + bendRho * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ = 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                rw [euc2_norm_sq_expand]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hbr, norm_flipV0_2D]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · change C_A.disc.framing (p.1, _) = C_A.disc.framing (p.1, v)
      congr 1
    · simp [v, bendSgn]; ring
    · simp [v]
    · simp only [v, bendSgn, ↓reduceIte, one_mul, Matrix.cons_val_zero]
      nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]

/-- Collar injectivity and opposite-sign disjointness of `bendSubCap4D C_A pos`. -/
private lemma bendSubCap4D_collar_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C_A : SmoothCap4D b)
    (hCA_collar : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      C_A.disc.framing p = C_A.disc.framing q → p = q)
    (pos : Bool) :
    (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      (bendSubCap4D C_A pos).disc.framing p = (bendSubCap4D C_A pos).disc.framing q → p = q) ∧
    Disjoint ((bendSubCap4D C_A pos).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖})
      (Set.range (bendSubCap4D C_A (!pos)).disc.framing) := by
  constructor
  · intro p q hp hEq
    obtain ⟨vp, hvp_eq, hvp0, hvp1, _⟩ := bendSubCap4D_framing_eq C_A pos p
    obtain ⟨vq, hvq_eq, hvq0, hvq1, _⟩ := bendSubCap4D_framing_eq C_A pos q
    rw [hvp_eq, hvq_eq] at hEq
    have hpair := hCA_collar (p.1, vp) (q.1, vq) hp hEq
    have hu : p.1 = q.1 := (Prod.mk.inj hpair).1
    have hv : vp = vq := (Prod.mk.inj hpair).2
    have h0 : p.2.1 0 = q.2.1 0 := by
      have heq0 := congrArg (fun w : ClosedD2 => w.1 0) hv
      rw [hvp0, hvq0] at heq0
      have hmul : bendRho * p.2.1 0 = bendRho * q.2.1 0 := by
        cases pos <;> simp only [bendSgn, ↓reduceIte, Bool.false_eq_true] at heq0 <;> linarith
      exact mul_left_cancel₀ bendRho_pos.ne' hmul
    have h1 : p.2.1 1 = q.2.1 1 := by
      have heq1 := congrArg (fun w : ClosedD2 => w.1 1) hv
      rw [hvp1, hvq1] at heq1
      exact mul_left_cancel₀ bendRho_pos.ne' heq1
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    obtain ⟨vp, hvp_eq, _, _, hvp_le⟩ := bendSubCap4D_framing_eq C_A pos p
    obtain ⟨vq, hvq_eq, _, _, hvq_le⟩ := bendSubCap4D_framing_eq C_A (!pos) q
    rw [hvp_eq, hvq_eq] at hq
    have hpair := hCA_collar (p.1, vp) (q.1, vq) hp hq.symm
    have h0 : vp.1 0 = vq.1 0 := congrArg (fun w : ClosedD2 => w.1 0) (Prod.mk.inj hpair).2
    rw [h0] at hvp_le
    cases pos <;> simp only [bendSgn, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvp_le hvq_le <;> linarith

set_option maxHeartbeats 1200000 in
/-- **Exact Collar-Injective & Sign-Separated Smoothly Bent `basisA` Cap (`torusBendCap4D_exact`)**:
Upgrades `torusBendCap4D` using `glueSmooth4DAlongSeamWithInner_injOn` and sign-separated open
channels `0 < bendSgn pos * (torusThickInvPhi) 1` when `C_A` is collar-injective on `{1/2 ≤ ‖u‖}`. -/
theorem torusBendCap4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_collar : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      C_A.disc.framing p = C_A.disc.framing q → p = q)
    (pos : Bool)
    (b_out : FramedDiskBoundary M K)
    (hb_out : ∀ p : attachingRegion,
      b_out.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (bendSgn pos * (1 / 2))) p.1.2.1))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_basisA : Set.range (S.toThickened.basisA j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_out,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        V_amb ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ → D.disc.framing p = D.disc.framing q → p = q) ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | 0 < bendSgn pos * (torusThickInvPhi w) 1}))) ∪
        ((bendSubCap4D C_A pos).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1}) ∧
      D.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
        (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | 0 < bendSgn pos * (torusThickInvPhi w) 1}))) ∪
        ((bendSubCap4D C_A pos).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖})
        (Set.range (bendSubCap4D C_A (!pos)).disc.framing) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 / 3 →
        D.disc.framing p ∈ Set.range (bendSubCap4D C_A pos).disc.framing) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 3 →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x =>
          C_A.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, WithLp.toLp 2 ![-(bendSgn pos * (1 / 2)), 0]))) := by
  classical
  let sgn : ℝ := bendSgn pos
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases pos <;> simp [sgn, bendSgn]
  let D_in := bendSubCap4D C_A pos
  let D_in_opp := bendSubCap4D C_A (!pos)
  have hDin_props := bendSubCap4D_collar_props C_A hCA_collar pos
  have hDin_range : Set.range D_in.disc.framing ⊆ Set.range C_A.disc.framing := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨v, hv, _⟩ := bendSubCap4D_framing_eq C_A pos p
    exact ⟨(p.1, v), hv.symm⟩
  have hDin_open : D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, hv, _⟩ := bendSubCap4D_framing_eq C_A pos p
    exact ⟨(p.1, v), hp, hv.symm⟩
  have hαρ_pos : |-(1 / 2 : ℝ)| + bendRho ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth]
  have hαρ_neg : |(1 / 2 : ℝ)| + bendRho ≤ 1 := by
    rw [abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth]
  have hb_in_eq : ∀ p : attachingRegion,
      D_in.disc.framing p.1 = (S.toThickened.basisA j).map
        (if pos then subDiscW0AttachingCoord (α := -(1 / 2)) (ρ := bendRho) bendRho_pos hαρ_pos (flipV0Attaching p)
         else subDiscW0AttachingCoord (α := 1 / 2) (ρ := bendRho) bendRho_pos hαρ_neg p) := fun p => by
    cases pos
    · exact (C_A.subCapW0 (α := 1 / 2) (ρ := bendRho) bendRho_pos hαρ_neg).disc.agrees_boundary p
    · exact ((C_A.subCapW0 (α := -(1 / 2)) (ρ := bendRho) bendRho_pos hαρ_pos).flipV0).disc.agrees_boundary p
  -- Step 1: Sign-separated open seam neighborhood `V_sep ⊆ V_amb` avoiding `K_inner_CA` and `K_opp`!
  let W_phi_sgn : Set Euc4 :=
    W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 1 / 4 ∧ 0 < sgn * (torusThickInvPhi w) 1})
  have hWphi_open : IsOpen W_phi_sgn := by
    have hcont0 : ContinuousOn (fun w : Euc4 => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hcont1 : ContinuousOn (fun w : Euc4 => sgn * (torusThickInvPhi w) 1) torusThickOpenDom :=
      continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)
    have h1 := hcont0.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (1 / 4 : ℝ)))
    have h2 := hcont1.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ)))
    have h12 : torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 1 / 4 ∧ 0 < sgn * (torusThickInvPhi w) 1} =
        (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 1 / 4}) ∩
        (torusThickOpenDom ∩ {w : Euc4 | 0 < sgn * (torusThickInvPhi w) 1}) := by
      ext w; simp [and_assoc]; tauto
    change IsOpen (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 1 / 4 ∧ 0 < sgn * (torusThickInvPhi w) 1}))
    rw [h12]; exact hWtor_open.inter (h1.inter h2)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_inner_CA : Set M := C_A.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 5 / 8}
  let K_opp : Set M := Set.range D_in_opp.disc.framing
  have hKinner_cl : IsClosed K_inner_CA :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      C_A.disc.framing.continuous).isClosed
  have hKopp_cl : IsClosed K_opp := (isCompact_range D_in_opp.disc.framing.continuous).isClosed
  let V_sep : Set M := (V_amb ∩ (S.torusMap j '' W_phi_sgn)) ∩ K_inner_CAᶜ ∩ K_oppᶜ
  have hVsep_open : IsOpen V_sep :=
    ((hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWphi_open
      (inter_subset_left.trans hW_sub_dom))).inter hKinner_cl.isOpen_compl).inter hKopp_cl.isOpen_compl
  -- Verify `torusBasisAMap q ∈ W_phi_sgn` whenever `sgn * q.1.2.1 0 ≤ -3/8`:
  have hbasisA_in_Wphi : ∀ q : attachingRegion, sgn * (q.1.2 : Euc2) 0 ≤ -(3 / 8 : ℝ) →
      torusBasisAMap q ∈ W_phi_sgn := fun q hq0 => by
    have hθ : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith [norm_nonneg torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have ha : |(1 / 8 : ℝ) * (q.1.2 : Euc2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h0 : |(q.1.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith
    have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) := by
      have hb := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc2) 0)
      have hsq : ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0)]
      linarith
    have hφ_dist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      nlinarith only [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0), hcos]
    have hmem_tor : torusBasisAMap q ∈ modelPuncturedTorus4D :=
      ⟨((⟨q.1.1.1, q.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hinv := (torusThickInv_leftInverse hθ hφ hv).2.1
    refine ⟨htor_sub_W hmem_tor, modelPuncturedTorus4D_subset_openDom hmem_tor, ?_, ?_⟩
    · change (torusThickInvPhi (torusThickMap q.1.1.1 _ _)) 0 < 1 / 4
      rw [hinv]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
      linarith
    · change 0 < sgn * (torusThickInvPhi (torusThickMap q.1.1.1 _ _)) 1
      rw [hinv]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, add_zero]
      have hpos_angle : 0 < -(sgn * ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0)) := by nlinarith
      have hlt_pi : -(sgn * ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0)) < Real.pi := by
        have hpi := Real.two_le_pi
        have hab := abs_le.mp ha
        rcases hsgn with h | h <;> rw [h] <;> linarith
      have hsin_pos : 0 < Real.sin (-(sgn * ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0))) :=
        Real.sin_pos_of_pos_of_lt_pi hpos_angle hlt_pi
      rcases hsgn with h | h <;> rw [h] at hsin_pos ⊢
      · simpa using hsin_pos
      · simp only [neg_mul, one_mul, neg_neg] at hsin_pos ⊢; exact hsin_pos
  -- Step 2: Outer collar `F_out := S.torusMap j ∘ torusBendNeck4D sgn ∘ radShiftHalf4D` on `{1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1}`.
  let F_out : Euc4 → M := fun z => S.torusMap j (torusBendNeck4D sgn (radShiftHalf4D z))
  let U_out : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} ∩
      radShiftHalf4D ⁻¹' (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j))
  have hUout_open : IsOpen U_out := by
    have h1 : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have h2 : IsOpen (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j)) :=
      ((contDiffOn_torusBendNeck4D sgn).continuousOn.mono inter_subset_left).isOpen_inter_preimage
        isOpen_torusBendImmDom (S.isOpen_torusOpenDom j)
    exact contDiffOn_radShiftHalf4D.continuousOn.isOpen_inter_preimage h1 h2
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z hz => by
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hv : (euc4ToEuc2Prod (radShiftHalf4D z)).2 = (euc4ToEuc2Prod z).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hann : radShiftHalf4D z ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      ⟨by rw [radShiftHalf4D_norm hgt]; linarith [hz.1],
       by rw [radShiftHalf4D_norm hgt]; linarith [hz.2.1], by rw [hv]; exact hz.2.2⟩
    exact ⟨hgt, torusBendAnnulus_subset_immDom hann,
      S.torus_subset_dom j (torusBendNeck4D_mem_torus hsgn hann.1 hann.2.1 hann.2.2)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (torusBendNeck4D sgn ∘ radShiftHalf4D) U_out :=
      ((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).comp
        (contDiffOn_radShiftHalf4D.mono inter_subset_left) fun z hz => hz.2.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun z hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hopen1 : IsOpen {x : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod x).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have hd1 : DifferentiableAt ℝ radShiftHalf4D z :=
      (contDiffOn_radShiftHalf4D.contDiffAt (hopen1.mem_nhds hz.1)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (torusBendNeck4D sgn) (radShiftHalf4D z) :=
      (((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).contDiffAt
        (isOpen_torusBendImmDom.mem_nhds hz.2.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (torusBendNeck4D sgn (radShiftHalf4D z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (torusBendNeck4D sgn (radShiftHalf4D z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusBendNeck4D sgn) ∘ radShiftHalf4D) z)
    rw [fderiv_comp z (hd3.comp _ hd2) hd1, fderiv_comp (radShiftHalf4D z) hd3 hd2]
    exact ((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusBendNeck4D_bijective_fderiv hsgn hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp
      (radShiftHalf4D_bijective_fderiv hz.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 : 1 / 2 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
    have h2 : 1 / 2 < ‖(euc4ToEuc2Prod z₂).1‖ := by linarith [hz₂.1]
    have hv1 : (euc4ToEuc2Prod (radShiftHalf4D z₁)).2 = (euc4ToEuc2Prod z₁).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv2 : (euc4ToEuc2Prod (radShiftHalf4D z₂)).2 = (euc4ToEuc2Prod z₂).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hann1 : radShiftHalf4D z₁ ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      ⟨by rw [radShiftHalf4D_norm h1]; linarith [hz₁.1], by rw [radShiftHalf4D_norm h1]; linarith [hz₁.2.1],
        by rw [hv1]; exact hz₁.2.2⟩
    have hann2 : radShiftHalf4D z₂ ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      ⟨by rw [radShiftHalf4D_norm h2]; linarith [hz₂.1], by rw [radShiftHalf4D_norm h2]; linarith [hz₂.2.1],
        by rw [hv2]; exact hz₂.2.2⟩
    have htor := S.injOn_torus j
      (torusBendNeck4D_mem_torus hsgn hann1.1 hann1.2.1 hann1.2.2)
      (torusBendNeck4D_mem_torus hsgn hann2.1 hann2.2.1 hann2.2.2) hEq
    have hrad := torusBendNeck4D_injOn hsgn hann1 hann2 htor
    have := congrArg radShiftHalfInv4D hrad
    rwa [radShiftHalf4D_leftInv h1, radShiftHalf4D_leftInv h2] at this
  -- Every point on `F_out '' {1 ≤ ‖w.1‖ ≤ 3/2, ‖w.2‖ ≤ 1}` has `0 < sgn * (torusThickInvPhi) 1`!
  have hFout_phi_sgn : ∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      F_out w ∈ S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {y : Euc4 | 0 < sgn * (torusThickInvPhi y) 1})) := by
    intro w hw1 hw2 hwv
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod w).1‖ := by linarith
    have hrv : (euc4ToEuc2Prod (radShiftHalf4D w)).2 = (euc4ToEuc2Prod w).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htor := torusBendNeck4D_mem_torus hsgn (by rw [radShiftHalf4D_norm hgt]; linarith)
      (by rw [radShiftHalf4D_norm hgt]; linarith) (by rw [hrv]; exact hwv)
    refine ⟨torusBendNeck4D sgn (radShiftHalf4D w), ⟨htor_sub_W htor, modelPuncturedTorus4D_subset_openDom htor, ?_⟩, rfl⟩
    by_cases hlt : ‖(euc4ToEuc2Prod w).1‖ < 3 / 2
    · obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn
        (by rw [radShiftHalf4D_norm hgt]; linarith) (by rw [radShiftHalf4D_norm hgt]; linarith)
        (by rw [hrv]; exact hwv)
      change 0 < sgn * (torusThickInvPhi (torusBendNeck4D sgn (radShiftHalf4D w))) 1
      rw [hφ_eq]
      simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (lt_trans bendPhi0_pos hφ_gt) (by linarith)
      rcases hsgn with h | h <;> rw [h]
      · simpa using hsin_pos
      · simp [Real.sin_neg]; exact hsin_pos
    · have hw32 : ‖(euc4ToEuc2Prod w).1‖ = 3 / 2 := le_antisymm hw2 (not_lt.mp hlt)
      have hrad1 : ‖(euc4ToEuc2Prod (radShiftHalf4D w)).1‖ = 1 := by rw [radShiftHalf4D_norm hgt, hw32]; norm_num
      have houter := torusBendNeck4D_outer_seam hsgn hrad1
      have habs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
      have hrv_le : ‖(euc4ToEuc2Prod (radShiftHalf4D w)).2‖ ≤ 1 := by rw [hrv]; exact hwv
      have hinv := (torusThickInv_leftInverse hrad1 (norm_chordS1 habs) hrv_le).2.1
      change 0 < sgn * (torusThickInvPhi (torusBendNeck4D sgn (radShiftHalf4D w))) 1
      rw [houter, hinv]
      have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
      have hpos15 : 0 < Real.sqrt (1 - (sgn * (1 / 2 : ℝ)) ^ 2 / 4) := Real.sqrt_pos.mpr (by rw [hsq]; norm_num)
      change 0 < sgn * (sgn * (1 / 2 : ℝ) * Real.sqrt (1 - (sgn * (1 / 2 : ℝ)) ^ 2 / 4))
      rcases hsgn with h | h <;> rw [h] at hpos15 ⊢ <;> nlinarith
  -- Step 3: Agree along `‖u‖ = 1` with `D_in.disc.extMap`!
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_in.disc.extMap z = F_out z := fun z hu hv => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hrad : radShiftHalf4D z = euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
      unfold radShiftHalf4D; dsimp only; rw [hu]; congr 1; ext <;> [norm_num; rfl]
    have hrad_norm : ‖(euc4ToEuc2Prod (radShiftHalf4D z)).1‖ = 1 / 2 := by
      rw [radShiftHalf4D_norm (by linarith), hu]; norm_num
    have hrad_v : ‖(euc4ToEuc2Prod (radShiftHalf4D z)).2‖ ≤ 1 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have h2u : (2 : ℝ) • (euc4ToEuc2Prod (radShiftHalf4D z)).1 = (euc4ToEuc2Prod z).1 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
    have hv_eq : (euc4ToEuc2Prod (radShiftHalf4D z)).2 = (euc4ToEuc2Prod z).2 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← hpz, D_in.disc.extMap_eq, hb_in_eq p]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, S.basisA_eq j]
      dsimp only [F_out, sgn, bendSgn]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpz]; congr 1
      have hseam := torusBendNeck4D_inner_seam_neg hrad_norm hrad_v
      dsimp only at hseam; rw [hseam]; congr 1; apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext h2u.symm
      · apply Subtype.ext; ext i; fin_cases i <;> simp [subDiscW0AttachingCoord, hv_eq, p]
    · simp only [↓reduceIte, S.basisA_eq j]
      dsimp only [F_out, sgn, bendSgn]; simp only [↓reduceIte]; rw [hpz]; congr 1
      have hseam := torusBendNeck4D_inner_seam_pos hrad_norm hrad_v
      dsimp only at hseam; rw [hseam]; congr 1; apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext h2u.symm
      · apply Subtype.ext; ext i; fin_cases i <;> simp [subDiscW0AttachingCoord, flipV0Attaching, flipV0_2D, hv_eq, p]
  -- Step 4: Glue via `glueSmooth4DAlongSeamWithInner_injOn` with `K_in = {1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`!
  obtain ⟨U_in, hUin_open, hUin_sub, hUin_bij⟩ := D_in.exists_open_bij_fderiv
  let K_in : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
          simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hFin_inj : Set.InjOn D_in.disc.extMap K_in := fun z₁ hz₁ z₂ hz₂ hEq => by
    let p₁ : StandardHandle := (⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.2.1⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩)
    let p₂ : StandardHandle := (⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.2.1⟩,
      ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2.2⟩)
    have hp₁ : handleToEuc4 p₁ = z₁ := euc2ProdToEuc4_euc4ToEuc2Prod z₁
    have hp₂ : handleToEuc4 p₂ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
    rw [← hp₁, ← hp₂, D_in.disc.extMap_eq, D_in.disc.extMap_eq] at hEq
    rw [← hp₁, ← hp₂, hDin_props.1 p₁ p₂ hz₁.1 hEq]
  have hDisj : Disjoint
      (D_in.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine hCA_disj.mono ?_ ?_
    · rintro _ ⟨z, ⟨hzK, hz1⟩, rfl⟩
      let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzK.2.2⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [← hpz, D_in.disc.extMap_eq]
      exact hDin_open ⟨p, mem_ball_zero_iff.mpr hz1, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
      have hv : (euc4ToEuc2Prod (radShiftHalf4D z)).2 = (euc4ToEuc2Prod z).2 := by
        unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have htor := torusBendNeck4D_mem_torus hsgn (by rw [radShiftHalf4D_norm hgt]; linarith [hz.1])
        (by rw [radShiftHalf4D_norm hgt]; linarith [hz.2.1]) (by rw [hv]; exact hz.2.2)
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, _, htor, rfl⟩)
  have hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_sep := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← hAgree z hz.1 hz.2]
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, D_in.disc.extMap_eq]
    have hq_ex : ∃ q : attachingRegion,
        D_in.disc.framing p.1 = (S.toThickened.basisA j).map q ∧ sgn * (q.1.2 : Euc2) 0 ≤ -(3 / 8 : ℝ) := by
      rw [hb_in_eq p]
      have h1 : |p.1.2.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      cases pos
      · refine ⟨_, rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, subDiscW0AttachingCoord, sgn, bendSgn, neg_mul, one_mul, Matrix.cons_val_zero]
        nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2, bendRho_pos, bendRho_le_eighth]
      · refine ⟨_, rfl, ?_⟩
        simp only [↓reduceIte, subDiscW0AttachingCoord, flipV0Attaching, flipV0_2D, sgn, bendSgn, one_mul, Matrix.cons_val_zero]
        nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2, bendRho_pos, bendRho_le_eighth]
    obtain ⟨q, hq_eq, hq_le⟩ := hq_ex
    refine ⟨⟨⟨hVamb_basisA ⟨q, hq_eq.symm⟩, torusBasisAMap q, hbasisA_in_Wphi q hq_le,
        (S.basisA_eq j q).symm.trans hq_eq.symm⟩, ?_⟩, ?_⟩
    · rintro ⟨r, hr_le, hr_eq⟩
      exact Set.disjoint_left.mp C_A.open_disj_bdy
        ⟨r, mem_ball_zero_iff.mpr (by linarith [show ‖(r.1 : Euc2)‖ ≤ 5 / 8 from hr_le]), hr_eq⟩
        ⟨q, hq_eq.symm⟩
    · exact Set.disjoint_left.mp hDin_props.2 ⟨p.1, by change 1 / 2 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num, rfl⟩
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hW_sub, hF_cd, hF_bij, hF_in, hF_out, hF_V, hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVsep_open hKin_cpt (fun z hz => hUin_sub ⟨hz.2.1, hz.2.2⟩)
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) Subset.rfl
      (by convert hOut_sub using 1; ext z; norm_num)
      hFout_cd hFout_bij (by convert hFout_inj using 1; ext z; norm_num)
      D_in.disc.contMDiff_extMap.contMDiffOn hUin_bij hFin_inj hAgree
      (by convert hDisj using 1; ext z; norm_num) hSeam_in_V
  have hW_full : {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ W := fun w hw => by
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · exact hUin_W w (hUin_sub ⟨by linarith, hw.2⟩) h1
    · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact hW_sub (Or.inl ⟨by linarith, h2, hw.2⟩)
      · exact hW_sub (Or.inr ⟨by linarith, by linarith [hw.1], hw.2⟩)
  have hF_inj' : Set.InjOn F_glue {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
      ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    refine hF_inj.mono fun w hw => ?_
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
    · exact Or.inl ⟨hw.1, h1, hw.2.2⟩
    · exact Or.inr ⟨le_of_not_ge h1, by linarith [hw.2.1], hw.2.2⟩
  -- Step 5: Rescale `u ↦ (3/2) • u` and extend smoothly to global `E_glob : Euc4 → M`!
  let scale32 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((3 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let scale23 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsc32_cd : ContDiff ℝ ∞ scale32 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (3 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc23_cd : ContDiff ℝ ∞ scale23 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 / 3 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc_inv : ∀ z : Euc4, scale23 (scale32 z) = z := fun z => by
    unfold scale23 scale32; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc32_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scale32 z) := fun z => by
    have hfd : (fderiv ℝ scale23 (scale32 z)).comp (fderiv ℝ scale32 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsc23_cd.differentiable (by simp) _) (hsc32_cd.differentiable (by simp) _),
        show scale23 ∘ scale32 = id from funext hsc_inv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scale32 z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_cap : Euc4 → M := F_glue ∘ scale32
  let U_cap : Set Euc4 := scale32 ⁻¹' W
  have hUcap_open : IsOpen U_cap := hW_open.preimage hsc32_cd.continuous
  have hUcap_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_cap := fun z hz =>
    hW_full ⟨by
      dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [hz.1],
      by dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2⟩
  have hFcap_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap :=
    hF_cd.comp hsc32_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFcap_bij : ∀ z ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap z) ∘ F_cap) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) (scale32 z) := by
      have hcd := hF_cd.contMDiffAt (hW_open.mem_nhds hz)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_glue (scale32 z))) (F_glue (scale32 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ scale32 z := (hsc32_cd.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) ∘ scale32) z)
    rw [fderiv_comp z h1 h2]
    exact (hF_bij (scale32 z) hz).comp (hsc32_bij z)
  -- Classify points of `F_cap`:
  have hFcap_open_mem : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      F_cap z ∈ (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        V_amb ∪ (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu.le, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · have hmemCA : F_cap z ∈ C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
        let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
        have hpw : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
        rw [← hpw, D_in.disc.extMap_eq]
        exact hDin_open ⟨p, mem_ball_zero_iff.mpr (by linarith), rfl⟩
      exact ⟨Or.inr hmemCA, Or.inr hmemCA⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · have hV := hF_V w h1.le h2 hwv
        rcases hV.1.1.2 with ⟨y, hyW, hEq⟩
        have hlt14 : (torusThickInvPhi y) 0 < 1 / 4 := hyW.2.2.1
        exact ⟨Or.inl ⟨y, ⟨hyW.1, hyW.2.1, show (torusThickInvPhi y) 0 < 7 / 8 by linarith⟩, hEq⟩,
          Or.inl (Or.inr hV.1.1.1)⟩
      · push Not at h2
        have hlt32 : ‖(euc4ToEuc2Prod w).1‖ < 3 / 2 := by linarith
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        have hw'_lt : ‖(euc4ToEuc2Prod w').1‖ < 3 / 2 := by
          by_contra hge; push Not at hge
          have hw'32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := le_antisymm (by linarith [hw'.2.1]) hge
          have hFw' : F_glue w' = F_out w' := hF_out w' (hW_full ⟨by linarith [hw'.2.1], hw'.2.2⟩) (by linarith)
          have hwEq : w' = w := hF_inj' ⟨by linarith [hw'.1], by linarith [hw'.2.1], hw'.2.2⟩
            ⟨by linarith, by linarith, hwv⟩ (hFw'.trans hEq)
          rw [hwEq] at hw'32; linarith
        have hgt' : 1 / 2 < ‖(euc4ToEuc2Prod w').1‖ := by linarith [hw'.1]
        have hrv' : (euc4ToEuc2Prod (radShiftHalf4D w')).2 = (euc4ToEuc2Prod w').2 := by
          unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'_lt]) (by rw [hrv']; exact hw'.2.2)
        have hmem_tor := torusBendNeck4D_mem_torus hsgn
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.2.1]) (by rw [hrv']; exact hw'.2.2)
        have hphi_lt : (torusThickInvPhi (torusBendNeck4D sgn (radShiftHalf4D w'))) 0 < 7 / 8 := by
          rw [hφ_eq]
          simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
          have hcos_eq : Real.cos (sgn * φ) = Real.cos φ := by rcases hsgn with h | h <;> rw [h] <;> simp
          rw [hcos_eq, ← cos_bendPhi0]
          exact Real.strictAntiOn_cos ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
            ⟨by linarith [bendPhi0_pos], by linarith⟩ hφ_gt
        exact ⟨Or.inl ⟨_, ⟨htor_sub_W hmem_tor, modelPuncturedTorus4D_subset_openDom hmem_tor, hphi_lt⟩, hEq⟩,
          Or.inl (Or.inl ⟨_, ⟨hmem_tor, modelPuncturedTorus4D_subset_openDom hmem_tor, hphi_lt⟩, hEq⟩)⟩
  have hFcap_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; right
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      have hpw : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
      rw [← hpw, D_in.disc.extMap_eq]
      exact hDin_range ⟨p, rfl⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv).1.1.1
      · push Not at h2; left; left
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        have hgt' : 1 / 2 < ‖(euc4ToEuc2Prod w').1‖ := by linarith [hw'.1]
        have hrv' : (euc4ToEuc2Prod (radShiftHalf4D w')).2 = (euc4ToEuc2Prod w').2 := by
          unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨_, torusBendNeck4D_mem_torus hsgn (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.2.1]) (by rw [hrv']; exact hw'.2.2), hEq⟩
  have hFcap_bdy : ∀ p : attachingRegion, F_cap (handleToEuc4 p.1) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hw_W : scale32 (handleToEuc4 p.1) ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp2⟩
    have hw_norm : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p.1))).1‖ = 3 / 2 := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one]
    have hrad_id : radShiftHalf4D (scale32 (handleToEuc4 p.1)) = handleToEuc4 p.1 := by
      unfold radShiftHalf4D; dsimp only; rw [hw_norm]
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      congr 1; apply Prod.ext
      · rw [show (1 - (2 * (3 / 2 : ℝ))⁻¹) * (3 / 2) = 1 by norm_num, one_smul]
      · rfl
    change F_glue (scale32 (handleToEuc4 p.1)) = b_out.map p
    rw [hF_out _ hw_W (by linarith [hw_norm])]
    dsimp only [F_out]; rw [hrad_id, hb_out p]; congr 1
    exact torusBendNeck4D_outer_seam hsgn (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1)
  -- Collar injectivity of `F_cap` on `{1/3 ≤ ‖p.1‖}`!
  have hFcap_collar_inj : ∀ p₁ p₂ : StandardHandle, 1 / 3 ≤ ‖(p₁.1 : Euc2)‖ →
      F_cap (handleToEuc4 p₁) = F_cap (handleToEuc4 p₂) → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hEq
    let w₁ := scale32 (handleToEuc4 p₁)
    let w₂ := scale32 (handleToEuc4 p₂)
    have hw1n : ‖(euc4ToEuc2Prod w₁).1‖ = (3 / 2 : ℝ) * ‖(p₁.1 : Euc2)‖ := by
      simp only [w₁, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hw2n : ‖(euc4ToEuc2Prod w₂).1‖ = (3 / 2 : ℝ) * ‖(p₂.1 : Euc2)‖ := by
      simp only [w₂, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hw1v : ‖(euc4ToEuc2Prod w₁).2‖ ≤ 1 := by
      simpa [w₁, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2
    have hw2v : ‖(euc4ToEuc2Prod w₂).2‖ ≤ 1 := by
      simpa [w₂, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2
    have hw1_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w₁).1‖ := by linarith
    have hw1_hi : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 3 / 2 := by linarith [mem_closedBall_zero_iff.mp p₁.1.2]
    have hw2_hi : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 3 / 2 := by linarith [mem_closedBall_zero_iff.mp p₂.1.2]
    by_cases hw2_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w₂).1‖
    · have hwEq := hF_inj' ⟨hw1_lo, hw1_hi, hw1v⟩ ⟨hw2_lo, hw2_hi, hw2v⟩ hEq
      have hzEq := congrArg scale23 hwEq
      rw [hsc_inv, hsc_inv] at hzEq
      exact isEmbedding_handleToEuc4.injective hzEq
    · push Not at hw2_lo
      exfalso
      have hw2_le : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1 - δ := by linarith
      change F_glue w₁ = F_glue w₂ at hEq
      rw [hF_in w₂ (hW_full ⟨hw2_hi, hw2v⟩) hw2_le] at hEq
      let q₂ : StandardHandle := (⟨(euc4ToEuc2Prod w₂).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w₂).2, mem_closedBall_zero_iff.mpr hw2v⟩)
      have hq2_eq : D_in.disc.extMap w₂ = D_in.disc.framing q₂ := by
        rw [← D_in.disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₂).symm
      rw [hq2_eq] at hEq
      by_cases h1 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 - δ
      · rw [hF_in w₁ (hW_full ⟨hw1_hi, hw1v⟩) h1] at hEq
        let q₁ : StandardHandle := (⟨(euc4ToEuc2Prod w₁).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨(euc4ToEuc2Prod w₁).2, mem_closedBall_zero_iff.mpr hw1v⟩)
        have hq1_eq : D_in.disc.framing q₁ = D_in.disc.framing q₂ := by
          rw [← D_in.disc.extMap_eq]; exact (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₁)).trans hEq
        have hq := hDin_props.1 q₁ q₂ hw1_lo hq1_eq
        have hn := congrArg (fun q : StandardHandle => ‖(q.1 : Euc2)‖) hq
        change ‖(euc4ToEuc2Prod w₁).1‖ = ‖(euc4ToEuc2Prod w₂).1‖ at hn
        linarith
      · by_cases h2 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1
        · obtain ⟨v₂, hv₂, _⟩ := bendSubCap4D_framing_eq C_A pos q₂
          exact (hF_V w₁ (le_of_not_ge h1) h2 hw1v).1.2
            ⟨(q₂.1, v₂), by change ‖(euc4ToEuc2Prod w₂).1‖ ≤ 5 / 8; linarith, hv₂.symm.trans hEq.symm⟩
        · rcases hF_outer_img w₁ (le_of_not_ge h2) (by linarith : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 + 1 / 2) hw1v with ⟨w', hw', hw'Eq⟩
          have hgt' : 1 / 2 < ‖(euc4ToEuc2Prod w').1‖ := by linarith [hw'.1]
          have hrv' : (euc4ToEuc2Prod (radShiftHalf4D w')).2 = (euc4ToEuc2Prod w').2 := by
            unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have htor := torusBendNeck4D_mem_torus hsgn (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
            (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.2.1]) (by rw [hrv']; exact hw'.2.2)
          exact Set.disjoint_left.mp hCA_disj
            (hDin_open ⟨q₂, mem_ball_zero_iff.mpr (by change ‖(euc4ToEuc2Prod w₂).1‖ < 1; linarith), hEq.symm.trans hw'Eq.symm⟩)
            (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htor, rfl⟩))
  -- Extend `F_cap` smoothly to global `E_glob : Euc4 → M`!
  have hUcap_handle : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_cap := by
    rintro _ ⟨p, -, rfl⟩
    exact hUcap_sub ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
      by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hUcap_open hUcap_handle hFcap_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_cap (handleToEuc4 p)) ∘ F_cap) := by
      rw [hE_eq p]
      exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hFcap_bij (handleToEuc4 p) (hUcap_handle ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  let discOut : CInfFramedDisc b_out :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => (hE_eq p.1).trans (hFcap_bdy p)
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK; rw [hE_eq p] at hyK
        rcases hFcap_img (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (hT | hC) | hV
        · exact Set.disjoint_left.mp S.toThickened.disjoint_K
            (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)) hyK
        · exact Set.disjoint_left.mp C_A.disc.disjoint_K hC hyK
        · exact Set.disjoint_left.mp hVamb_K hV hyK }
  have hopen_disj : Disjoint (discOut.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_out.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hqb⟩
    change b_out.map q = E_glob (handleToEuc4 p) at hqb
    rw [hE_eq p, ← hFcap_bdy q] at hqb
    have hq1 : (1 / 3 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num
    have hpq := hFcap_collar_inj q.1 p hq1 hqb
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at h1; linarith
  -- Assemble all 9 conclusions!
  refine ⟨⟨discOut, hE_bij, hopen_disj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    exact hFcap_img (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
  · rintro _ ⟨p, hp, rfl⟩; change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    exact (hFcap_open_mem (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1
  · rintro _ ⟨p, hp, rfl⟩; change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    exact (hFcap_open_mem (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).2
  · intro p₁ p₂ hp₁ hEq
    change E_glob (handleToEuc4 p₁) = E_glob (handleToEuc4 p₂) at hEq
    rw [hE_eq p₁, hE_eq p₂] at hEq
    exact hFcap_collar_inj p₁ p₂ hp₁ hEq
  · rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    let w := scale32 (handleToEuc4 p)
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(p.1 : Euc2)‖ := by
      simp only [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      simpa [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hwhi : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := by linarith [mem_closedBall_zero_iff.mp p.1.2]
    change F_glue w ∈ _
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · right; rw [hF_in w (hW_full ⟨hwhi, hwv⟩) h1]
      let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      refine ⟨q, by change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith, ?_⟩
      rw [← D_in.disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
    · left
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · rcases (hF_V w (le_of_not_ge h1) h2 hwv).1.1.2 with ⟨y, hyW, hEq⟩
        exact ⟨y, ⟨hyW.1, hyW.2.1, hyW.2.2.2⟩, hEq⟩
      · rcases hF_outer_img w (le_of_not_ge h2) (by linarith : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2) hwv with ⟨w', hw', hEq⟩
        rw [← hEq]; exact hFout_phi_sgn w' hw'.1 (by linarith [hw'.2.1]) hw'.2.2
  · rintro _ ⟨p, hp, rfl⟩; change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]
    let w := scale32 (handleToEuc4 p)
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(p.1 : Euc2)‖ := by
      simp only [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      simpa [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hwlo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ := by linarith [show 1 / 3 ≤ ‖(p.1 : Euc2)‖ from hp]
    have hwhi : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := by linarith [mem_closedBall_zero_iff.mp p.1.2]
    change F_glue w ∈ _
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · right; rw [hF_in w (hW_full ⟨hwhi, hwv⟩) h1]
      let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      refine ⟨q, ⟨hwlo, by change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith⟩, ?_⟩
      rw [← D_in.disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
    · left
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · rcases (hF_V w (le_of_not_ge h1) h2 hwv).1.1.2 with ⟨y, hyW, hEq⟩
        exact ⟨y, ⟨hyW.1, hyW.2.1, hyW.2.2.2⟩, hEq⟩
      · rcases hF_outer_img w (le_of_not_ge h2) (by linarith : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2) hwv with ⟨w', hw', hEq⟩
        rw [← hEq]; exact hFout_phi_sgn w' hw'.1 (by linarith [hw'.2.1]) hw'.2.2
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    change D_in_opp.disc.framing q = E_glob (handleToEuc4 p) at hq
    rw [hE_eq p] at hq
    let w := scale32 (handleToEuc4 p)
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(p.1 : Euc2)‖ := by
      simp only [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      simpa [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hwlo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ := by linarith [show 1 / 3 ≤ ‖(p.1 : Euc2)‖ from hp]
    have hwhi : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := by linarith [mem_closedBall_zero_iff.mp p.1.2]
    change D_in_opp.disc.framing q = F_glue w at hq
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [hF_in w (hW_full ⟨hwhi, hwv⟩) h1] at hq
      let r : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      have hr_eq : D_in.disc.framing r = D_in_opp.disc.framing q := by
        rw [← D_in.disc.extMap_eq]; exact (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)).trans hq.symm
      exact Set.disjoint_left.mp hDin_props.2 ⟨r, hwlo, hr_eq⟩ ⟨q, rfl⟩
    · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact (hF_V w (le_of_not_ge h1) h2 hwv).2 ⟨q, hq⟩
      · rcases hF_outer_img w (le_of_not_ge h2) (by linarith : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2) hwv with ⟨w', hw', hEq⟩
        have hgt' : 1 / 2 < ‖(euc4ToEuc2Prod w').1‖ := by linarith [hw'.1]
        have hrv' : (euc4ToEuc2Prod (radShiftHalf4D w')).2 = (euc4ToEuc2Prod w').2 := by
          unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have htor := torusBendNeck4D_mem_torus hsgn (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.2.1]) (by rw [hrv']; exact hw'.2.2)
        have hphi_pos : 0 < sgn * (torusThickInvPhi (torusBendNeck4D sgn (radShiftHalf4D w'))) 1 := by
          rcases hFout_phi_sgn w' hw'.1 (by linarith [hw'.2.1]) hw'.2.2 with ⟨y, hyW, hyEq⟩
          have hy := htor_injW hyW.1 (htor_sub_W htor) hyEq
          rw [← hy]; exact hyW.2.2
        by_cases hqlt : ‖(q.1 : Euc2)‖ < 1
        · obtain ⟨v_q, hvq, _⟩ := bendSubCap4D_framing_eq C_A (!pos) q
          exact Set.disjoint_left.mp hCA_disj
            ⟨(q.1, v_q), mem_ball_zero_iff.mpr hqlt, hvq.symm.trans (hq.trans hEq.symm)⟩
            (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htor, rfl⟩))
        · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hqlt)
          obtain ⟨v_q, hvq, _, _, hvq_le⟩ := bendSubCap4D_framing_eq C_A (!pos) q
          let qB : attachingRegion := ⟨(q.1, v_q), mem_sphere_zero_iff_norm.mpr hq1⟩
          have hqb_eq : D_in_opp.disc.framing q = S.torusMap j (torusBasisAMap qB) := by
            rw [hvq]; exact (C_A.disc.agrees_boundary qB).trans (S.basisA_eq j qB)
          have hφ_qB : ‖rotAngle2D ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
            rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
            nlinarith [norm_nonneg torusAntiE0]
          have hv_qB : ‖rotAngle2D ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
            rw [norm_rotAngle2D, norm_torusBaseE0]
          have hqB_tor : torusBasisAMap qB ∈ modelPuncturedTorus4D := by
            have ha : |(1 / 8 : ℝ) * (qB.1.2 : Euc2) 0| ≤ 1 / 8 := by
              rw [abs_mul, abs_of_pos (by norm_num)]
              have h0 : |(qB.1.2 : Euc2) 0| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qB.1.2.1 0).trans (mem_closedBall_zero_iff.mp qB.1.2.2)
              linarith
            have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0) := by
              have hb := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (qB.1.2 : Euc2) 0)
              have hsq : ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
                rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0)]
              linarith
            have hφ_dist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
              rw [euc2_norm_sq_expand]
              simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
                Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
              nlinarith only [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0), hcos]
            exact ⟨((⟨qB.1.1.1, qB.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ_qB⟩), ⟨_, mem_closedBall_zero_iff.mpr hv_qB⟩),
              ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith [sq_nonneg ‖qB.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
          have htorEq := S.injOn_torus j hqB_tor htor (hqb_eq.symm.trans (hq.trans hEq.symm))
          have hinv := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp qB.2) hφ_qB hv_qB).2.1
          rw [← htorEq] at hphi_pos
          change 0 < sgn * (torusThickInvPhi (torusThickMap qB.1.1.1 _ _)) 1 at hphi_pos
          rw [hinv] at hphi_pos
          simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, add_zero] at hphi_pos
          have ha : |(1 / 8 : ℝ) * (qB.1.2 : Euc2) 0| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num)]
            have h0 : |(qB.1.2 : Euc2) 0| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qB.1.2.1 0).trans (mem_closedBall_zero_iff.mp qB.1.2.2)
            linarith
          have hpos_ang : 0 < sgn * ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0) := by
            have hneg_sgn : bendSgn (!pos) = -sgn := by cases pos <;> simp [sgn, bendSgn]
            rw [hneg_sgn] at hvq_le
            change (-sgn) * (qB.1.2 : Euc2) 0 ≤ -(3 / 8 : ℝ) at hvq_le; nlinarith
          have hlt_pi : sgn * ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0) < Real.pi := by
            have hpi := Real.two_le_pi; have hab := abs_le.mp ha
            rcases hsgn with h | h <;> rw [h] <;> linarith
          have hsin_pos : 0 < Real.sin (sgn * ((1 / 8 : ℝ) * (qB.1.2 : Euc2) 0)) :=
            Real.sin_pos_of_pos_of_lt_pi hpos_ang hlt_pi
          rcases hsgn with h | h <;> rw [h] at hsin_pos hphi_pos
          · simp only [one_mul] at hsin_pos hphi_pos; linarith
          · simp only [neg_mul, one_mul, Real.sin_neg] at hsin_pos hphi_pos; linarith
  · -- Inner disk `{‖p.1‖ < 1/3}` lands strictly inside `Set.range D_in.disc.framing`!
    intro p hp
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    let w := scale32 (handleToEuc4 p)
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(p.1 : Euc2)‖ := by
      simp only [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      simpa [w, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    change F_glue w ∈ _
    rw [hF_in w (hW_full ⟨by linarith, hwv⟩) (by linarith)]
    let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
    refine ⟨q, ?_⟩
    rw [← D_in.disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
  · -- Exact core germ on `{‖u‖ < 1/3}`!
    intro u hu
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hE_ev_u : E_glob =ᶠ[𝓝 (handleToEuc4 p_u)] F_cap := hE_ev (handleToEuc4 p_u) ⟨p_u, mem_univ p_u, rfl⟩
    have hcont_c : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    have hE_core : (fun x : Euc2 => E_glob (euc2ProdToEuc4 (x, 0))) =ᶠ[𝓝 u]
        fun x => F_cap (euc2ProdToEuc4 (x, 0)) :=
      hE_ev_u.comp_tendsto (hcont_c.continuousAt.tendsto)
    have hball : {x : Euc2 | ‖x‖ < 1 / 3} ∈ 𝓝 u :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hu
    filter_upwards [hE_core, hball] with x hxE hxlt
    change E_glob (euc2ProdToEuc4 (x, 0)) = _
    rw [hxE]
    let w := scale32 (euc2ProdToEuc4 (x, 0))
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖x‖ := by
      simp only [w, scale32, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      simp only [w, scale32, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num
    change F_glue w = _
    rw [hF_in w (hW_full ⟨by linarith, hwv⟩) (by linarith)]
    cases pos
    · simp only [D_in, bendSubCap4D, bendSgn, Bool.false_eq_true, ↓reduceIte, SmoothCap4D.subCapW0,
        w, scale32, euc4ToEuc2Prod_euc2ProdToEuc4]
      apply congrArg C_A.disc.extMap; apply congrArg euc2ProdToEuc4
      apply Prod.ext
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      · ext i; fin_cases i <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4]
    · simp only [D_in, bendSubCap4D, bendSgn, ↓reduceIte, SmoothCap4D.flipV0, SmoothCap4D.subCapW0,
        Function.comp_apply, flipV0_2D, w, scale32, euc4ToEuc2Prod_euc2ProdToEuc4]
      apply congrArg C_A.disc.extMap; apply congrArg euc2ProdToEuc4
      apply Prod.ext
      · simp [flipV0_4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      · ext i; fin_cases i <;> simp [flipV0_4D, flipV0_2D, euc4ToEuc2Prod_euc2ProdToEuc4]

end TorusBendCapExact

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.torusBendCap4D_exact
