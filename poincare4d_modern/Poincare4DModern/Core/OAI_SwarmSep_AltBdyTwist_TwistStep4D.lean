import Poincare4DModern.Core.OAI_SwarmSep_AltBdyTwist_DiagGuide4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D
import Poincare4DModern.Core.OAI_A8_KinkyLayerChart4D

/-!
# Alternating-Boundary `±1` Self-Intersection Twist Engine (`OAI_SwarmSep_AltBdyTwist_TwistStep4D`)

Combines the local diagonal guiding disc (`OAI_SwarmSep_AltBdyTwist_DiagGuide4D`), the pure
`SmoothCap4D` guiding-arc tubing engine (`OAI_SwarmSep_ExteriorSphere4D`), and the balanced 2-kink
local model (`OAI_A8_KinkyLayerChart4D`) to build a complete, unconditional **`±1` algebraic
self-intersection sign-sum shift** at fixed framed boundary `b_self`:

1. **Part 1 — Algebraic Sign-Sum Shift (`discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv`)**:
   Proves `discSelfInterSignSum orient D' = discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + δ_sgn`
   under any sign-preserving bijection `((orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂) ⊕ Bool) ⊕ (Cross × Bool) ≃ orderedDPSet4D D'`
   where both `Bool` entries have sign `δ_sgn` and the cross-term `Cross` has zero sign sum.
2. **Part 2 — Zone-3b Circle-Inversion Jacobian Sign (`det_fderiv_zone3b_map_sign`)**:
   Proves that `q ↦ flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))` has exact
   determinant sign `if flip_b then 1 else -1` away from `y_D`.
3. **Part 3 — Simple-Locus Core Reparametrization Rigidity (`smoothCap_same_core_range_diffeo_on_simple_4d`)**:
   Proves that any two regular `SmoothCap4D`s with identical core image and boundary image are
   related on the simple (non-double-point) locus by a smooth diffeomorphism `h : U₂ → U₁` of
   constant Jacobian determinant sign `ε_cz ∈ {1, -1}` that preserves all self-DP image points.
4. **Part 4 — Fixed-Boundary Balanced 2-Kink Insertion (`exists_cap_insert_balanced_2kink_4d`)**:
   Inserts one `+1` kink and one `-1` kink (`σ = ![true, false]`, `boolSignSum σ = 0`) inside a
   tiny ball around an interior DP-free point `u₀`, staying strictly inside `range D.disc.framing`
   and `D.open`, preserving `b`, outer collar, `Z_avoid`-clearance, `cap_sign`, `cap_finite`,
   `cap_no_triple`, and `discSelfInterSignSum`, while guaranteeing at least one transverse self-DP.
5. **Part 5 — Master `±1` Twist Theorems (`exists_altBdyTwist_pm_one_crossBalanced_4d`,
   `exists_altBdyTwist_pm_one_4d`)**.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Algebraic Sign-Sum Shift Lemmas -/

section SignSumShift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sum_toFinset_eq_fintype_sum {α : Type*} {S : Set α} (hfin : S.Finite) (f : α → ℤ) :
    letI : Fintype S := hfin.fintype
    ∑ x ∈ hfin.toFinset, f x = ∑ x : S, f x.1 := by
  let _ : Fintype S := hfin.fintype
  refine Finset.sum_bij (fun x hx => (⟨x, (hfin.mem_toFinset).mp hx⟩ : S))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.1, (hfin.mem_toFinset).mpr y.2, rfl⟩)
    (fun _ _ => rfl)

/-- **General Algebraic Sign-Sum Shift with Zero-Sum Crossings
(`discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv`)**:
Under a bijection `((orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂) ⊕ Bool) ⊕ (Cross × Bool) ≃ orderedDPSet4D D'`
preserving `D₁` and `D₂` signs, assigning `δ_sgn` to both `Bool` entries, and assigning `ε_c * sc q`
(with `∑ q, sc q = 0`) to `(q, b)`, proves:
`discSelfInterSignSum orient D' = discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + δ_sgn`! -/
theorem discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b₁ b₂ : FramedDiskBoundary M K}
    {D' : CInfFramedDisc b'} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    {Cross : Type*} [Fintype Cross]
    (hf₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hf₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (hf' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : ((orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂)) ⊕ Bool) ⊕
        (Cross × Bool) ≃ orderedDPSet4D (discCoreMap4D D'))
    (δ_sgn ε_c : ℤ) (sc : Cross → ℤ)
    (hcross_zero : ∑ q : Cross, sc q = 0)
    (hsign₁ : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl (Sum.inl p)))).1.1 (e (Sum.inl (Sum.inl (Sum.inl p)))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2)
    (hsign₂ : ∀ p : orderedDPSet4D (discCoreMap4D D₂),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl (Sum.inr p)))).1.1 (e (Sum.inl (Sum.inl (Sum.inr p)))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1.1 p.1.2)
    (hsign_pair : ∀ b : Bool,
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inr b))).1.1 (e (Sum.inl (Sum.inr b))).1.2 = δ_sgn)
    (hsign_cross : ∀ (q : Cross) (b : Bool),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr (q, b))).1.1 (e (Sum.inr (q, b))).1.2 = ε_c * sc q) :
    discSelfInterSignSum orient D' =
      discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + δ_sgn := by
  classical
  have hdef : ∀ {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀)
      (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite),
      discSelfInterSignSum orient D₀ =
        (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient
          (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) / 2 := by
    intro b₀ D₀ h₀
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D₀.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₀ from rfl,
      dite_eq_left_of_eq_true (eq_true h₀)]
  rw [hdef D' hf', hdef D₁ hf₁, hdef D₂ hf₂]
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D₁)) := hf₁.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D₂)) := hf₂.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D')) := hf'.fintype
  have hTotal :
      (∑ p ∈ hf'.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₁.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1 p.2) +
      (∑ p ∈ hf₂.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1 p.2) +
      2 * δ_sgn := by
    rw [sum_toFinset_eq_fintype_sum hf', sum_toFinset_eq_fintype_sum hf₁, sum_toFinset_eq_fintype_sum hf₂]
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      hsign₁, hsign₂, hsign_pair, hsign_cross]
    have hcr : (∑ q : Cross, (ε_c * sc q + ε_c * sc q)) = 0 := by
      have h1 : (fun q : Cross => ε_c * sc q + ε_c * sc q) = fun q => (2 * ε_c) * sc q := by
        funext q; ring
      rw [h1, ← Finset.mul_sum, hcross_zero, mul_zero]
    rw [hcr, add_zero]
    ring
  obtain ⟨m₁, hm₁⟩ := orderedDPSet4D_sum_even orient (discCoreMap4D D₁) hf₁
  obtain ⟨m₂, hm₂⟩ := orderedDPSet4D_sum_even orient (discCoreMap4D D₂) hf₂
  rw [hTotal, hm₁, hm₂]
  omega

/-- Disjoint specialization (`Cross = Empty`) of `discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv`. -/
theorem discSelfInterSignSum_eq_add_pair_of_equiv
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b₁ b₂ : FramedDiskBoundary M K}
    {D' : CInfFramedDisc b'} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    (hf₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hf₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (hf' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : (orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂)) ⊕ Bool ≃
      orderedDPSet4D (discCoreMap4D D'))
    (δ_sgn : ℤ)
    (hsign₁ : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl p))).1.1 (e (Sum.inl (Sum.inl p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2)
    (hsign₂ : ∀ p : orderedDPSet4D (discCoreMap4D D₂),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inr p))).1.1 (e (Sum.inl (Sum.inr p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1.1 p.1.2)
    (hsign_pair : ∀ b : Bool,
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr b)).1.1 (e (Sum.inr b)).1.2 = δ_sgn) :
    discSelfInterSignSum orient D' =
      discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + δ_sgn := by
  let e' : ((orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂)) ⊕ Bool) ⊕
      (Empty × Bool) ≃ orderedDPSet4D (discCoreMap4D D') :=
    (Equiv.sumEmpty _ (Empty × Bool)).trans e
  exact discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv orient hf₁ hf₂ hf' e' δ_sgn 1
    (fun x => Empty.elim x) (by simp) hsign₁ hsign₂ hsign_pair (fun q => Empty.elim q)

end SignSumShift

/-! ## Part 2 — Zone-3b Circle-Inversion Jacobian Sign -/

section Zone3bSign

/-- Exact Jacobian determinant sign of the Zone-3b meridian map
`q ↦ flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))` at any `x ≠ y_D`:
`det ≠ 0` and `(if 0 < det then 1 else -1) = if flip_b then 1 else -1`. -/
lemma det_fderiv_zone3b_map_sign
    (flip_b : Bool) (y_D : Euc 2) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {x : Euc 2} (hx : x ≠ y_D) :
    let ψ_m : Euc 2 → Euc 2 := fun q => flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))
    DifferentiableAt ℝ ψ_m x ∧
    LinearMap.det (fderiv ℝ ψ_m x).toLinearMap ≠ 0 ∧
    (if 0 < LinearMap.det (fderiv ℝ ψ_m x).toLinearMap then (1 : ℤ) else -1) =
      if flip_b then 1 else -1 := by
  intro ψ_m
  let f1 : Euc 2 → Euc 2 := fun q => (ρ₀ / 2)⁻¹ • (q - y_D)
  let f2 : Euc 2 → Euc 2 := circleInv2D
  let f3 : Euc 2 → Euc 2 := fun v => ρ₀ • v
  let f4 : Euc 2 → Euc 2 := flipEuc2CLE flip_b
  have hψ_eq : ψ_m = f4 ∘ (f3 ∘ (f2 ∘ f1)) := rfl
  have hf1_ne : f1 x ≠ 0 := by
    dsimp only [f1]
    exact smul_ne_zero (inv_ne_zero (half_pos hρ₀).ne') (sub_ne_zero.mpr hx)
  have hd1 : DifferentiableAt ℝ f1 x :=
    (((hasFDerivAt_id x).sub_const y_D).const_smul (ρ₀ / 2)⁻¹).differentiableAt
  have hd2 : DifferentiableAt ℝ f2 (f1 x) :=
    (contDiffOn_circleInv2D.contDiffAt (isOpen_ne.mem_nhds hf1_ne)).differentiableAt (by simp)
  have hd3 : DifferentiableAt ℝ f3 (f2 (f1 x)) :=
    ((contDiff_const_smul ρ₀ : ContDiff ℝ ∞ f3).differentiable (by simp) _)
  have hd4 : DifferentiableAt ℝ f4 (f3 (f2 (f1 x))) := (flipEuc2CLE flip_b).differentiableAt
  have hd21 : DifferentiableAt ℝ (f2 ∘ f1) x := hd2.comp x hd1
  have hd321 : DifferentiableAt ℝ (f3 ∘ (f2 ∘ f1)) x := hd3.comp x hd21
  have hd_all : DifferentiableAt ℝ ψ_m x := hψ_eq ▸ hd4.comp x hd321
  have hdet_eq : LinearMap.det (fderiv ℝ ψ_m x).toLinearMap =
      LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 x)))).toLinearMap *
      LinearMap.det (fderiv ℝ f3 (f2 (f1 x))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 x)).toLinearMap *
      LinearMap.det (fderiv ℝ f1 x).toLinearMap := by
    rw [hψ_eq, fderiv_comp x hd4 hd321, fderiv_comp x hd3 hd21, fderiv_comp x hd2 hd1]
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Function.comp_apply, mul_assoc]
  have hd4_eq : LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 x)))).toLinearMap = if flip_b then (-1 : ℝ) else 1 := by
    dsimp only [f4]
    rw [(flipEuc2CLE flip_b).hasFDerivAt.fderiv]
    exact det_flipEuc2CLE flip_b
  have hp3 : 0 < LinearMap.det (fderiv ℝ f3 (f2 (f1 x))).toLinearMap := det_fderiv_smul_pos hρ₀.ne' _
  have hn2 : LinearMap.det (fderiv ℝ f2 (f1 x)).toLinearMap < 0 := det_fderiv_circleInv2D_neg hf1_ne
  have hp1 : 0 < LinearMap.det (fderiv ℝ f1 x).toLinearMap := det_fderiv_affInv2D_pos y_D (half_pos hρ₀) x
  have hneg_prod : LinearMap.det (fderiv ℝ f3 (f2 (f1 x))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 x)).toLinearMap *
      LinearMap.det (fderiv ℝ f1 x).toLinearMap < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp3 hn2) hp1
  rw [hdet_eq, hd4_eq]
  cases flip_b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact ⟨hd_all, hneg_prod.ne, ite_eq_right (not_lt.mpr hneg_prod.le)⟩
  · simp only [↓reduceIte]
    have hpos : 0 < (-1 : ℝ) * LinearMap.det (fderiv ℝ f3 (f2 (f1 x))).toLinearMap *
        LinearMap.det (fderiv ℝ f2 (f1 x)).toLinearMap *
        LinearMap.det (fderiv ℝ f1 x).toLinearMap := by
      have : (-1 : ℝ) * LinearMap.det (fderiv ℝ f3 (f2 (f1 x))).toLinearMap *
          LinearMap.det (fderiv ℝ f2 (f1 x)).toLinearMap *
          LinearMap.det (fderiv ℝ f1 x).toLinearMap =
          -(LinearMap.det (fderiv ℝ f3 (f2 (f1 x))).toLinearMap *
            LinearMap.det (fderiv ℝ f2 (f1 x)).toLinearMap *
            LinearMap.det (fderiv ℝ f1 x).toLinearMap) := by ring
      rw [this]; linarith
    exact ⟨hd_all, hpos.ne', ite_eq_left hpos⟩

end Zone3bSign

/-! ## Part 3 — Simple-Locus Core Reparametrization Rigidity -/

section SimpleLocusRigidity

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Deleting any finite set from an open Euclidean ball in `ℝ²` leaves a preconnected set. -/
lemma isPreconnected_ball_sdiff_finite {r : ℝ} (_hr : 0 < r) {F : Set (Euc 2)} (hF : F.Finite) :
    IsPreconnected (Metric.ball (0 : Euc 2) r \ F) := by
  intro U V hU hV hsub ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  by_cases hab : a = b
  · exact ⟨a, ha, haU, hab ▸ hbV⟩
  let v : Euc 2 := b - a
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let v_perp : Euc 2 := WithLp.toLp 2 ![-(v 1), v 0]
  have hv_perp_norm : ‖v_perp‖ = ‖v‖ := by
    have hsq : ‖v_perp‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp [v_perp]; ring
    nlinarith [norm_nonneg v_perp, norm_nonneg v]
  let m : Euc 2 := (1 / 2 : ℝ) • (a + b)
  have hm_ball : m ∈ Metric.ball (0 : Euc 2) r := by
    have hconv := convex_ball (0 : Euc 2) r
    have hm_eq : m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by dsimp only [m]; rw [smul_add]
    rw [hm_eq]
    exact hconv ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball m hm_ball
  let ε : ℝ := δ / (2 * ‖v‖)
  have hε_pos : 0 < ε := by positivity
  let c : ℝ → Euc 2 := fun s => m + s • v_perp
  have hc_ball : ∀ s ∈ Set.Ioo (-ε) ε, c s ∈ Metric.ball (0 : Euc 2) r := fun s hs => by
    apply hδ_sub
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [c]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv_perp_norm]
    have habs : |s| < ε := abs_lt.mpr hs
    have h1 : |s| * ‖v‖ < ε * ‖v‖ := mul_lt_mul_of_pos_right habs hv_pos
    have h2 : ε * ‖v‖ = δ / 2 := by dsimp only [ε]; field_simp [hv_pos.ne']
    linarith
  have hlin_indep : ∀ t₁ s₁ t₂ s₂ : ℝ,
      t₁ • ((1 / 2 : ℝ) • v + s₁ • v_perp) = t₂ • ((1 / 2 : ℝ) • v + s₂ • v_perp) →
      t₁ = t₂ ∧ t₁ * s₁ = t₂ * s₂ := by
    intro t₁ s₁ t₂ s₂ hEq
    have h0 := congrArg (fun z : Euc 2 => z 0) hEq
    have h1 := congrArg (fun z : Euc 2 => z 1) hEq
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, v_perp, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hvsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (euc2_norm_sq_expand v).symm
    have hvsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by rw [hvsq]; positivity
    have ht_eq : (1 / 2 : ℝ) * (t₁ - t₂) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 0 * h0 + v 1 * h1
    have ht12 : t₁ = t₂ := by nlinarith
    have hs_eq : (t₁ * s₁ - t₂ * s₂) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination -v 1 * h0 + v 0 * h1
    exact ⟨ht12, by nlinarith⟩
  have hbadA_sub : ∀ p ∈ F, {s : ℝ | p ∈ segment ℝ a (c s)}.Subsingleton := by
    intro p hp s₁ hs₁ s₂ hs₂
    rcases hs₁ with ⟨u₁, t₁, _, _, hut₁, hEq₁⟩
    rcases hs₂ with ⟨u₂, t₂, _, _, hut₂, hEq₂⟩
    have hpa₁ : p - a = t₁ • ((1 / 2 : ℝ) • v + s₁ • v_perp) := by
      have h1 : u₁ = 1 - t₁ := by linarith
      rw [← hEq₁, h1, sub_smul, one_smul]
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, m, v, v_perp]; ring)
    have hpa₂ : p - a = t₂ • ((1 / 2 : ℝ) • v + s₂ • v_perp) := by
      have h2 : u₂ = 1 - t₂ := by linarith
      rw [← hEq₂, h2, sub_smul, one_smul]
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, m, v, v_perp]; ring)
    have hpa_ne : p - a ≠ 0 := sub_ne_zero.mpr fun h => ha.2 (h ▸ hp)
    have ht₁_ne : t₁ ≠ 0 := fun h => hpa_ne (by rw [hpa₁, h, zero_smul])
    obtain ⟨ht12, hts⟩ := hlin_indep t₁ s₁ t₂ s₂ (hpa₁.symm.trans hpa₂)
    rw [ht12] at hts
    exact mul_left_cancel₀ (ht12 ▸ ht₁_ne) hts
  have hbadB_sub : ∀ p ∈ F, {s : ℝ | p ∈ segment ℝ (c s) b}.Subsingleton := by
    intro p hp s₁ hs₁ s₂ hs₂
    rcases hs₁ with ⟨t₁, u₁, _, _, hut₁, hEq₁⟩
    rcases hs₂ with ⟨t₂, u₂, _, _, hut₂, hEq₂⟩
    have hpb₁ : b - p = t₁ • ((1 / 2 : ℝ) • v - s₁ • v_perp) := by
      have h1 : u₁ = 1 - t₁ := by linarith
      rw [← hEq₁, h1, sub_smul, one_smul]
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, m, v, v_perp]; ring)
    have hpb₂ : b - p = t₂ • ((1 / 2 : ℝ) • v - s₂ • v_perp) := by
      have h2 : u₂ = 1 - t₂ := by linarith
      rw [← hEq₂, h2, sub_smul, one_smul]
      ext i; fin_cases i <;>
        (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, m, v, v_perp]; ring)
    have hpb_ne : b - p ≠ 0 := sub_ne_zero.mpr fun h => hb.2 (h.symm ▸ hp)
    have ht₁_ne : t₁ ≠ 0 := fun h => hpb_ne (by rw [hpb₁, h, zero_smul])
    have hEq' : t₁ • ((1 / 2 : ℝ) • v + (-s₁) • v_perp) = t₂ • ((1 / 2 : ℝ) • v + (-s₂) • v_perp) := by
      simp only [neg_smul, ← sub_eq_add_neg]; exact hpb₁.symm.trans hpb₂
    obtain ⟨ht12, hts⟩ := hlin_indep t₁ (-s₁) t₂ (-s₂) hEq'
    rw [ht12] at hts
    have hneg := mul_left_cancel₀ (ht12 ▸ ht₁_ne) hts
    linarith
  let Bad : Set ℝ := (⋃ p ∈ F, {s : ℝ | p ∈ segment ℝ a (c s)}) ∪
    (⋃ p ∈ F, {s : ℝ | p ∈ segment ℝ (c s) b})
  have hBad_fin : Bad.Finite :=
    (hF.biUnion fun p hp => (hbadA_sub p hp).finite).union
      (hF.biUnion fun p hp => (hbadB_sub p hp).finite)
  have hInf : (Set.Ioo (-ε) ε \ Bad).Infinite :=
    (Set.Ioo_infinite (by linarith)).sdiff hBad_fin
  obtain ⟨s₀, hs₀_Ioo, hs₀_notBad⟩ := hInf.nonempty
  let S_ab : Set (Euc 2) := segment ℝ a (c s₀) ∪ segment ℝ (c s₀) b
  have hSab_sub : S_ab ⊆ Metric.ball (0 : Euc 2) r \ F := by
    rintro x (hx | hx)
    · refine ⟨(convex_ball (0 : Euc 2) r).segment_subset ha.1 (hc_ball s₀ hs₀_Ioo) hx, fun hxF =>
        hs₀_notBad (Or.inl (mem_biUnion hxF hx))⟩
    · refine ⟨(convex_ball (0 : Euc 2) r).segment_subset (hc_ball s₀ hs₀_Ioo) hb.1 hx, fun hxF =>
        hs₀_notBad (Or.inr (mem_biUnion hxF hx))⟩
  have hSab_conn : IsPreconnected S_ab :=
    (convex_segment a (c s₀)).isPreconnected.union (c s₀)
      (right_mem_segment ℝ a (c s₀)) (left_mem_segment ℝ (c s₀) b)
      (convex_segment (c s₀) b).isPreconnected
  obtain ⟨x, hxS, hxU, hxV⟩ := hSab_conn U V hU hV (hSab_sub.trans hsub)
    ⟨a, Or.inl (left_mem_segment ℝ a (c s₀)), haU⟩
    ⟨b, Or.inr (right_mem_segment ℝ (c s₀) b), hbV⟩
  exact ⟨x, hSab_sub hxS, hxU, hxV⟩

/-- Any locally injective `SmoothCap4D` core has finite preimage of any finite subset of `M`. -/
lemma smoothCap_core_preimage_finite {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {P : Set M} (hP : P.Finite) :
    {x : ClosedD2 | D.disc.core x ∈ P}.Finite := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hsingle : ∀ m : M, {x : ClosedD2 | D.disc.core x = m}.Finite := fun m => by
    by_contra hinf
    have hInf : {x : ClosedD2 | D.disc.core x = m}.Infinite := hinf
    obtain ⟨x₀, _, hacc⟩ := hInf.exists_accPt_of_subset_isCompact isCompact_univ (subset_univ _)
    obtain ⟨U, hU_nhds, hU_inj⟩ := D.disc.locally_injective (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcont_sec : Continuous (fun x : ClosedD2 => (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))) :=
      continuous_id.prodMk continuous_const
    have hV_nhds : (fun x : ClosedD2 => (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))) ⁻¹' U ∈ 𝓝 x₀ :=
      hcont_sec.continuousAt.preimage_mem_nhds hU_nhds
    have hxm : D.disc.core x₀ = m := by
      have hcl : IsClosed {x : ClosedD2 | D.disc.core x = m} :=
        isClosed_eq D.disc.core.continuous continuous_const
      have hmem : x₀ ∈ {x : ClosedD2 | D.disc.core x = m} := by
        rw [← hcl.closure_eq]
        exact mem_closure_iff_clusterPt.mpr hacc.clusterPt
      exact hmem
    rw [accPt_iff_nhds] at hacc
    obtain ⟨x₁, ⟨hx₁_V, hx₁_m⟩, hx₁_ne⟩ := hacc _ hV_nhds
    have hEq := hU_inj hx₁_V (mem_of_mem_nhds hU_nhds) (hx₁_m.trans hxm.symm)
    exact hx₁_ne (Prod.mk.inj hEq).1
  have hEq : {x : ClosedD2 | D.disc.core x ∈ P} = ⋃ m ∈ P, {x : ClosedD2 | D.disc.core x = m} := by
    ext x; simp
  rw [hEq]
  exact hP.biUnion fun m _ => hsingle m

private lemma smoothCap_core_dp_open {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {x y : ClosedD2} (hne : x ≠ y) (heq : D.disc.core x = D.disc.core y) :
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
  suffices h : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → (a : Euc 2) ∈ OpenD2 from
    ⟨h x y hne heq, h y x hne.symm heq.symm⟩
  intro a c hne' heq'
  rw [mem_ball_zero_iff]
  by_contra hge
  have ha : ‖(a : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
  exact hne' (Subtype.ext (D.zeroSheetPush_boundary_unique ha c.2
    ((D.zeroSheetPush_eq_core a).trans (heq'.trans (D.zeroSheetPush_eq_core c).symm))).symm)

private lemma smoothCap_core_eq_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) : D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

private lemma smoothCap_core_mem_openD2_of_not_bdy {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {x : ClosedD2} (hnb : D.disc.core x ∉ range b.map) :
    (x : Euc 2) ∈ OpenD2 := by
  rw [mem_ball_zero_iff]
  by_contra hge
  have hx1 : ‖(x : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (le_of_not_gt hge)
  let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
  exact hnb ⟨q, (D.disc.agrees_boundary q).symm⟩

private lemma smoothCap_core_not_mem_bdy_of_openD2 {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {x : ClosedD2} (ho : (x : Euc 2) ∈ OpenD2) :
    D.disc.core x ∉ range b.map :=
  fun hb => Set.disjoint_left.mp D.open_disj_bdy ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ho, rfl⟩ hb

/-- If two smooth 2D sheets both map into the horizontal 2-plane `ℝ² × {0}` of a maximal-atlas
chart `e` near `x` and `y` respectively, their transverse intersection sign vanishes. -/
private lemma manifoldTransverseSign4D_eq_zero_of_both_horiz
    (orient : SmoothOrientation4D M) {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {f g : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f)
    (hg : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g)
    {x y : Euc 2} (hEq : f x = g y) (hsrc : f x ∈ e.source)
    (hf0 : ∀ᶠ u in 𝓝 x, (euc4ToEuc2Prod (e (f u))).2 = 0)
    (hg0 : ∀ᶠ v in 𝓝 y, (euc4ToEuc2Prod (e (g v))).2 = 0) :
    manifoldTransverseSign4D orient f g x y = 0 := by
  rw [manifoldTransverseSign4D_eq_of_chart orient hf.contMDiffAt hg.contMDiffAt hEq he_max hsrc]
  suffices hts : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ g) x y = 0 by
    rw [hts, mul_zero]
  unfold transverseSign
  have hfe_diff : DifferentiableAt ℝ (e ∘ f) x :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hsrc)).comp x
        hf.contMDiffAt)).differentiableAt (by simp)
  have hge_diff : DifferentiableAt ℝ (e ∘ g) y :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds (hEq ▸ hsrc))).comp y
        hg.contMDiffAt)).differentiableAt (by simp)
  have hf_snd0 : fderiv ℝ (euc4SndCLM ∘ (e ∘ f)) x = 0 := by
    have hev : (euc4SndCLM ∘ (e ∘ f)) =ᶠ[𝓝 x] Function.const (Euc 2) (0 : Euc 2) := by
      filter_upwards [hf0] with u hu; exact hu
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hg_snd0 : fderiv ℝ (euc4SndCLM ∘ (e ∘ g)) y = 0 := by
    have hev : (euc4SndCLM ∘ (e ∘ g)) =ᶠ[𝓝 y] Function.const (Euc 2) (0 : Euc 2) := by
      filter_upwards [hg0] with v hv; exact hv
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hf2 : ∀ w : Euc 2, (fderiv ℝ (e ∘ f) x w) 2 = 0 := fun w => by
    have hc := fderiv_comp x euc4SndCLM.differentiableAt hfe_diff
    rw [euc4SndCLM.hasFDerivAt.fderiv, hf_snd0] at hc
    have h := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w 0) hc.symm
    simpa [euc4SndCLM, euc4ToEuc2Prod] using h
  have hg2 : ∀ w : Euc 2, (fderiv ℝ (e ∘ g) y w) 2 = 0 := fun w => by
    have hc := fderiv_comp y euc4SndCLM.differentiableAt hge_diff
    rw [euc4SndCLM.hasFDerivAt.fderiv, hg_snd0] at hc
    have h := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w 0) hc.symm
    simpa [euc4SndCLM, euc4ToEuc2Prod] using h
  have hdet0 : LinearMap.det
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ g) x y).toLinearMap = 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    refine Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 4) fun j => ?_
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f) (e ∘ g) x y
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) 2 = 0
    rw [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      PiLp.add_apply, hf2, hg2, add_zero]
  rw [hdet0]
  norm_num

/-- **Simple-Locus Core Reparametrization Rigidity (`smoothCap_same_core_range_diffeo_on_simple_4d`)**:
If `D₁ : SmoothCap4D b₁` and `D₂ : SmoothCap4D b₂` have identical core image and identical boundary
image, with `D₁` having finite transverse self-DPs and `D₂` having transverse self-DPs, then on the
open connected simple loci `U₁, U₂ ⊆ OpenD2` (removing the finite preimages of `D₁`'s self-DPs):
1. There is a smooth (`C^∞`) diffeomorphism `h : U₂ → U₁` (bijective `U₂ → U₁`) with
   `discCoreMap4D D₂.disc =ᶠ[𝓝 q] discCoreMap4D D₁.disc ∘ h` at every `q ∈ U₂`,
2. `h` has constant Jacobian determinant sign `ε_cz ∈ {1, -1}` across ALL of `U₂`,
3. Every self-DP image of `D₁` is also a self-DP image of `D₂`. -/
theorem smoothCap_same_core_range_diffeo_on_simple_4d
    (orient : SmoothOrientation4D M) {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : SmoothCap4D b₁) (D₂ : SmoothCap4D b₂)
    (hRng : range D₂.disc.core = range D₁.disc.core)
    (hBdy : range b₂.map = range b₁.map)
    (hD1_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.disc.core p.1 = D₁.disc.core p.2}.Finite)
    (hD1_tr : ∀ x y : ClosedD2, x ≠ y → D₁.disc.core x = D₁.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₁.disc) (discCoreMap4D D₁.disc) x.1 y.1 ≠ 0)
    (hD2_tr : ∀ x y : ClosedD2, x ≠ y → D₂.disc.core x = D₂.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₂.disc) (discCoreMap4D D₂.disc) x.1 y.1 ≠ 0) :
    let P₁ : Set M := (fun p : ClosedD2 × ClosedD2 => D₁.disc.core p.1) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.disc.core p.1 = D₁.disc.core p.2}
    let F₁ : Set (Euc 2) := Subtype.val '' {u : ClosedD2 | D₁.disc.core u ∈ P₁}
    let F₂ : Set (Euc 2) := Subtype.val '' {q : ClosedD2 | D₂.disc.core q ∈ P₁}
    let U₁ : Set (Euc 2) := OpenD2 \ F₁
    let U₂ : Set (Euc 2) := OpenD2 \ F₂
    ∃ (h : Euc 2 → Euc 2) (ε_cz : ℤ),
      (ε_cz = 1 ∨ ε_cz = -1) ∧
      F₁.Finite ∧ F₂.Finite ∧
      MapsTo h U₂ U₁ ∧ InjOn h U₂ ∧ SurjOn h U₂ U₁ ∧
      ContDiffOn ℝ ∞ h U₂ ∧
      (∀ q ∈ U₂, discCoreMap4D D₂.disc =ᶠ[𝓝 q] discCoreMap4D D₁.disc ∘ h) ∧
      (∀ q ∈ U₂, DifferentiableAt ℝ h q ∧
        LinearMap.det (fderiv ℝ h q).toLinearMap ≠ 0 ∧
        (if 0 < LinearMap.det (fderiv ℝ h q).toLinearMap then (1 : ℤ) else -1) = ε_cz) ∧
      (∀ m ∈ P₁, ∃ x y : ClosedD2, x ≠ y ∧ D₂.disc.core x = m ∧ D₂.disc.core y = m) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro P₁ F₁ F₂ U₁ U₂
  have hP1_fin : P₁.Finite := hD1_fin.image _
  have hF1_fin : F₁.Finite := (smoothCap_core_preimage_finite D₁ hP1_fin).image _
  have hF2_fin : F₂.Finite := (smoothCap_core_preimage_finite D₂ hP1_fin).image _
  have hU2_open : IsOpen U₂ := Metric.isOpen_ball.sdiff hF2_fin.isClosed
  have hU2_conn : IsPreconnected U₂ := isPreconnected_ball_sdiff_finite zero_lt_one hF2_fin
  have hD1_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₁.disc) :=
    D₁.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD2_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₂.disc) :=
    D₂.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  -- Helper: if `m ∈ range D₁.disc.core \ range b₁.map` has a UNIQUE preimage `u₀` in `D₁`, then
  -- around `u₀` there is a local chart `e` and open `V ∋ m` such that `V ∩ range D₁.disc.core`
  -- lies in the horizontal 2-plane of `e`!
  have hhoriz_of_unique : ∀ {bA bB : FramedDiskBoundary M K}
      (DA : SmoothCap4D bA) (DB : SmoothCap4D bB),
      range DB.disc.core = range DA.disc.core →
      ∀ (u₀ : ClosedD2), (u₀ : Euc 2) ∈ OpenD2 →
        (∀ u : ClosedD2, DA.disc.core u = DA.disc.core u₀ → u = u₀) →
        ∃ (r : ℝ) (e : OpenPartialHomeomorph M Euc4) (V : Set M),
          0 < r ∧ Metric.ball u₀.1 (2 * r) ⊆ OpenD2 ∧
          e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
          IsOpen V ∧ DA.disc.core u₀ ∈ V ∧ V ⊆ e.source ∧
          (∀ m ∈ V ∩ range DB.disc.core,
            (euc4ToEuc2Prod (e m)).1 ∈ Metric.ball u₀.1 r ∧
            (euc4ToEuc2Prod (e m)).2 = 0 ∧
            m = discCoreMap4D DA.disc (euc4ToEuc2Prod (e m)).1) := by
    intro bA bB DA DB hR u₀ hu₀_open hu₀_uniq
    obtain ⟨r, e, hr_pos, _, h2r_open, he_max, he_tgt, he_src, he_inv⟩ :=
      disc_local_core_chart_4d DA.disc DA.bij_fderiv hu₀_open
    let K_far : Set M := DA.disc.core '' {u : ClosedD2 | r ≤ ‖(u : Euc 2) - u₀.1‖}
    have hKfar_cl : IsClosed K_far :=
      ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
        DA.disc.core.continuous).isClosed
    have hm_not_Kfar : DA.disc.core u₀ ∉ K_far := by
      rintro ⟨u, hu_far, hu_eq⟩
      have hsame : u = u₀ := hu₀_uniq u hu_eq
      change r ≤ ‖(u : Euc 2) - u₀.1‖ at hu_far
      rw [hsame, sub_self, norm_zero] at hu_far; linarith
    have hm_src : DA.disc.core u₀ ∈ e.source := by
      rw [he_src, he_tgt]
      exact ⟨euc2ProdToEuc4 (u₀.1, 0),
        ⟨(u₀.1, 0), ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩, rfl⟩,
        DA.disc.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)⟩
    refine ⟨r, e, e.source ∩ K_farᶜ, hr_pos, h2r_open, he_max,
      e.open_source.inter hKfar_cl.isOpen_compl, ⟨hm_src, hm_not_Kfar⟩, inter_subset_left, ?_⟩
    rintro m ⟨⟨_, hm_not⟩, hmB⟩
    have hmA : m ∈ range DA.disc.core := hR ▸ hmB
    rcases hmA with ⟨u', rfl⟩
    have hu'_near : ‖(u' : Euc 2) - u₀.1‖ < r := by
      by_contra hge; exact hm_not ⟨u', not_lt.mp hge, rfl⟩
    have he_eq : e (DA.disc.core u') = euc2ProdToEuc4 (u'.1, 0) := by
      rw [smoothCap_core_eq_discCoreMap4D DA.disc u']
      exact (he_inv u'.1 0 hu'_near (by simpa using hr_pos)).2
    rw [he_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hu'_near, rfl, smoothCap_core_eq_discCoreMap4D DA.disc u'⟩
  -- Unique `D₁`-preimage for every `q ∈ U₂`:
  have hex_uniq : ∀ (q : Euc 2) (hq : q ∈ U₂),
      ∃! u : ClosedD2, D₁.disc.core u = D₂.disc.core ⟨q, ball_subset_closedBall hq.1⟩ := by
    intro q hq
    have hq_cl : q ∈ ClosedD2 := ball_subset_closedBall hq.1
    rcases (hRng ▸ ⟨⟨q, hq_cl⟩, rfl⟩ : D₂.disc.core ⟨q, hq_cl⟩ ∈ range D₁.disc.core) with ⟨u₀, hu₀⟩
    refine ⟨u₀, hu₀, fun u hu => ?_⟩
    by_contra hne
    have hmP : D₁.disc.core u ∈ P₁ := ⟨(u, u₀), ⟨hne, hu.trans hu₀.symm⟩, rfl⟩
    exact hq.2 ⟨⟨q, hq_cl⟩, by simp only [mem_ofPred_eq]; rw [← hu]; exact hmP, rfl⟩
  -- Define `h : Euc 2 → Euc 2`:
  let h : Euc 2 → Euc 2 := fun q =>
    if hq : q ∈ U₂ then (Classical.choose (hex_uniq q hq)).1 else 0
  have hh_spec : ∀ q (hq : q ∈ U₂),
      ∃ u : ClosedD2, u.1 = h q ∧ (u : Euc 2) ∈ OpenD2 ∧
        D₁.disc.core u = D₂.disc.core ⟨q, ball_subset_closedBall hq.1⟩ ∧
        ∀ v : ClosedD2, D₁.disc.core v = D₁.disc.core u → v = u := by
    intro q hq
    let u := Classical.choose (hex_uniq q hq)
    have hu := Classical.choose_spec (hex_uniq q hq)
    have hu_nb : D₁.disc.core u ∉ range b₁.map := by
      rw [hu.1, ← hBdy]
      exact smoothCap_core_not_mem_bdy_of_openD2 D₂ hq.1
    refine ⟨u, by simp only [h, dite_eq_left hq]; rfl, smoothCap_core_mem_openD2_of_not_bdy D₁ hu_nb,
      hu.1, fun v hv => hu.2 v (hv.trans hu.1)⟩
  have hh_val_eq : ∀ q ∈ U₂, discCoreMap4D D₁.disc (h q) = discCoreMap4D D₂.disc q := fun q hq => by
    obtain ⟨u, hu_val, _, hu_eq, _⟩ := hh_spec q hq
    rw [← hu_val, ← smoothCap_core_eq_discCoreMap4D D₁.disc u, hu_eq,
      smoothCap_core_eq_discCoreMap4D D₂.disc ⟨q, ball_subset_closedBall hq.1⟩]
  -- MapsTo `U₂ → U₁`:
  have hh_maps : MapsTo h U₂ U₁ := by
    intro q hq
    obtain ⟨u, hu_val, hu_open, hu_eq, _⟩ := hh_spec q hq
    refine ⟨hu_val ▸ hu_open, ?_⟩
    rintro ⟨v, hvP, hv_val⟩
    have hvu : v = u := Subtype.ext (hv_val.trans hu_val.symm)
    simp only [mem_ofPred_eq] at hvP
    rw [hvu, hu_eq] at hvP
    exact hq.2 ⟨⟨q, ball_subset_closedBall hq.1⟩, hvP, rfl⟩
  -- SurjOn `U₂ → U₁`:
  have hh_surj : SurjOn h U₂ U₁ := by
    intro u₀ hu₀
    have hu₀_cl : u₀ ∈ ClosedD2 := ball_subset_closedBall hu₀.1
    have hmem2 : D₁.disc.core ⟨u₀, hu₀_cl⟩ ∈ range D₂.disc.core := hRng.symm ▸ ⟨⟨u₀, hu₀_cl⟩, rfl⟩
    rcases hmem2 with ⟨q₀, hq₀⟩
    have hq₀_nb : D₂.disc.core q₀ ∉ range b₂.map := by
      rw [hq₀, hBdy]
      exact smoothCap_core_not_mem_bdy_of_openD2 D₁ hu₀.1
    have hq₀_open : (q₀ : Euc 2) ∈ OpenD2 := smoothCap_core_mem_openD2_of_not_bdy D₂ hq₀_nb
    have hq₀_U2 : (q₀ : Euc 2) ∈ U₂ := by
      refine ⟨hq₀_open, ?_⟩
      rintro ⟨q', hq'P, hq'_val⟩
      have hqq : q' = q₀ := Subtype.ext hq'_val
      simp only [mem_ofPred_eq] at hq'P
      rw [hqq, hq₀] at hq'P
      exact hu₀.2 ⟨⟨u₀, hu₀_cl⟩, hq'P, rfl⟩
    refine ⟨q₀.1, hq₀_U2, ?_⟩
    obtain ⟨u, hu_val, _, hu_eq, hu_uniq⟩ := hh_spec q₀.1 hq₀_U2
    have hsame : ⟨u₀, hu₀_cl⟩ = u := hu_uniq ⟨u₀, hu₀_cl⟩ (hq₀.symm.trans hu_eq.symm)
    exact ((congrArg Subtype.val hsame).trans hu_val).symm
  -- InjOn `U₂`: if `h q₁ = h q₂` with `q₁ ≠ q₂`, both branches land in horizontal plane of `e`!
  have hh_inj : InjOn h U₂ := by
    intro q₁ hq₁ q₂ hq₂ hhEq
    by_contra hne
    obtain ⟨u₁, hu₁_val, hu₁_open, hu₁_eq, hu₁_uniq⟩ := hh_spec q₁ hq₁
    obtain ⟨u₂, hu₂_val, _, hu₂_eq, _⟩ := hh_spec q₂ hq₂
    have hu12 : u₁ = u₂ := Subtype.ext (hu₁_val.trans (hhEq.trans hu₂_val.symm))
    have hD2_eq : D₂.disc.core ⟨q₁, ball_subset_closedBall hq₁.1⟩ =
        D₂.disc.core ⟨q₂, ball_subset_closedBall hq₂.1⟩ := by
      rw [← hu₁_eq, hu12, hu₂_eq]
    obtain ⟨r, e, V, hr_pos, _, he_max, hV_open, hm_V, hV_src, hV_horiz⟩ :=
      hhoriz_of_unique D₁ D₂ hRng u₁ hu₁_open hu₁_uniq
    have hfev : ∀ q ∈ U₂, discCoreMap4D D₂.disc q = D₁.disc.core u₁ →
        ∀ᶠ q' in 𝓝 q, (euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))).2 = 0 := fun q hq hqm => by
      filter_upwards [(hD2_core_sm.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hqm.symm ▸ hm_V))),
        Metric.isOpen_ball.mem_nhds hq.1] with q' hq'_V hq'_open
      exact (hV_horiz _ ⟨hq'_V, ⟨⟨q', ball_subset_closedBall hq'_open⟩, smoothCap_core_eq_discCoreMap4D D₂.disc _⟩⟩).2.1
    have hq1m : discCoreMap4D D₂.disc q₁ = D₁.disc.core u₁ :=
      (smoothCap_core_eq_discCoreMap4D D₂.disc ⟨q₁, ball_subset_closedBall hq₁.1⟩).symm.trans hu₁_eq.symm
    have hq2m : discCoreMap4D D₂.disc q₂ = D₁.disc.core u₁ :=
      (smoothCap_core_eq_discCoreMap4D D₂.disc ⟨q₂, ball_subset_closedBall hq₂.1⟩).symm.trans (hD2_eq.symm.trans hu₁_eq.symm)
    have hzero := manifoldTransverseSign4D_eq_zero_of_both_horiz orient he_max hD2_core_sm hD2_core_sm
      (hq1m.trans hq2m.symm) (hq1m.symm ▸ hV_src hm_V) (hfev q₁ hq₁ hq1m) (hfev q₂ hq₂ hq2m)
    exact hD2_tr ⟨q₁, ball_subset_closedBall hq₁.1⟩ ⟨q₂, ball_subset_closedBall hq₂.1⟩
      (fun h => hne (congrArg Subtype.val h)) hD2_eq hzero
  -- Smoothness, local agreement `D₂ =ᶠ D₁ ∘ h`, and bijective differential of `h` on `U₂`:
  have hh_local : ∀ q ∈ U₂,
      ContDiffAt ℝ ∞ h q ∧
      (discCoreMap4D D₂.disc =ᶠ[𝓝 q] discCoreMap4D D₁.disc ∘ h) ∧
      Function.Bijective (fderiv ℝ h q) := by
    intro q hq
    obtain ⟨u₀, hu₀_val, hu₀_open, hu₀_eq, hu₀_uniq⟩ := hh_spec q hq
    obtain ⟨r, e, V, hr_pos, h2r_open, he_max, hV_open, hm_V, hV_src, hV_horiz⟩ :=
      hhoriz_of_unique D₁ D₂ hRng u₀ hu₀_open hu₀_uniq
    have hqm : discCoreMap4D D₂.disc q = D₁.disc.core u₀ :=
      (smoothCap_core_eq_discCoreMap4D D₂.disc ⟨q, ball_subset_closedBall hq.1⟩).symm.trans hu₀_eq.symm
    have hev_all : ∀ᶠ q' in 𝓝 q,
        h q' = (euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))).1 ∧
        (euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))).2 = 0 ∧
        discCoreMap4D D₂.disc q' = discCoreMap4D D₁.disc (h q') := by
      filter_upwards [hU2_open.mem_nhds hq,
        hD2_core_sm.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hqm.symm ▸ hm_V))] with q' hq'_U2 hq'_V
      have hhor := hV_horiz (discCoreMap4D D₂.disc q')
        ⟨hq'_V, ⟨⟨q', ball_subset_closedBall hq'_U2.1⟩, smoothCap_core_eq_discCoreMap4D D₂.disc _⟩⟩
      let u' : ClosedD2 := ⟨(euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))).1,
        ball_subset_closedBall (h2r_open (Metric.ball_subset_ball (by linarith) hhor.1))⟩
      obtain ⟨u_ch, huch_val, _, huch_eq, huch_uniq⟩ := hh_spec q' hq'_U2
      have hu'_eq : D₁.disc.core u' = D₁.disc.core u_ch := by
        rw [smoothCap_core_eq_discCoreMap4D D₁.disc u', ← hhor.2.2,
          ← smoothCap_core_eq_discCoreMap4D D₂.disc ⟨q', ball_subset_closedBall hq'_U2.1⟩, huch_eq]
      have hsame : u' = u_ch := huch_uniq u' hu'_eq
      have hhq' : h q' = (euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))).1 := by
        rw [← huch_val, ← hsame]
      exact ⟨hhq', hhor.2.1, hhq' ▸ hhor.2.2⟩
    have hev_h : h =ᶠ[𝓝 q] fun q' => (euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))).1 :=
      hev_all.mono fun _ h => h.1
    have hev_comp : discCoreMap4D D₂.disc =ᶠ[𝓝 q] discCoreMap4D D₁.disc ∘ h :=
      hev_all.mono fun _ h => h.2.2
    have heD2_cd : ContDiffAt ℝ ∞ (e ∘ discCoreMap4D D₂.disc) q :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_source.mem_nhds (hqm.symm ▸ hV_src hm_V))).comp q hD2_core_sm.contMDiffAt)
    have hh_cd : ContDiffAt ℝ ∞ h q :=
      (euc4FstCLM.contDiff.contDiffAt.comp q heD2_cd).congr_of_eventuallyEq hev_h
    -- Bijectivity of `fderiv ℝ h q`: since `e ∘ D₂.core =ᶠ (h, 0)` near `q` and `D₂.bij_fderiv` gives injective core differential!
    have hev_eD2 : (e ∘ discCoreMap4D D₂.disc) =ᶠ[𝓝 q] fun q' => euc2ProdToEuc4 (h q', 0) :=
      hev_all.mono fun q' h' => by
        change e (discCoreMap4D D₂.disc q') = euc2ProdToEuc4 (h q', 0)
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (e (discCoreMap4D D₂.disc q'))]
        exact congrArg euc2ProdToEuc4 (Prod.ext h'.1.symm h'.2.1)
    have hinj_eD2 : Function.Injective (fderiv ℝ (e ∘ discCoreMap4D D₂.disc) q) := by
      let ch := chartAt Euc4 (discCoreMap4D D₂.disc q)
      have hq_cl : q ∈ ClosedD2 := ball_subset_closedBall hq.1
      have hbij_ext := D₂.bij_fderiv (⟨q, hq_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hch_src : discCoreMap4D D₂.disc q ∈ ch.source := mem_chart_source _ _
      have he_src : discCoreMap4D D₂.disc q ∈ e.source := hqm.symm ▸ hV_src hm_V
      have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ch.symm) (ch (discCoreMap4D D₂.disc q)) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds (by simpa [ch.left_inv hch_src] using he_src))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ch.open_target.mem_nhds (ch.map_source hch_src)))
      have htrans_inv_cd : ContDiffAt ℝ ∞ (ch ∘ e.symm) (e (discCoreMap4D D₂.disc q)) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_source.mem_nhds (by simpa [e.left_inv he_src] using hch_src))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
              (e.open_target.mem_nhds (e.map_source he_src)))
      have htrans_bij : Function.Bijective (fderiv ℝ (e ∘ ch.symm) (ch (discCoreMap4D D₂.disc q))) := by
        have hcomp_id : ((ch ∘ e.symm) ∘ (e ∘ ch.symm)) =ᶠ[𝓝 (ch (discCoreMap4D D₂.disc q))] id := by
          have hO : IsOpen (ch.target ∩ ch.symm ⁻¹' e.source) :=
            ch.continuousOn_symm.isOpen_inter_preimage ch.open_target e.open_source
          filter_upwards [hO.mem_nhds ⟨ch.map_source hch_src, by simpa [ch.left_inv hch_src] using he_src⟩] with z hz
          simp only [Function.comp_apply, id_eq, e.left_inv hz.2, ch.right_inv hz.1]
        have hchain : (fderiv ℝ (ch ∘ e.symm) (e (discCoreMap4D D₂.disc q))).comp
            (fderiv ℝ (e ∘ ch.symm) (ch (discCoreMap4D D₂.disc q))) = ContinuousLinearMap.id ℝ Euc4 := by
          have hval : (e ∘ ch.symm) (ch (discCoreMap4D D₂.disc q)) = e (discCoreMap4D D₂.disc q) := by
            simp [ch.left_inv hch_src]
          rw [← hval, ← fderiv_comp _ (hval ▸ htrans_inv_cd.differentiableAt (by simp))
            (htrans_cd.differentiableAt (by simp)), hcomp_id.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (e ∘ ch.symm) (ch (discCoreMap4D D₂.disc q))) := fun v₁ v₂ hv => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hchain
          have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hchain
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
          rw [← h1, hv, h2]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hch_ext_diff : DifferentiableAt ℝ (ch ∘ D₂.disc.extMap) (euc2ProdToEuc4 (q, 0)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_source.mem_nhds hch_src)).comp (euc2ProdToEuc4 (q, 0))
            D₂.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
      have hemb_inj : Function.Injective emb := fun v₁ v₂ hv => by
        have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hv
        simpa [emb, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hev_ch : (e ∘ discCoreMap4D D₂.disc) =ᶠ[𝓝 q] ((e ∘ ch.symm) ∘ (ch ∘ D₂.disc.extMap)) ∘ emb := by
        filter_upwards [hD2_core_sm.continuous.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds hch_src)] with q' hq'
        have hq'' : D₂.disc.extMap (euc2ProdToEuc4 (q', 0)) ∈ ch.source := hq'
        change e (D₂.disc.extMap (euc2ProdToEuc4 (q', 0))) =
          e (ch.symm (ch (D₂.disc.extMap (euc2ProdToEuc4 (q', 0)))))
        rw [ch.left_inv hq'']
      have hcomp_diff : DifferentiableAt ℝ ((e ∘ ch.symm) ∘ (ch ∘ D₂.disc.extMap)) (emb q) :=
        (htrans_cd.differentiableAt (by simp)).comp (emb q) hch_ext_diff
      rw [hev_ch.fderiv_eq, fderiv_comp q hcomp_diff emb.differentiableAt,
        fderiv_comp (emb q) (htrans_cd.differentiableAt (by simp)) hch_ext_diff, emb.hasFDerivAt.fderiv]
      have hval_ext : (ch ∘ D₂.disc.extMap) (emb q) = ch (discCoreMap4D D₂.disc q) := rfl
      have hbij_ext' : Function.Bijective (fderiv ℝ (ch ∘ D₂.disc.extMap) (emb q)) := hbij_ext
      exact (htrans_bij.1.comp (hbij_ext'.1.comp hemb_inj))
    have hfd_eD2 : fderiv ℝ (e ∘ discCoreMap4D D₂.disc) q =
        (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp (fderiv ℝ h q) := by
      rw [hev_eD2.fderiv_eq]
      let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
      have heq : (fun q' : Euc 2 => euc2ProdToEuc4 (h q', 0)) = emb ∘ h := rfl
      rw [heq, fderiv_comp q emb.differentiableAt (hh_cd.differentiableAt (by simp)), emb.hasFDerivAt.fderiv]
    have hinj_h : Function.Injective (fderiv ℝ h q) := fun v₁ v₂ hv => by
      apply hinj_eD2
      rw [hfd_eD2]
      simp only [ContinuousLinearMap.comp_apply, hv]
    exact ⟨hh_cd, hev_comp, ⟨hinj_h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_h⟩⟩
  have hh_cdOn : ContDiffOn ℝ ∞ h U₂ := fun q hq => (hh_local q hq).1.contDiffWithinAt
  -- Constant Jacobian determinant sign `ε_cz ∈ {1, -1}` across connected `U₂`:
  have hU2_nonempty : U₂.Nonempty := by
    have hinf : U₂.Infinite :=
      ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image
        (f := fun t : ℝ => WithLp.toLp 2 ![t, 0])
        (fun a _ b _ h => by simpa using congrArg (fun z : Euc 2 => z 0) h)).mono
        (by
          rintro _ ⟨t, ht, rfl⟩
          rw [mem_ball_zero_iff]
          have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ^ 2 = t ^ 2 := by rw [euc2_norm_sq_expand]; simp
          have h1 : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ = t := by
            nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ)]), ht.1]
          rw [h1]; exact ht.2) |>.sdiff hF2_fin
    exact hinf.nonempty
  obtain ⟨q₀, hq₀⟩ := hU2_nonempty
  have hdet_ne : ∀ q ∈ U₂, LinearMap.det (fderiv ℝ h q).toLinearMap ≠ 0 := fun q hq =>
    asym_det_ne_zero_of_bijective_euc2 (hh_local q hq).2.2
  have hconst_sign : ∃ ε_cz : ℤ, (ε_cz = 1 ∨ ε_cz = -1) ∧
      ∀ q ∈ U₂, (if 0 < LinearMap.det (fderiv ℝ h q).toLinearMap then (1 : ℤ) else -1) = ε_cz := by
    rcases lt_or_gt_of_ne (hdet_ne q₀ hq₀) with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun q hq => ?_⟩
      have hlt := det_fderiv_neg_on_preconnected hU2_open hU2_conn hh_cdOn
        (fun x hx => (hh_local x hx).2.2) hq₀ hneg q hq
      exact ite_eq_right (not_lt.mpr hlt.le)
    · refine ⟨1, Or.inl rfl, fun q hq => ?_⟩
      have hgt := det_fderiv_pos_on_preconnected hU2_open hU2_conn hh_cdOn
        (fun x hx => (hh_local x hx).2.2) hq₀ hpos q hq
      exact ite_eq_left hgt
  obtain ⟨ε_cz, hε_pm, hε_eq⟩ := hconst_sign
  -- Every self-DP image `m ∈ P₁` is ALSO a self-DP image of `D₂`:
  have hP1_dp_D2 : ∀ m ∈ P₁, ∃ x y : ClosedD2, x ≠ y ∧ D₂.disc.core x = m ∧ D₂.disc.core y = m := by
    rintro m ⟨⟨x₁, x₂⟩, ⟨hx12, hEq12⟩, rfl⟩
    have hmem2 : D₁.disc.core x₁ ∈ range D₂.disc.core := hRng.symm ▸ ⟨x₁, rfl⟩
    rcases hmem2 with ⟨q₀, hq₀⟩
    by_contra hno
    push Not at hno
    have hq₀_uniq : ∀ q : ClosedD2, D₂.disc.core q = D₂.disc.core q₀ → q = q₀ := fun q hq => by
      by_contra hne
      exact hno q q₀ hne (hq.trans hq₀) hq₀
    obtain ⟨hx1_open, hx2_open⟩ := smoothCap_core_dp_open D₁ hx12 hEq12
    have hq₀_nb : D₂.disc.core q₀ ∉ range b₂.map := by
      rw [hq₀, hBdy]
      exact smoothCap_core_not_mem_bdy_of_openD2 D₁ hx1_open
    have hq₀_open : (q₀ : Euc 2) ∈ OpenD2 := smoothCap_core_mem_openD2_of_not_bdy D₂ hq₀_nb
    obtain ⟨r, e, V, _, _, he_max, hV_open, hm_V, hV_src, hV_horiz⟩ :=
      hhoriz_of_unique D₂ D₁ hRng.symm q₀ hq₀_open hq₀_uniq
    have hfev : ∀ x : ClosedD2, (x : Euc 2) ∈ OpenD2 → D₁.disc.core x = D₂.disc.core q₀ →
        ∀ᶠ u in 𝓝 x.1, (euc4ToEuc2Prod (e (discCoreMap4D D₁.disc u))).2 = 0 := fun x hx_open hxm => by
      have hxm' : discCoreMap4D D₁.disc x.1 = D₂.disc.core q₀ :=
        (smoothCap_core_eq_discCoreMap4D D₁.disc x).symm.trans hxm
      filter_upwards [(hD1_core_sm.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hxm'.symm ▸ hm_V))),
        Metric.isOpen_ball.mem_nhds hx_open] with u hu_V hu_open
      exact (hV_horiz _ ⟨hu_V, ⟨⟨u, ball_subset_closedBall hu_open⟩, smoothCap_core_eq_discCoreMap4D D₁.disc _⟩⟩).2.1
    have hEq_core : discCoreMap4D D₁.disc x₁.1 = discCoreMap4D D₁.disc x₂.1 := by
      rw [← smoothCap_core_eq_discCoreMap4D D₁.disc x₁, ← smoothCap_core_eq_discCoreMap4D D₁.disc x₂]; exact hEq12
    have hsrc1 : discCoreMap4D D₁.disc x₁.1 ∈ e.source := by
      rw [← smoothCap_core_eq_discCoreMap4D D₁.disc x₁, ← hq₀]; exact hV_src hm_V
    have hzero := manifoldTransverseSign4D_eq_zero_of_both_horiz orient he_max hD1_core_sm hD1_core_sm
      hEq_core hsrc1 (hfev x₁ hx1_open hq₀.symm) (hfev x₂ hx2_open (hEq12.symm.trans hq₀.symm))
    exact hD1_tr x₁ x₂ hx12 hEq12 hzero
  exact ⟨h, ε_cz, hε_pm, hF1_fin, hF2_fin, hh_maps, hh_inj, hh_surj, hh_cdOn,
    fun q hq => (hh_local q hq).2.1,
    fun q hq => ⟨(hh_local q hq).1.differentiableAt (by simp), hdet_ne q hq, hε_eq q hq⟩,
    hP1_dp_D2⟩

end SimpleLocusRigidity

/-! ## Part 4 — Fixed-Boundary Balanced 2-Kink Insertion (`exists_cap_insert_balanced_2kink_4d`) -/

section Balanced2Kink

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def altBdy2KinkSign : Fin 2 → Bool := ![true, false]

private lemma altBdy2KinkSign_sum : OAIBridge.boolSignSum altBdy2KinkSign = 0 := by
  simp [OAIBridge.boolSignSum, altBdy2KinkSign, Fin.sum_univ_two]

private def altBdy2KinkBase : Euc4 → Euc4 := fun x =>
  complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkFramed altBdy2KinkSign (complexTwoToEuc4CLE_A8.symm x))

private lemma contDiff_altBdy2KinkBase : ContDiff ℝ ∞ altBdy2KinkBase :=
  complexTwoToEuc4CLE_A8.contDiff.comp
    ((OAIBridge.contDiff_multiKinkFramed altBdy2KinkSign).comp complexTwoToEuc4CLE_A8.symm.contDiff)

private lemma altBdy2KinkBase_outer {x : Euc4} (hx : (7 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖) :
    altBdy2KinkBase x = x := by
  dsimp only [altBdy2KinkBase]
  have h1 : complexTwoToEuc4CLE_A8.symm x =
      (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1, complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).2) := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod x]
    exact complexTwoToEuc4CLE_A8_symm_prod _ _
  rw [h1]
  have hge : (7 / 8 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1‖ := by
    simpa [complexToEuc2CLE_A8_symm_norm] using hx
  rw [OAIBridge.multiKinkFramed_outer altBdy2KinkSign hge, altBdy2KinkSign_sum, mul_zero,
    rotateNormal_circlePow_zero, complexTwoToEuc4CLE_A8_apply,
    complexToEuc2CLE_A8.apply_symm_apply, complexToEuc2CLE_A8.apply_symm_apply,
    euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma exists_altBdy2Kink_tube_and_bound :
    ∃ (ε_nv M_k : ℝ), 0 < ε_nv ∧ ε_nv ≤ 1 ∧ 1 ≤ M_k ∧
      (∀ u ∈ ClosedD2, ∀ w ∈ Metric.closedBall (0 : Euc 2) ε_nv,
        Function.Bijective (fderiv ℝ altBdy2KinkBase (euc2ProdToEuc4 (u, w))) ∧
        ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1‖ ≤ M_k ∧
        ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2‖ ≤ M_k) := by
  have hF₀_bij0 : ∀ u ∈ ClosedD2, Function.Bijective (fderiv ℝ altBdy2KinkBase (euc2ProdToEuc4 (u, 0))) := by
    intro u _
    have hcomp := complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
      (((OAIBridge.contDiff_multiKinkFramed altBdy2KinkSign).differentiable (by simp) _).hasFDerivAt.comp
        (euc2ProdToEuc4 (u, 0)) complexTwoToEuc4CLE_A8.symm.hasFDerivAt)
    change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ OAIBridge.multiKinkFramed altBdy2KinkSign ∘
      ⇑complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    rw [hcomp.fderiv, complexTwoToEuc4CLE_A8_symm_prod, map_zero]
    exact complexTwoToEuc4CLE_A8.bijective.comp
      ((OAIBridge.multiKinkFramed_fderiv_bijective altBdy2KinkSign _).comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hdet_cont : Continuous (fun x : Euc4 => LinearMap.det (fderiv ℝ altBdy2KinkBase x).toLinearMap) :=
    continuous_det_euc4_clm_A8.comp (contDiff_altBdy2KinkBase.continuous_fderiv (by simp))
  let U_nz : Set Euc4 := {x : Euc4 | LinearMap.det (fderiv ℝ altBdy2KinkBase x).toLinearMap ≠ 0}
  have hU_open : IsOpen U_nz := isOpen_ne.preimage hdet_cont
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc 2)})
  have hK0_comp : IsCompact K0 :=
    ((isCompact_closedBall (0 : Euc 2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hK0_sub : K0 ⊆ U_nz := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    exact (bijective_iff_det_ne_zero_A8 _).mp (hF₀_bij0 u hu)
  obtain ⟨ρ, hρ, hthick⟩ := hK0_comp.exists_thickening_subset_open hU_open hK0_sub
  let ε_nv : ℝ := min (ρ / 2) 1
  have hε_pos : 0 < ε_nv := lt_min (half_pos hρ) zero_lt_one
  have hε_le1 : ε_nv ≤ 1 := min_le_right _ _
  let K_box : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ Metric.closedBall (0 : Euc 2) ε_nv)
  have hKbox_cpt : IsCompact K_box :=
    ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) ε_nv)).image
      euc2ProdToEuc4CLM.continuous
  obtain ⟨C, hC⟩ := hKbox_cpt.exists_bound_of_continuousOn contDiff_altBdy2KinkBase.continuous.continuousOn
  refine ⟨ε_nv, max 1 C, hε_pos, hε_le1, le_max_left _ _, fun u hu w hw => ?_⟩
  have hbij : Function.Bijective (fderiv ℝ altBdy2KinkBase (euc2ProdToEuc4 (u, w))) := by
    apply (bijective_iff_det_ne_zero_A8 _).mpr
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
      apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
    have hnw : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ = ‖w‖ := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w)), norm_nonneg w]
    rw [hnw]
    have hw_le : ‖w‖ ≤ ε_nv := mem_closedBall_zero_iff.mp hw
    have hε_le : ε_nv ≤ ρ / 2 := min_le_left _ _
    linarith
  have hnorm_le : ‖altBdy2KinkBase (euc2ProdToEuc4 (u, w))‖ ≤ C :=
    hC _ ⟨(u, w), ⟨hu, hw⟩, rfl⟩
  have hsq_split : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod]; ring
  have h1 : ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1‖ ≤ ‖altBdy2KinkBase (euc2ProdToEuc4 (u, w))‖ := by
    have hsq := hsq_split (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))
    nlinarith [norm_nonneg (euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1,
      norm_nonneg (altBdy2KinkBase (euc2ProdToEuc4 (u, w))),
      sq_nonneg ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2‖]
  have h2 : ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2‖ ≤ ‖altBdy2KinkBase (euc2ProdToEuc4 (u, w))‖ := by
    have hsq := hsq_split (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))
    nlinarith [norm_nonneg (euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2,
      norm_nonneg (altBdy2KinkBase (euc2ProdToEuc4 (u, w))),
      sq_nonneg ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1‖]
  exact ⟨hbij, h1.trans (hnorm_le.trans (le_max_right _ _)), h2.trans (hnorm_le.trans (le_max_right _ _))⟩

set_option maxHeartbeats 1600000 in
/-- **Fixed-Boundary Balanced 2-Kink Insertion (`exists_cap_insert_balanced_2kink_4d`)**:
Inserts one `+1` kink and one `-1` kink (`σ = ![true, false]`, `boolSignSum σ = 0`) inside an
arbitrarily small ball `B(u₀, 2 * ρ) ⊂ OpenD2` around any interior DP-free point `u₀` avoiding a
closed set `Z_avoid`:
- **Exact same boundary `b`** and identical framing outside `B(u₀, 2 * ρ)` (preserving any collar),
- **Stays 100% inside `range D.disc.framing` and `D.open`**,
- New points in `B(u₀, 2 * ρ)` avoid `Z_avoid`,
- Preserves `cap_sign`, `cap_finite`, `cap_no_triple`, AND `discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc`,
- **Guarantees `∃ x y : ClosedD2, x ≠ y ∧ D'.disc.core x = D'.disc.core y`**! -/
theorem exists_cap_insert_balanced_2kink_4d
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    {u₀ : Euc 2} (hu₀_open : u₀ ∈ OpenD2)
    (hu₀_nodp : ∀ v : ClosedD2, (v : Euc 2) ≠ u₀ →
      D.disc.core v ≠ D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩)
    {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    (hu₀_avoid : D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ ∉ Z_avoid) :
    ∃ (ρ : ℝ) (D' : SmoothCap4D b),
      0 < ρ ∧ ‖u₀‖ + 2 * ρ < 1 ∧
      (∀ p : StandardHandle, 2 * ρ ≤ ‖(p.1 : Euc 2) - u₀‖ → D'.disc.framing p = D.disc.framing p) ∧
      (∀ x : ClosedD2, ρ ≤ ‖(x : Euc 2) - u₀‖ → D'.disc.core x = D.disc.core x) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ ≤ ρ → D.disc.core x ∉ Z_avoid) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ < ρ → D'.disc.core x ∉ Z_avoid) ∧
      range D'.disc.framing ⊆ range D.disc.framing ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D'.disc.core x = D'.disc.core y → D'.disc.core x ≠ D'.disc.core z) ∧
      discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc ∧
      (∃ x y : ClosedD2, x ≠ y ∧ D'.disc.core x = D'.disc.core y) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨ε_nv, M_k, hεnv_pos, hεnv_le1, hMk_ge1, hBase_prop⟩ := exists_altBdy2Kink_tube_and_bound
  obtain ⟨r_D, e_D, hrD_pos, _, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D.disc D.bij_fderiv hu₀_open
  -- Separate `u₀` from all self-DPs of `D`, from `Z_avoid`, and from far core points `K_out`:
  let S_dp : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  have hu₀_not_Sdp : u₀ ∉ S_dp := by
    rintro ⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩
    exact hu₀_nodp c (fun h => hac (Subtype.ext h.symm)) hEq.symm
  obtain ⟨r_dp, hrdp_pos, hrdp_sub⟩ :=
    Metric.isOpen_iff.mp (hD_fin.image _).isClosed.isOpen_compl u₀ hu₀_not_Sdp
  let K_out : Set M := D.disc.core '' {v : ClosedD2 | r_D / 2 ≤ ‖(v : Euc 2) - u₀‖}
  have hKout_cl : IsClosed K_out :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      D.disc.core.continuous).isClosed
  have hu₀_not_Kout : D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ ∉ K_out := by
    rintro ⟨v, hv, hEq⟩
    by_cases hvu : (v : Euc 2) = u₀
    · change r_D / 2 ≤ ‖(v : Euc 2) - u₀‖ at hv
      rw [hvu, sub_self, norm_zero] at hv; linarith
    · exact hu₀_nodp v hvu hEq
  let O_good : Set M := Z_avoidᶜ ∩ K_outᶜ
  have hOgood_open : IsOpen O_good := hZ_closed.isOpen_compl.inter hKout_cl.isOpen_compl
  have hu₀_Ogood : D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ O_good := by
    have h0 : D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ :=
      D.disc.extMap_eq (⟨u₀, ball_subset_closedBall hu₀_open⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h0]
    exact ⟨hu₀_avoid, hu₀_not_Kout⟩
  obtain ⟨r_good, hrgood_pos, hrgood_sub⟩ :=
    Metric.isOpen_iff.mp (hOgood_open.preimage D.disc.contMDiff_extMap.continuous)
      (euc2ProdToEuc4 (u₀, 0)) hu₀_Ogood
  have hu₀_lt1 : ‖u₀‖ < 1 := mem_ball_zero_iff.mp hu₀_open
  let R_lim : ℝ := min (min r_D (r_good / 2)) (min (r_dp / 2) (min (1 - ‖u₀‖) (1 / 2)))
  have hRlim_pos : 0 < R_lim :=
    lt_min (lt_min hrD_pos (half_pos hrgood_pos)) (lt_min (half_pos hrdp_pos) (lt_min (sub_pos.mpr hu₀_lt1) (by norm_num)))
  let ρ : ℝ := R_lim / (4 * M_k)
  have hρ_pos : 0 < ρ := by positivity
  have h2Mkρ_lt : 2 * M_k * ρ < R_lim := by
    have h1 : 2 * M_k * ρ = R_lim / 2 := by dsimp only [ρ]; field_simp [(by positivity : (0 : ℝ) < M_k).ne']; ring
    linarith
  have hρ_Mk_lt_rD : M_k * ρ < r_D :=
    lt_of_lt_of_le (by nlinarith) ((min_le_left _ _).trans (min_le_left _ _))
  have h2ρ_Mk_lt_rgood : 2 * M_k * ρ < r_good / 2 :=
    lt_of_lt_of_le h2Mkρ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have h2ρ_lt_rdp : 2 * ρ < r_dp / 2 :=
    lt_of_lt_of_le (by nlinarith) ((min_le_right _ _).trans (min_le_left _ _))
  have h2ρ_u₀_lt1 : ‖u₀‖ + 2 * ρ < 1 := by
    have h1 : R_lim ≤ 1 - ‖u₀‖ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    nlinarith
  have hMkρ_u₀_lt1 : ‖u₀‖ + M_k * ρ < 1 := by
    have h1 : R_lim ≤ 1 - ‖u₀‖ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    nlinarith
  have hMkρ_lt1 : M_k * ρ < 1 := by
    have h1 : R_lim ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    nlinarith
  -- Smooth normal squeeze `ψ_w(u)` and local 2-kink map `K_mod`:
  let ε_sq : ℝ := min (ρ * ε_nv) (1 / 2)
  have hεsq_pos : 0 < ε_sq := lt_min (mul_pos hρ_pos hεnv_pos) (by norm_num)
  have hεsq_le_half : ε_sq ≤ 1 / 2 := min_le_right _ _
  have hεsq_le_ρ : ε_sq ≤ ρ * ε_nv := min_le_left _ _
  let ψ_w : Euc 2 → ℝ := fun u =>
    ε_sq + (1 - ε_sq) * Real.smoothTransition ((‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))
  have hψw_cd : ContDiff ℝ ∞ ψ_w := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u - u₀‖ ^ 2) := by
      have heq : (fun u : Euc 2 => ‖u - u₀‖ ^ 2) = fun u => (u 0 - u₀ 0) ^ 2 + (u 1 - u₀ 1) ^ 2 := by
        funext u; rw [euc2_norm_sq_expand]; simp
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    have ht : ContDiff ℝ ∞ (fun u : Euc 2 => (‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2)) :=
      (hsq.sub contDiff_const).div_const _
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp ht))
  have hψw_bounds : ∀ u : Euc 2, ε_sq ≤ ψ_w u ∧ ψ_w u ≤ 1 := fun u => by
    dsimp only [ψ_w]
    have h0 := Real.smoothTransition.nonneg ((‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))
    constructor <;> nlinarith
  have hψw_in : ∀ u : Euc 2, ‖u - u₀‖ ≤ ρ → ψ_w u = ε_sq := fun u hu => by
    dsimp only [ψ_w]
    have hle : (‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - u₀)]) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hψw_out : ∀ u : Euc 2, 2 * ρ ≤ ‖u - u₀‖ → ψ_w u = 1 := fun u hu => by
    dsimp only [ψ_w]
    have hge : 1 ≤ (‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2) := by
      rw [one_le_div (by positivity : (0 : ℝ) < 3 * ρ ^ 2)]; nlinarith [norm_nonneg (u - u₀)]
    rw [Real.smoothTransition.one_of_one_le hge]; ring
  let S_w : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ψ_w (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  have hSw_cd : ContDiff ℝ ∞ S_w :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk ((hψw_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hSw_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ S_w z) := fun z => by
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    have h1 : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).1) euc4FstCLM z := euc4FstCLM.hasFDerivAt
    have hψd : HasFDerivAt (ψ_w ∘ fun x : Euc4 => (euc4ToEuc2Prod x).1)
        ((fderiv ℝ ψ_w u).comp euc4FstCLM) z :=
      (hψw_cd.differentiable (by simp) u).hasFDerivAt.comp z h1
    have h2 := hψd.smul euc4SndCLM.hasFDerivAt
    have hfd := (euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)).fderiv
    have hSw_eq : S_w = euc2ProdToEuc4CLM ∘
        fun x : Euc4 => ((euc4ToEuc2Prod x).1, ((ψ_w ∘ fun y => (euc4ToEuc2Prod y).1) • (euc4SndCLM : Euc4 → Euc 2)) x) :=
      rfl
    have hinj : Function.Injective (fderiv ℝ S_w z) := fun v₁ v₂ hv => by
      rw [hSw_eq, hfd] at hv
      have hpr : (euc4FstCLM v₁, ((ψ_w u • euc4SndCLM + ((fderiv ℝ ψ_w u).comp euc4FstCLM).smulRight w) v₁)) =
          (euc4FstCLM v₂, ((ψ_w u • euc4SndCLM + ((fderiv ℝ ψ_w u).comp euc4FstCLM).smulRight w) v₂)) :=
        euc4ProdCLE.symm.injective hv
      have hf1 : (euc4ToEuc2Prod v₁).1 = (euc4ToEuc2Prod v₂).1 := (Prod.mk.inj hpr).1
      have hf2 := (Prod.mk.inj hpr).2
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        smul_apply] at hf2
      have hψ12 : (fderiv ℝ ψ_w u) (euc4FstCLM v₁) = (fderiv ℝ ψ_w u) (euc4FstCLM v₂) :=
        congrArg (fderiv ℝ ψ_w u) hf1
      rw [hψ12] at hf2
      have hsm : ψ_w u • euc4SndCLM v₁ = ψ_w u • euc4SndCLM v₂ := add_right_cancel hf2
      have hpos : 0 < ψ_w u := lt_of_lt_of_le hεsq_pos (hψw_bounds u).1
      have hs12 : (euc4ToEuc2Prod v₁).2 = (euc4ToEuc2Prod v₂).2 :=
        smul_right_injective (Euc 2) hpos.ne' hsm
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v₁, ← euc2ProdToEuc4_euc4ToEuc2Prod v₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf1 hs12)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let z₀4 : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let K_mod : Euc4 → Euc4 := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - u₀‖ < ρ then
      z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (z - z₀4))
    else z
  have hKmod_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u₀‖ < ρ →
      K_mod z = z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (z - z₀4)) := fun z hz => by simp [K_mod, hz]
  have hKmod_out : ∀ z : Euc4, (7 / 8 : ℝ) * ρ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ → K_mod z = z := fun z hz => by
    dsimp only [K_mod]
    split_ifs with hlt
    · have h1 : (euc4ToEuc2Prod (ρ⁻¹ • (z - z₀4))).1 = ρ⁻¹ • ((euc4ToEuc2Prod z).1 - u₀) := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod, z₀4, euc2ProdToEuc4]
      have h78 : (7 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod (ρ⁻¹ • (z - z₀4))).1‖ := by
        rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos, ← div_eq_inv_mul,
          le_div_iff₀ hρ_pos]
        exact hz
      rw [altBdy2KinkBase_outer h78, smul_inv_smul₀ hρ_pos.ne', add_sub_cancel]
    · rfl
  have hKmod_cd : ContDiff ℝ ∞ K_mod := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - u₀‖ < ρ
    · have hO : IsOpen {x : Euc4 | ‖(euc4ToEuc2Prod x).1 - u₀‖ < ρ} :=
        isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const
      have hcd : ContDiff ℝ ∞ (fun x : Euc4 => z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (x - z₀4))) :=
        contDiff_const.add ((contDiff_const_smul ρ).comp
          (contDiff_altBdy2KinkBase.comp ((contDiff_const_smul ρ⁻¹).comp (contDiff_id.sub contDiff_const))))
      exact hcd.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hlt) hKmod_in)
    · have hgt : (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod z).1 - u₀‖ := by linarith [not_lt.mp hlt]
      have hO : IsOpen {x : Euc4 | (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod x).1 - u₀‖} :=
        isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      exact contDiff_id.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hgt) fun x hx => hKmod_out x hx.le)
  -- Check `K_mod (S_w (handleToEuc4 p))` lands in `StandardHandle` (and inside `OpenD2 × ClosedD2` for `p.1 ∈ OpenD2`) and is a local diffeo:
  have hKS_handle : ∀ p : StandardHandle,
      ∃ q : StandardHandle, K_mod (S_w (handleToEuc4 p)) = handleToEuc4 q ∧
        ((p.1 : Euc 2) ∈ OpenD2 → (q.1 : Euc 2) ∈ OpenD2) ∧
        (‖(p.1 : Euc 2) - u₀‖ < ρ →
          ‖(q.1 : Euc 2) - u₀‖ < r_D ∧ ‖(q.2 : Euc 2)‖ < r_D ∧
          D.disc.extMap (handleToEuc4 q) ∈ O_good) := by
    intro p
    have hS_val : S_w (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ψ_w p.1.1 • p.2.1) := by
      dsimp only [S_w, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hS_fst : (euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 = p.1.1 := by
      rw [hS_val, euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases hlt : ‖(p.1 : Euc 2) - u₀‖ < ρ
    · have hψ : ψ_w p.1.1 = ε_sq := hψw_in p.1.1 hlt.le
      have harg : ρ⁻¹ • (S_w (handleToEuc4 p) - z₀4) =
          euc2ProdToEuc4 (ρ⁻¹ • (p.1.1 - u₀), ρ⁻¹ • (ε_sq • p.2.1)) := by
        rw [hS_val, hψ]
        ext i; fin_cases i <;>
          simp [z₀4, euc2ProdToEuc4, mul_sub]
      have hu'_cl : ρ⁻¹ • (p.1.1 - u₀) ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos,
          ← div_eq_inv_mul, div_le_one hρ_pos]; exact hlt.le
      have hw'_cl : ρ⁻¹ • (ε_sq • p.2.1) ∈ Metric.closedBall (0 : Euc 2) ε_nv := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos hρ_pos, abs_of_pos hεsq_pos]
        have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        have h1 : ρ⁻¹ * ε_sq ≤ ε_nv := by
          rw [← div_eq_inv_mul, div_le_iff₀ hρ_pos]; linarith [hεsq_le_ρ]
        nlinarith [norm_nonneg (p.2 : Euc 2), hεnv_pos, inv_pos.mpr hρ_pos]
      have hbp := hBase_prop _ hu'_cl _ hw'_cl
      set res := altBdy2KinkBase (euc2ProdToEuc4 (ρ⁻¹ • (p.1.1 - u₀), ρ⁻¹ • (ε_sq • p.2.1)))
      have hK_eq : K_mod (S_w (handleToEuc4 p)) =
          euc2ProdToEuc4 (u₀ + ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2) := by
        rw [hKmod_in _ (hS_fst.symm ▸ hlt), harg]
        change z₀4 + ρ • res = _
        ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, euc4ToEuc2Prod]
      have hq1_lt : ‖u₀ + ρ • (euc4ToEuc2Prod res).1‖ < 1 := by
        have htri := norm_add_le u₀ (ρ • (euc4ToEuc2Prod res).1)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos] at htri
        nlinarith [hbp.2.1, hMkρ_u₀_lt1]
      have hq2_lt : ‖ρ • (euc4ToEuc2Prod res).2‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [hbp.2.2, hMkρ_lt1]
      let q : StandardHandle := (⟨u₀ + ρ • (euc4ToEuc2Prod res).1, mem_closedBall_zero_iff.mpr hq1_lt.le⟩,
        ⟨ρ • (euc4ToEuc2Prod res).2, mem_closedBall_zero_iff.mpr hq2_lt.le⟩)
      refine ⟨q, hK_eq, fun _ => mem_ball_zero_iff.mpr hq1_lt, fun _ => ?_⟩
      have hd1 : ‖(q.1 : Euc 2) - u₀‖ < r_D := by
        change ‖u₀ + ρ • (euc4ToEuc2Prod res).1 - u₀‖ < r_D
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [hbp.2.1, hρ_Mk_lt_rD]
      have hd2 : ‖(q.2 : Euc 2)‖ < r_D := by
        change ‖ρ • (euc4ToEuc2Prod res).2‖ < r_D
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [hbp.2.2, hρ_Mk_lt_rD]
      have hgood : D.disc.extMap (handleToEuc4 q) ∈ O_good := by
        apply hrgood_sub
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : handleToEuc4 q - euc2ProdToEuc4 (u₀, 0) =
            euc2ProdToEuc4 (ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2) := by
          ext i; fin_cases i <;> simp [q, handleToEuc4, euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2)‖ ^ 2 =
            ‖ρ • (euc4ToEuc2Prod res).1‖ ^ 2 + ‖ρ • (euc4ToEuc2Prod res).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]; ring
        have hle1 : ‖ρ • (euc4ToEuc2Prod res).1‖ ≤ M_k * ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [hbp.2.1]
        have hle2 : ‖ρ • (euc4ToEuc2Prod res).2‖ ≤ M_k * ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [hbp.2.2]
        nlinarith [hsq, hle1, hle2, h2ρ_Mk_lt_rgood,
          norm_nonneg (euc2ProdToEuc4 (ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2)),
          norm_nonneg (ρ • (euc4ToEuc2Prod res).1), norm_nonneg (ρ • (euc4ToEuc2Prod res).2)]
      exact ⟨hd1, hd2, hgood⟩
    · have hge : (7 / 8 : ℝ) * ρ ≤ ‖(euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 - u₀‖ := by
        rw [hS_fst]; linarith [not_lt.mp hlt]
      have hK_eq : K_mod (S_w (handleToEuc4 p)) = euc2ProdToEuc4 (p.1.1, ψ_w p.1.1 • p.2.1) := by
        rw [hKmod_out _ hge, hS_val]
      have hq2_cl : ψ_w p.1.1 • p.2.1 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hεsq_pos (hψw_bounds p.1.1).1)]
        nlinarith [(hψw_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
      exact ⟨(p.1, ⟨ψ_w p.1.1 • p.2.1, hq2_cl⟩), hK_eq, fun ho => ho, fun h => absurd h hlt⟩
  let extM : Euc4 → M := fun z => D.disc.extMap (K_mod (S_w z))
  have hextM_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM :=
    D.disc.contMDiff_extMap.comp (hKmod_cd.comp hSw_cd).contMDiff
  have hextM_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, hq_eq, _, _⟩ := hKS_handle p
    let c := chartAt Euc4 (extM (handleToEuc4 p))
    have hc_eq : c = chartAt Euc4 (D.disc.extMap (handleToEuc4 q)) := by
      dsimp only [c, extM]; rw [hq_eq]
    have hD_diff : DifferentiableAt ℝ (c ∘ D.disc.extMap) (K_mod (S_w (handleToEuc4 p))) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (K_mod (S_w (handleToEuc4 p)))
          D.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hK_bij : Function.Bijective (fderiv ℝ K_mod (S_w (handleToEuc4 p))) := by
      have hS_fst : (euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 = p.1.1 := by
        simp [S_w, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      by_cases hlt : ‖(p.1 : Euc 2) - u₀‖ < ρ
      · have hO : IsOpen {x : Euc4 | ‖(euc4ToEuc2Prod x).1 - u₀‖ < ρ} :=
          isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const
        have hev : K_mod =ᶠ[𝓝 (S_w (handleToEuc4 p))] fun x => z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (x - z₀4)) :=
          Filter.eventually_of_mem (hO.mem_nhds (by change ‖(euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 - u₀‖ < ρ; rwa [hS_fst])) hKmod_in
        rw [hev.fderiv_eq]
        let f_in : Euc4 → Euc4 := fun x => ρ⁻¹ • (x - z₀4)
        let f_out : Euc4 → Euc4 := fun y => z₀4 + ρ • y
        have hd_in : HasFDerivAt f_in (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc4) (S_w (handleToEuc4 p)) :=
          ((hasFDerivAt_id _).sub_const z₀4).const_smul ρ⁻¹
        have hd_out : HasFDerivAt f_out (ρ • ContinuousLinearMap.id ℝ Euc4) (altBdy2KinkBase (f_in (S_w (handleToEuc4 p)))) :=
          ((hasFDerivAt_id _).const_smul ρ).const_add z₀4
        have hcomp := (hd_out.comp (S_w (handleToEuc4 p))
          (((contDiff_altBdy2KinkBase.differentiable (by simp) _).hasFDerivAt).comp (S_w (handleToEuc4 p)) hd_in)).fderiv
        change Function.Bijective (fderiv ℝ (f_out ∘ altBdy2KinkBase ∘ f_in) (S_w (handleToEuc4 p)))
        rw [hcomp]
        have hψ : ψ_w p.1.1 = ε_sq := hψw_in p.1.1 hlt.le
        have hS_val : S_w (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ε_sq • p.2.1) := by
          dsimp only [S_w, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hψ]
        have harg : f_in (S_w (handleToEuc4 p)) =
            euc2ProdToEuc4 (ρ⁻¹ • (p.1.1 - u₀), ρ⁻¹ • (ε_sq • p.2.1)) := by
          dsimp only [f_in]; rw [hS_val]
          ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, mul_sub]
        have hu'_cl : ρ⁻¹ • (p.1.1 - u₀) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos,
            ← div_eq_inv_mul, div_le_one hρ_pos]; exact hlt.le
        have hw'_cl : ρ⁻¹ • (ε_sq • p.2.1) ∈ Metric.closedBall (0 : Euc 2) ε_nv := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_inv, abs_of_pos hρ_pos, abs_of_pos hεsq_pos]
          have h1 : ρ⁻¹ * ε_sq ≤ ε_nv := by rw [← div_eq_inv_mul, div_le_iff₀ hρ_pos]; linarith [hεsq_le_ρ]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2), hεnv_pos, inv_pos.mpr hρ_pos]
        have hbij_b : Function.Bijective (fderiv ℝ altBdy2KinkBase (f_in (S_w (handleToEuc4 p)))) := by
          rw [harg]; exact (hBase_prop _ hu'_cl _ hw'_cl).1
        have hbij_smul : ∀ {s : ℝ}, s ≠ 0 → Function.Bijective (s • ContinuousLinearMap.id ℝ Euc4) := fun {s} hs =>
          ⟨fun a b h => smul_right_injective Euc4 hs h,
           fun y => ⟨s⁻¹ • y, by
             change s • (s⁻¹ • y) = y
             rw [smul_smul, mul_inv_cancel₀ hs, one_smul]⟩⟩
        exact (hbij_smul hρ_pos.ne').comp (hbij_b.comp (hbij_smul (inv_ne_zero hρ_pos.ne')))
      · have hgt : (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 - u₀‖ := by
          rw [hS_fst]; linarith [not_lt.mp hlt]
        have hO : IsOpen {x : Euc4 | (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod x).1 - u₀‖} :=
          isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
        have hev : K_mod =ᶠ[𝓝 (S_w (handleToEuc4 p))] id :=
          Filter.eventually_of_mem (hO.mem_nhds hgt) fun x hx => hKmod_out x hx.le
        rw [hev.fderiv_eq, fderiv_id]
        exact Function.bijective_id
    have hc_comp : c ∘ extM = (c ∘ D.disc.extMap) ∘ (K_mod ∘ S_w) := rfl
    rw [hc_comp, fderiv_comp (handleToEuc4 p) hD_diff ((hKmod_cd.comp hSw_cd).differentiable (by simp) _),
      fderiv_comp (handleToEuc4 p) (hKmod_cd.differentiable (by simp) _) (hSw_cd.differentiable (by simp) _)]
    have hD_bij_q : Function.Bijective (fderiv ℝ (c ∘ D.disc.extMap) (K_mod (S_w (handleToEuc4 p)))) := by
      rw [hq_eq, hc_eq]; exact D.bij_fderiv q
    exact hD_bij_q.comp (hK_bij.comp (hSw_bij (handleToEuc4 p)))
  have hfr_out : ∀ p : StandardHandle, 2 * ρ ≤ ‖(p.1 : Euc 2) - u₀‖ →
      extM (handleToEuc4 p) = D.disc.framing p := fun p hp => by
    dsimp only [extM]
    have hS : S_w (handleToEuc4 p) = handleToEuc4 p := by
      simp [S_w, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hψw_out p.1.1 hp]
    rw [hS, hKmod_out _ (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith), D.disc.extMap_eq]
  let hD'_disc : CInfFramedDisc b :=
    { framing := ⟨fun p => extM (handleToEuc4 p),
        hextM_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hge : 2 * ρ ≤ ‖(p.1.1 : Euc 2) - u₀‖ := by
          have htri := norm_sub_norm_le (p.1.1 : Euc 2) u₀
          linarith [le_abs_self (‖(p.1.1 : Euc 2)‖ - ‖u₀‖), h2ρ_u₀_lt1]
        exact (hfr_out p.1 hge).trans (D.disc.agrees_boundary p)
      disjoint_K := D.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; obtain ⟨q, hq, _, _⟩ := hKS_handle p
        exact ⟨q, (D.disc.extMap_eq q).symm.trans (congrArg D.disc.extMap hq.symm)⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := locally_inj_of_bijective_fderiv hextM_cd.contMDiffAt (hextM_bij p)
        refine ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hU_inj hp₁ hp₂ hEq)⟩
      extMap := extM
      contMDiff_extMap := hextM_cd
      extMap_eq := fun _ => rfl }
  have hD'_open_sub : hD'_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq_open, _⟩ := hKS_handle p
    exact ⟨q, hq_open hp, (D.disc.extMap_eq q).symm.trans (congrArg D.disc.extMap hq.symm)⟩
  let D' : SmoothCap4D b := ⟨hD'_disc, hextM_bij, D.open_disj_bdy.mono_left hD'_open_sub⟩
  -- Core formulas and double-point classification of `D'`:
  have hcore_out : ∀ x : ClosedD2, ρ ≤ ‖(x : Euc 2) - u₀‖ → D'.disc.core x = D.disc.core x := fun x hx => by
    change D.disc.extMap (K_mod (S_w (euc2ProdToEuc4 (x.1, 0)))) = D.disc.core x
    have hS : S_w (euc2ProdToEuc4 (x.1, 0)) = euc2ProdToEuc4 (x.1, 0) := by
      simp [S_w, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hS, hKmod_out _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
    exact D.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hcore_in_avoid : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ < ρ → D'.disc.core x ∉ Z_avoid := fun x hx => by
    obtain ⟨q, hq, _, hq_prop⟩ := hKS_handle (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    change D.disc.extMap (K_mod (S_w (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)))) ∉ Z_avoid
    rw [hq]; exact (hq_prop hx).2.2.1
  let c_euc : Euc 2 → Euc4 := fun v =>
    complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore altBdy2KinkSign (complexToEuc2CLE_A8.symm v))
  have hcore_in_chart : ∀ u : Euc 2, ‖u - u₀‖ < ρ →
      discCoreMap4D D'.disc u ∈ e_D.source ∧
      e_D (discCoreMap4D D'.disc u) = z₀4 + ρ • c_euc (ρ⁻¹ • (u - u₀)) := fun u hu => by
    have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      have htri := norm_add_le (u - u₀) u₀; rw [sub_add_cancel] at htri; linarith [h2ρ_u₀_lt1])
    obtain ⟨q, hq, _, hq_prop⟩ := hKS_handle (⟨u, hu_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hq_rD := hq_prop hu
    have harg : K_mod (S_w (euc2ProdToEuc4 (u, 0))) = z₀4 + ρ • c_euc (ρ⁻¹ • (u - u₀)) := by
      have hS : S_w (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
        simp [S_w, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS, hKmod_in _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu)]
      congr 2
      dsimp only [altBdy2KinkBase, c_euc]
      congr 1
      have hsub : ρ⁻¹ • (euc2ProdToEuc4 (u, 0) - z₀4) = euc2ProdToEuc4 (ρ⁻¹ • (u - u₀), 0) := by
        ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, mul_sub]
      rw [hsub, complexTwoToEuc4CLE_A8_symm_prod, map_zero, OAIBridge.multiKinkFramed_zero]
    have hD'_eq : discCoreMap4D D'.disc u = D.disc.extMap (handleToEuc4 q) := by
      change D.disc.extMap (K_mod (S_w (euc2ProdToEuc4 (u, 0)))) = _
      exact congrArg D.disc.extMap hq
    have hsrc : discCoreMap4D D'.disc u ∈ e_D.source := by
      rw [hD'_eq, heD_src, heD_tgt]
      exact ⟨handleToEuc4 q, ⟨(q.1.1, q.2.1),
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hq_rD.1, mem_ball_zero_iff.mpr hq_rD.2.1⟩, rfl⟩, rfl⟩
    refine ⟨hsrc, ?_⟩
    have hq_e := (heD_inv q.1.1 q.2.1 hq_rD.1 hq_rD.2.1).2
    have hq_eq' : handleToEuc4 q = z₀4 + ρ • c_euc (ρ⁻¹ • (u - u₀)) := hq.symm.trans harg
    rw [hD'_eq, ← hq_eq']; exact hq_e
  let a_k : Fin 2 → Euc 2 := fun i => u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true)
  let b_k : Fin 2 → Euc 2 := fun i => u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false)
  have ha_dist : ∀ i, ‖a_k i - u₀‖ < ρ / 2 := fun i => by
    dsimp only [a_k]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
      complexToEuc2CLE_A8_norm]
    have hlt := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
    nlinarith
  have hb_dist : ∀ i, ‖b_k i - u₀‖ < ρ / 2 := fun i => by
    dsimp only [b_k]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
      complexToEuc2CLE_A8_norm]
    have hlt := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
    nlinarith
  have ha_open : ∀ i, a_k i ∈ OpenD2 := fun i => by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le (a_k i - u₀) u₀; rw [sub_add_cancel] at htri
    linarith [ha_dist i, h2ρ_u₀_lt1]
  have hb_open : ∀ i, b_k i ∈ OpenD2 := fun i => by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le (b_k i - u₀) u₀; rw [sub_add_cancel] at htri
    linarith [hb_dist i, h2ρ_u₀_lt1]
  have ha_ne_b : ∀ i, a_k i ≠ b_k i := fun i h => by
    have h1 := smul_right_injective (Euc 2) hρ_pos.ne' (add_left_cancel h)
    exact OAIBridge.multiKinkDP_ne i (complexToEuc2CLE_A8.injective h1)
  have hab_eq : ∀ i, discCoreMap4D D'.disc (a_k i) = discCoreMap4D D'.disc (b_k i) := fun i => by
    have h1 := hcore_in_chart (a_k i) (by linarith [ha_dist i])
    have h2 := hcore_in_chart (b_k i) (by linarith [hb_dist i])
    apply e_D.injOn h1.1 h2.1
    rw [h1.2, h2.2]
    congr 2
    dsimp only [a_k, b_k, c_euc]
    rw [add_sub_cancel_left, add_sub_cancel_left, inv_smul_smul₀ hρ_pos.ne', inv_smul_smul₀ hρ_pos.ne',
      complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    congr 1
    exact (OAIBridge.multiKinkCore_eq_iff altBdy2KinkSign (OAIBridge.multiKinkDP_ne i)).mpr
      ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  -- Complete DP classification of `D'`:
  have hDP_iff : ∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
      (ρ < ‖(x : Euc 2) - u₀‖ ∧ ρ < ‖(y : Euc 2) - u₀‖ ∧ D.disc.core x = D.disc.core y) ∨
      (∃ i : Fin 2, (x.1 = a_k i ∧ y.1 = b_k i) ∨ (x.1 = b_k i ∧ y.1 = a_k i)) := by
    intro x y hxy hEq
    have hno_cross : ∀ p q : ClosedD2, ‖(p : Euc 2) - u₀‖ < ρ → ρ ≤ ‖(q : Euc 2) - u₀‖ →
        D'.disc.core p ≠ D'.disc.core q := by
      intro p q hp hq hE
      rw [hcore_out q hq] at hE
      obtain ⟨q_in, hqin_eq, _, hqin_prop⟩ := hKS_handle (p, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hDp_good : D'.disc.core p ∈ O_good := by
        change D.disc.extMap (K_mod (S_w (handleToEuc4 (p, ⟨0, mem_closedBall_self zero_le_one⟩)))) ∈ O_good
        rw [hqin_eq]; exact (hqin_prop hp).2.2
      have hq_near : ‖(q : Euc 2) - u₀‖ < r_D / 2 := by
        by_contra hge; exact hDp_good.2 ⟨q, not_lt.mp hge, hE.symm⟩
      have hp_ch := hcore_in_chart p.1 hp
      have hq_src : discCoreMap4D D.disc q.1 ∈ e_D.source := by
        rw [heD_src, heD_tgt]
        exact ⟨euc2ProdToEuc4 (q.1, 0), ⟨(q.1, 0),
          ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, Metric.mem_ball_self hrD_pos⟩, rfl⟩, rfl⟩
      have he_eq : e_D (discCoreMap4D D'.disc p.1) = e_D (discCoreMap4D D.disc q.1) := by
        rw [← smoothCap_core_eq_discCoreMap4D D'.disc p, ← smoothCap_core_eq_discCoreMap4D D.disc q, hE]
      rw [hp_ch.2, discCoreMap4D, (heD_inv q.1 0 (by linarith) (by simpa using hrD_pos)).2] at he_eq
      have hsc_eq : c_euc (ρ⁻¹ • (p.1 - u₀)) = euc2ProdToEuc4 (ρ⁻¹ • (q.1 - u₀), 0) := by
        have h1 : ρ • c_euc (ρ⁻¹ • (p.1 - u₀)) = euc2ProdToEuc4 (q.1, 0) - z₀4 :=
          eq_sub_of_add_eq' he_eq
        have h2 : c_euc (ρ⁻¹ • (p.1 - u₀)) = ρ⁻¹ • (euc2ProdToEuc4 (q.1, 0) - z₀4) := by
          rw [← h1, inv_smul_smul₀ hρ_pos.ne']
        rw [h2]; ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, mul_sub]
      let z₁ : ℂ := complexToEuc2CLE_A8.symm (ρ⁻¹ • (p.1 - u₀))
      let z₂ : ℂ := complexToEuc2CLE_A8.symm (ρ⁻¹ • (q.1 - u₀))
      have hz1_lt : ‖z₁‖ < 1 := by
        simp only [z₁, complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hρ_pos, ← div_eq_inv_mul, div_lt_one hρ_pos]; exact hp
      have hz2_ge : 1 ≤ ‖z₂‖ := by
        simp only [z₂, complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hρ_pos, ← div_eq_inv_mul, one_le_div hρ_pos]; exact hq
      have hmk_eq : OAIBridge.multiKinkCore altBdy2KinkSign z₁ = OAIBridge.multiKinkCore altBdy2KinkSign z₂ := by
        rw [OAIBridge.multiKinkCore_eq_plane_of_half altBdy2KinkSign (z := z₂) (by linarith)]
        apply complexTwoToEuc4CLE_A8.injective
        change c_euc (ρ⁻¹ • (p.1 - u₀)) = complexTwoToEuc4CLE_A8 (z₂, 0)
        rw [hsc_eq, complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero]
      have hz12_ne : z₁ ≠ z₂ := fun h => by rw [h] at hz1_lt; linarith
      obtain ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩ := (OAIBridge.multiKinkCore_eq_iff altBdy2KinkSign hz12_ne).mp hmk_eq
      · have hlt := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
          (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
        rw [h2] at hz2_ge; linarith
      · have hlt := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
          (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
        rw [h2] at hz2_ge; linarith
    by_cases hx : ρ ≤ ‖(x : Euc 2) - u₀‖
    · by_cases hy : ρ ≤ ‖(y : Euc 2) - u₀‖
      · left
        have hD_eq : D.disc.core x = D.disc.core y := by rw [← hcore_out x hx, ← hcore_out y hy]; exact hEq
        have hx_gt : ρ < ‖(x : Euc 2) - u₀‖ := by
          have hm : x.1 ∈ S_dp := ⟨(x, y), ⟨hxy, hD_eq⟩, rfl⟩
          have hnotB : x.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        have hy_gt : ρ < ‖(y : Euc 2) - u₀‖ := by
          have hm : y.1 ∈ S_dp := ⟨(y, x), ⟨hxy.symm, hD_eq.symm⟩, rfl⟩
          have hnotB : y.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        exact ⟨hx_gt, hy_gt, hD_eq⟩
      · exact False.elim (hno_cross y x (lt_of_not_ge hy) hx hEq.symm)
    · by_cases hy : ρ ≤ ‖(y : Euc 2) - u₀‖
      · exact False.elim (hno_cross x y (lt_of_not_ge hx) hy hEq)
      · right
        have hx_lt := lt_of_not_ge hx
        have hy_lt := lt_of_not_ge hy
        have h1 := hcore_in_chart x.1 hx_lt
        have h2 := hcore_in_chart y.1 hy_lt
        have he_eq : e_D (discCoreMap4D D'.disc x.1) = e_D (discCoreMap4D D'.disc y.1) := by
          rw [← smoothCap_core_eq_discCoreMap4D D'.disc x, ← smoothCap_core_eq_discCoreMap4D D'.disc y, hEq]
        rw [h1.2, h2.2] at he_eq
        have hc_eq : c_euc (ρ⁻¹ • (x.1 - u₀)) = c_euc (ρ⁻¹ • (y.1 - u₀)) :=
          smul_right_injective Euc4 hρ_pos.ne' (add_left_cancel he_eq)
        have hne_z : complexToEuc2CLE_A8.symm (ρ⁻¹ • (x.1 - u₀)) ≠
            complexToEuc2CLE_A8.symm (ρ⁻¹ • (y.1 - u₀)) := fun h => hxy (Subtype.ext <|
          sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hρ_pos.ne')
            (complexToEuc2CLE_A8.symm.injective h)))
        have hmk := complexTwoToEuc4CLE_A8.injective hc_eq
        obtain ⟨i, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := (OAIBridge.multiKinkCore_eq_iff altBdy2KinkSign hne_z).mp hmk
        · refine ⟨i, Or.inl ⟨?_, ?_⟩⟩
          · have h1'' := congrArg complexToEuc2CLE_A8 h1'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h1''
            have h1''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h1''
            simpa [a_k, smul_inv_smul₀ hρ_pos.ne'] using h1'''
          · have h2'' := congrArg complexToEuc2CLE_A8 h2'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h2''
            have h2''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h2''
            simpa [b_k, smul_inv_smul₀ hρ_pos.ne'] using h2'''
        · refine ⟨i, Or.inr ⟨?_, ?_⟩⟩
          · have h1'' := congrArg complexToEuc2CLE_A8 h1'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h1''
            have h1''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h1''
            simpa [b_k, smul_inv_smul₀ hρ_pos.ne'] using h1'''
          · have h2'' := congrArg complexToEuc2CLE_A8 h2'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h2''
            have h2''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h2''
            simpa [a_k, smul_inv_smul₀ hρ_pos.ne'] using h2'''
  -- Compute exact signs at the 2 new double points in the single chart `e_D`:
  have hD'_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D'.disc) :=
    D'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hchart_sign_const : ∀ i : Fin 2,
      orient.chartSign e_D (discCoreMap4D D'.disc (a_k i)) =
        orient.chartSign e_D (discCoreMap4D D'.disc (a_k 0)) := fun i => by
    have hconn : IsPreconnected e_D.source := by
      have hsrc_eq : e_D.source = e_D.symm '' (euc2ProdToEuc4 '' (Metric.ball u₀ r_D ×ˢ Metric.ball (0 : Euc 2) r_D)) := by
        rw [← heD_tgt]; exact e_D.symm_image_target_eq_source.symm
      rw [hsrc_eq]
      exact (((convex_ball u₀ r_D).isPreconnected.prod (convex_ball (0 : Euc 2) r_D).isPreconnected).image _
        euc2ProdToEuc4CLM.continuous.continuousOn).image _ (heD_tgt ▸ e_D.continuousOn_symm)
    exact extSphere_chartSign_const_of_isPreconnected orient heD_max hconn Subset.rfl
      (hcore_in_chart (a_k i) (by linarith [ha_dist i])).1
      (hcore_in_chart (a_k 0) (by linarith [ha_dist 0])).1
  let c₀ : ℤ := orient.chartSign e_D (discCoreMap4D D'.disc (a_k 0))
  have hc₀_pm : c₀ = 1 ∨ c₀ = -1 :=
    orient.chartSign_eq_pm_one e_D heD_max _ (hcore_in_chart (a_k 0) (by linarith [ha_dist 0])).1
  have hnew_sign : ∀ i : Fin 2,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (a_k i) (b_k i) =
        c₀ * (if altBdy2KinkSign i then (1 : ℤ) else -1) := fun i => by
    have h1 := hcore_in_chart (a_k i) (by linarith [ha_dist i])
    rw [manifoldTransverseSign4D_eq_of_chart orient hD'_core_sm.contMDiffAt hD'_core_sm.contMDiffAt
      (hab_eq i) heD_max h1.1, hchart_sign_const i]
    congr 1
    have hfd_at : ∀ u : Euc 2, ‖u - u₀‖ < ρ →
        fderiv ℝ (e_D ∘ discCoreMap4D D'.disc) u = fderiv ℝ c_euc (ρ⁻¹ • (u - u₀)) := fun u hu => by
      have hO : IsOpen {q : Euc 2 | ‖q - u₀‖ < ρ} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      have hev : (e_D ∘ discCoreMap4D D'.disc) =ᶠ[𝓝 u] fun q => z₀4 + ρ • c_euc (ρ⁻¹ • (q - u₀)) :=
        Filter.eventually_of_mem (hO.mem_nhds hu) fun q hq => (hcore_in_chart q hq).2
      rw [hev.fderiv_eq]
      have hc_diff : DifferentiableAt ℝ c_euc (ρ⁻¹ • (u - u₀)) :=
        (complexTwoToEuc4CLE_A8.contDiff.comp
          ((OAIBridge.contDiff_multiKinkCore altBdy2KinkSign).comp complexToEuc2CLE_A8.symm.contDiff)
          |>.differentiable (by simp) _)
      have hd1 : HasFDerivAt (fun q : Euc 2 => ρ⁻¹ • (q - u₀)) (ρ⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) u :=
        ((hasFDerivAt_id u).sub_const u₀).const_smul ρ⁻¹
      have hd2 := ((hc_diff.hasFDerivAt.comp u hd1).const_smul ρ).const_add z₀4
      have hfun : (fun q : Euc 2 => z₀4 + ρ • c_euc (ρ⁻¹ • (q - u₀))) =
          fun q => z₀4 + (ρ • c_euc ∘ fun x => ρ⁻¹ • (x - u₀)) q := rfl
      rw [hfun, hd2.fderiv]
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_D ∘ discCoreMap4D D'.disc)
        (e_D ∘ discCoreMap4D D'.disc) (a_k i) (b_k i) =
      transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc
        (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true))
        (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false)) := by
      unfold transverseDiffMap
      rw [hfd_at (a_k i) (by linarith [ha_dist i]), hfd_at (b_k i) (by linarith [hb_dist i])]
      simp only [a_k, b_k, add_sub_cancel_left, inv_smul_smul₀ hρ_pos.ne']
    rw [htd, det_transverseDiffMap_multiKinkCore_euc altBdy2KinkSign i]
    cases altBdy2KinkSign i <;> norm_num
  have hnew_sign_swap : ∀ i : Fin 2,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (b_k i) (a_k i) =
        c₀ * (if altBdy2KinkSign i then (1 : ℤ) else -1) := fun i =>
    (manifoldTransverseSign4D_symm orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc)
      (a_k i) (b_k i) (hab_eq i)).trans (hnew_sign i)
  -- Exact sign agreement on `D`'s old DPs (outside `ball u₀ ρ`):
  have hold_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      ρ < ‖(x : Euc 2) - u₀‖ → ρ < ‖(y : Euc 2) - u₀‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 := by
    intro x y hxy hEq hx hy
    obtain ⟨hx_o, hy_o⟩ := smoothCap_core_dp_open D hxy hEq
    have hnh : ∀ u : Euc 2, u ∈ OpenD2 → ρ < ‖u - u₀‖ → discCoreMap4D D'.disc =ᶠ[𝓝 u] discCoreMap4D D.disc :=
      fun u hu_o hu_gt => by
        have hO : IsOpen (OpenD2 ∩ {q : Euc 2 | ρ < ‖q - u₀‖}) :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
        filter_upwards [hO.mem_nhds ⟨hu_o, hu_gt⟩] with q ⟨hq_o, hq_gt⟩
        rw [← smoothCap_core_eq_discCoreMap4D D'.disc ⟨q, ball_subset_closedBall hq_o⟩,
          ← smoothCap_core_eq_discCoreMap4D D.disc ⟨q, ball_subset_closedBall hq_o⟩]
        exact hcore_out ⟨q, ball_subset_closedBall hq_o⟩ hq_gt.le
    exact manifoldTransverseSign4D_congr_nhds orient (hnh x.1 hx_o hx) (hnh y.1 hy_o hy)
  -- Build equivalence `orderedDPSet4D D ⊕ (Fin 2 × Bool) ≃ orderedDPSet4D D'`!
  have hS_fin : (orderedDPSet4D (discCoreMap4D D.disc)).Finite := by
    refine (hD_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
  have hS'_fin : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite := by
    let T_new : Set (Euc 2 × Euc 2) :=
      (⋃ i : Fin 2, {(a_k i, b_k i), (b_k i, a_k i)})
    have hT_fin : T_new.Finite := Set.finite_iUnion fun i => (Set.finite_singleton _).insert _
    refine (hS_fin.union hT_fin).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    have hEqC : D'.disc.core ⟨u, hu⟩ = D'.disc.core ⟨v, hv⟩ := by
      rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
    rcases hDP_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC with
      ⟨_, _, hD⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; refine ⟨hu, hv, huv, ?_⟩
      rw [← smoothCap_core_eq_discCoreMap4D D.disc ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D.disc ⟨v, hv⟩]; exact hD
    · right; exact mem_iUnion.mpr ⟨i, Or.inl rfl⟩
    · right; exact mem_iUnion.mpr ⟨i, Or.inr rfl⟩
  -- Distinctness among the 4 new DP endpoints:
  have hdp_distinct : ∀ (i j : Fin 2) (s₁ s₂ : Bool),
      (if s₁ then a_k i else b_k i) = (if s₂ then a_k j else b_k j) → i = j ∧ s₁ = s₂ := by
    intro i j s₁ s₂ hEq
    have hEq' : complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i s₁) =
        complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 j s₂) := by
      apply smul_right_injective (Euc 2) hρ_pos.ne'
      apply add_left_cancel (a := u₀)
      cases s₁ <;> cases s₂ <;> simpa [a_k, b_k] using hEq
    have hC := complexToEuc2CLE_A8.injective hEq'
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      cases s₁ <;> cases s₂
      · rfl
      · exact absurd hC.symm (OAIBridge.multiKinkDP_ne i)
      · exact absurd hC (OAIBridge.multiKinkDP_ne i)
      · rfl
    · exfalso
      have h1 := OAIBridge.multiKinkDP_mem_ball i s₁
      have h2 := OAIBridge.multiKinkDP_mem_ball j s₂
      rw [← hC] at h2
      exact Set.disjoint_left.mp (OAIBridge.multiKink_disks_disjoint hij)
        (ball_subset_closedBall (Metric.ball_subset_ball (by linarith [OAIBridge.multiKinkRadius_pos 2]) h1))
        (ball_subset_closedBall (Metric.ball_subset_ball (by linarith [OAIBridge.multiKinkRadius_pos 2]) h2))
  have hBalEq : discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc := by
    let _ : Fintype (orderedDPSet4D (discCoreMap4D D.disc)) := hS_fin.fintype
    let _ : Fintype (orderedDPSet4D (discCoreMap4D D'.disc)) := hS'_fin.fintype
    have hdef : ∀ (D₀ : CInfFramedDisc b) (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite),
        discSelfInterSignSum orient D₀ =
          (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) / 2 := by
      intro D₀ h₀; unfold discSelfInterSignSum selfInterSignSum4D
      rw [show (fun x : Euc 2 => D₀.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₀ from rfl,
        dite_eq_left_of_eq_true (eq_true h₀)]
    rw [hdef D'.disc hS'_fin, hdef D.disc hS_fin]
    let toD' : orderedDPSet4D (discCoreMap4D D.disc) ⊕ (Fin 2 × Bool) → orderedDPSet4D (discCoreMap4D D'.disc)
      | Sum.inl p => ⟨p.1, by
          rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
          have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
            rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
          have hu_gt : ρ < ‖u - u₀‖ := by
            have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
            have hnotB : u ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
          have hv_gt : ρ < ‖v - u₀‖ := by
            have hm : v ∈ S_dp := ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
            have hnotB : v ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
          refine ⟨hu, hv, huv, ?_⟩
          rw [← smoothCap_core_eq_discCoreMap4D D'.disc ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D'.disc ⟨v, hv⟩,
            hcore_out ⟨u, hu⟩ hu_gt.le, hcore_out ⟨v, hv⟩ hv_gt.le]; exact hEqC⟩
      | Sum.inr (i, false) => ⟨(a_k i, b_k i),
          ⟨ball_subset_closedBall (ha_open i), ball_subset_closedBall (hb_open i), ha_ne_b i, hab_eq i⟩⟩
      | Sum.inr (i, true) => ⟨(b_k i, a_k i),
          ⟨ball_subset_closedBall (hb_open i), ball_subset_closedBall (ha_open i), (ha_ne_b i).symm, (hab_eq i).symm⟩⟩
    have hto_bij : Function.Bijective toD' := by
      constructor
      · intro s₁ s₂ hEq
        cases s₁ with
        | inl p₁ =>
          cases s₂ with
          | inl p₂ => exact congrArg Sum.inl (Subtype.ext (by simpa [toD'] using congrArg Subtype.val hEq))
          | inr q₂ =>
            exfalso
            have hm : p₁.1.1 ∈ S_dp := by
              refine ⟨(⟨p₁.1.1, p₁.2.1⟩, ⟨p₁.1.2, p₁.2.2.1⟩),
                ⟨fun h => p₁.2.2.2.1 (congrArg Subtype.val h), ?_⟩, rfl⟩
              rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact p₁.2.2.2.2
            have hnotB : p₁.1.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
            rcases q₂ with ⟨i, b₂⟩
            cases b₂ <;> {
              have hv := congrArg (fun z : orderedDPSet4D (discCoreMap4D D'.disc) => z.1.1) hEq
              dsimp only [toD'] at hv; rw [hv] at hnotB
              linarith [ha_dist i, hb_dist i, h2ρ_lt_rdp] }
        | inr q₁ =>
          cases s₂ with
          | inl p₂ =>
            exfalso
            have hm : p₂.1.1 ∈ S_dp := by
              refine ⟨(⟨p₂.1.1, p₂.2.1⟩, ⟨p₂.1.2, p₂.2.2.1⟩),
                ⟨fun h => p₂.2.2.2.1 (congrArg Subtype.val h), ?_⟩, rfl⟩
              rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact p₂.2.2.2.2
            have hnotB : p₂.1.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
            rcases q₁ with ⟨i, b₁⟩
            cases b₁ <;> {
              have hv := congrArg (fun z : orderedDPSet4D (discCoreMap4D D'.disc) => z.1.1) hEq
              dsimp only [toD'] at hv; rw [← hv] at hnotB
              linarith [ha_dist i, hb_dist i, h2ρ_lt_rdp] }
          | inr q₂ =>
            rcases q₁ with ⟨i, b₁⟩; rcases q₂ with ⟨j, b₂⟩
            have hv := congrArg (fun z : orderedDPSet4D (discCoreMap4D D'.disc) => z.1.1) hEq
            cases b₁ <;> cases b₂
            · have := hdp_distinct i j true true hv; simp [this.1]
            · have := hdp_distinct i j true false hv; exact absurd this.2 (by decide)
            · have := hdp_distinct i j false true hv; exact absurd this.2 (by decide)
            · have := hdp_distinct i j false false hv; simp [this.1]
      · rintro ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D'.disc.core ⟨u, hu⟩ = D'.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        rcases hDP_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC with
          ⟨_, _, hD⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · refine ⟨Sum.inl ⟨(u, v), ⟨hu, hv, huv, ?_⟩⟩, Subtype.ext rfl⟩
          rw [← smoothCap_core_eq_discCoreMap4D D.disc ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D.disc ⟨v, hv⟩]; exact hD
        · exact ⟨Sum.inr (i, false), Subtype.ext rfl⟩
        · exact ⟨Sum.inr (i, true), Subtype.ext rfl⟩
    have hsum_eq :
        (∑ p ∈ hS'_fin.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2) =
        (∑ p ∈ hS_fin.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2) := by
      rw [sum_toFinset_eq_fintype_sum hS'_fin, sum_toFinset_eq_fintype_sum hS_fin,
        ← Equiv.sum_comp (Equiv.ofBijective toD' hto_bij), Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      have h1 : ∀ p : orderedDPSet4D (discCoreMap4D D.disc),
          manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc)
            (toD' (Sum.inl p)).1.1 (toD' (Sum.inl p)).1.2 =
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1.1 p.1.2 := by
        rintro ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ < ‖u - u₀‖ := by
          have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
          have hnotB : u ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        have hv_gt : ρ < ‖v - u₀‖ := by
          have hm : v ∈ S_dp := ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
          have hnotB : v ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        exact hold_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC hu_gt hv_gt
      have h2 : (∑ i : Fin 2, ∑ b : Bool,
          manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc)
            (toD' (Sum.inr (i, b))).1.1 (toD' (Sum.inr (i, b))).1.2) = 0 := by
        simp only [Fin.sum_univ_two, Fintype.sum_bool, toD', hnew_sign, hnew_sign_swap, altBdy2KinkSign,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true]
        ring
      simp only [Equiv.ofBijective_apply, h1, h2, add_zero]
    rw [hsum_eq]
  -- Assemble all conclusions!
  have hD'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite := by
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hS'_fin.preimage hinj.injOn).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    refine ⟨x.2, y.2, fun h => hxy (Subtype.ext h), ?_⟩
    rw [← smoothCap_core_eq_discCoreMap4D, ← smoothCap_core_eq_discCoreMap4D]; exact hEq
  have hcore_old_avoid : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ ≤ ρ → D.disc.core x ∉ Z_avoid := fun x hx => by
    have hmem : euc2ProdToEuc4 (x.1, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_good := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (x.1, 0) - euc2ProdToEuc4 (u₀, 0) = euc2ProdToEuc4 (x.1 - u₀, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (x.1 - u₀, 0)‖ ^ 2 = ‖x.1 - u₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hn : ‖euc2ProdToEuc4 (x.1 - u₀, 0)‖ = ‖x.1 - u₀‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (x.1 - u₀, 0)), norm_nonneg (x.1 - u₀)]
      rw [hn]; nlinarith [h2ρ_Mk_lt_rgood, hMk_ge1, hρ_pos]
    have hg := hrgood_sub hmem
    have h0 : D.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = D.disc.core x :=
      D.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [Set.mem_preimage, h0] at hg
    exact hg.1
  refine ⟨ρ, D', hρ_pos, h2ρ_u₀_lt1, hfr_out, hcore_out, hcore_old_avoid, hcore_in_avoid, ?_, hD'_open_sub,
    ?_, hD'_fin, ?_, hBalEq,
    ⟨⟨a_k 0, ball_subset_closedBall (ha_open 0)⟩, ⟨b_k 0, ball_subset_closedBall (hb_open 0)⟩,
      fun h => ha_ne_b 0 (congrArg Subtype.val h), by
        rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hab_eq 0⟩⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, _, _⟩ := hKS_handle p
    exact ⟨q, (D.disc.extMap_eq q).symm.trans (congrArg D.disc.extMap hq.symm)⟩
  · -- Self-transversality (`cap_sign`):
    intro x y hxy hEq
    rcases hDP_iff x y hxy hEq with ⟨hx, hy, hD⟩ | ⟨i, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · rw [hold_sign x y hxy hD hx hy]; exact hD_sign x y hxy hD
    · rw [hx, hy, hnew_sign i]
      rcases hc₀_pm with h1 | h1 <;> rw [h1] <;> cases altBdy2KinkSign i <;> norm_num
    · rw [hx, hy, hnew_sign_swap i]
      rcases hc₀_pm with h1 | h1 <;> rw [h1] <;> cases altBdy2KinkSign i <;> norm_num
  · -- Triple-freeness (`cap_no_triple`):
    intro x y z hxy hxz hyz hEq1 hEq2
    rcases hDP_iff x y hxy hEq1 with ⟨hx1, _, hD1⟩ | ⟨i, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩
    · rcases hDP_iff x z hxz hEq2 with ⟨_, _, hD2⟩ | ⟨j, ⟨hx2, _⟩ | ⟨hx2, _⟩⟩
      · exact hD_nt x y z hxy hxz hyz hD1 hD2
      · rw [hx2] at hx1; linarith [ha_dist j]
      · rw [hx2] at hx1; linarith [hb_dist j]
    · rcases hDP_iff x z hxz hEq2 with ⟨hx2, _, _⟩ | ⟨j, ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩⟩
      · rw [hx1] at hx2; linarith [ha_dist i]
      · have hij := (hdp_distinct i j true true (hx1.symm.trans hx2)).1
        subst hij; exact hyz (Subtype.ext (hy1.trans hz2.symm))
      · exact absurd (hdp_distinct i j true false (hx1.symm.trans hx2)).2 (by decide)
    · rcases hDP_iff x z hxz hEq2 with ⟨hx2, _, _⟩ | ⟨j, ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩⟩
      · rw [hx1] at hx2; linarith [hb_dist i]
      · exact absurd (hdp_distinct i j false true (hx1.symm.trans hx2)).2 (by decide)
      · have hij := (hdp_distinct i j false false (hx1.symm.trans hx2)).1
        subst hij; exact hyz (Subtype.ext (hy1.trans hz2.symm))

end Balanced2Kink

/-! ## Part 5 — Master Alternating-Boundary `±1` Twist Theorems -/

section AltBdyTwistStep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: thins an injective meridional cap `D_merid` via `thinNormal` so its outer `{2/3 ≤ ‖p.1‖}`
collar framing avoids a closed set `Z` whenever `Z` avoids `range b_merid.map` and
`D_merid.disc.core '' {2/3 ≤ ‖u‖}`, preserving `D_merid`'s core map and global injectivity. -/
private lemma altBdy_thin_merid_collar_off_closed
    {K : Set M} {b_merid : FramedDiskBoundary M K}
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hZ_bdy : Disjoint Z (range b_merid.map))
    (hZ_core : ∀ u : ClosedD2, (2 / 3 : ℝ) ≤ ‖(u : Euc 2)‖ → D_merid.disc.core u ∉ Z) :
    ∃ D_m : SmoothCap4D b_merid,
      range D_m.disc.framing ⊆ range D_merid.disc.framing ∧
      D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D_m.disc.core u = D_merid.disc.core u) ∧
      discCoreMap4D D_m.disc = discCoreMap4D D_merid.disc ∧
      Function.Injective D_m.disc.framing ∧
      Disjoint Z (D_m.disc.framing '' {p : StandardHandle | (2 / 3 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S_att_H : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1}
  have hSatt_cpt : IsCompact S_att_H :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  have hPre_open : IsOpen (D_merid.disc.framing ⁻¹' Zᶜ) :=
    hZ_closed.isOpen_compl.preimage D_merid.disc.framing.continuous
  have hBdy_sub : S_att_H ⊆ D_merid.disc.framing ⁻¹' Zᶜ := fun p hp => by
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change D_merid.disc.framing p ∉ Z
    rw [D_merid.disc.agrees_boundary q]
    exact fun hZ => Set.disjoint_left.mp hZ_bdy hZ ⟨q, rfl⟩
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open hPre_open hBdy_sub
  let R_m : ℝ := max (2 / 3) (1 - η_b / 2)
  have hRm0 : 0 < R_m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRm1 : R_m < 1 := max_lt (by norm_num) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc 2)‖ → D_merid.disc.framing p ∉ Z := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := by linarith [hRm0]
    let u₁ : Euc 2 := ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc 2) - u₁ = (‖(p.1 : Euc 2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R_m := le_max_right _ _
      linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let L_ann : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc 2 | (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ R_m} ×ˢ {(0 : Euc 2)})
  have hLann_cpt : IsCompact L_ann := by
    have hcl : IsClosed {u : Euc 2 | (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ R_m} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hbd : IsCompact {u : Euc 2 | (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ R_m} :=
      (isCompact_closedBall (0 : Euc 2) R_m).of_isClosed_subset hcl fun u hu => mem_closedBall_zero_iff.mpr hu.2
    exact (hbd.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLann_sub : L_ann ⊆ D_merid.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu_lo, hu_hi⟩, hv0⟩, rfl⟩
    have hv : v = 0 := hv0; subst hv
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hu_hi.trans hRm1.le)⟩
    change D_merid.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z
    rw [D_merid.disc.extMap_eq]
    exact hZ_core a hu_lo
  obtain ⟨η_m, hηm_pos, hηm_sub⟩ := hLann_cpt.exists_thickening_subset_open
    (hZ_closed.isOpen_compl.preimage D_merid.disc.contMDiff_extMap.continuous) hLann_sub
  let ρ_m : ℝ := min 1 (η_m / 2)
  have hρm0 : 0 < ρ_m := lt_min zero_lt_one (by positivity)
  have hρm1 : ρ_m ≤ 1 := min_le_left _ _
  let D_m : SmoothCap4D b_merid := D_merid.thinNormal hρm0 hρm1 hRm0 hRm1
  have hDm_inj : Function.Injective D_m.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : D_m.disc.extMap (handleToEuc4 p₁) = D_m.disc.extMap (handleToEuc4 p₂) := by
      rw [D_m.disc.extMap_eq, D_m.disc.extMap_eq, hEq]
    change D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₁)) =
      D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₂)) at h1
    let mkH : StandardHandle → StandardHandle := fun p =>
      let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc 2)‖
      (p.1, ⟨s • p.2.1, by
        have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ_m R_m (handleToEuc4 p) = handleToEuc4 (mkH p) := fun p => by
      simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hmk p₁, hmk p₂, D_merid.disc.extMap_eq, D_merid.disc.extMap_eq] at h1
    have hmkEq := hM_inj h1
    have hp1_eq : p₁.1 = p₂.1 := (Prod.mk.inj hmkEq).1
    have hp2_eq : thinNormalScale ρ_m R_m ‖(p₁.1 : Euc 2)‖ • p₁.2.1 =
        thinNormalScale ρ_m R_m ‖(p₂.1 : Euc 2)‖ • p₂.2.1 :=
      congrArg Subtype.val (Prod.mk.inj hmkEq).2
    rw [hp1_eq] at hp2_eq
    have hs_pos : 0 < thinNormalScale ρ_m R_m ‖(p₂.1 : Euc 2)‖ :=
      lt_of_lt_of_le hρm0 (thinNormalScale_bounds hρm1 _).1
    exact Prod.ext hp1_eq (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' hp2_eq))
  refine ⟨D_m, D_merid.thinNormal_range_subset hρm0 hρm1 hRm0 hRm1,
    D_merid.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1,
    D_merid.thinNormal_core_eq hρm0 hρm1 hRm0 hRm1, ?_, hDm_inj, ?_⟩
  · funext u
    change D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  · rw [Set.disjoint_left]
    rintro _ hZ ⟨p, hp, rfl⟩
    change (2 / 3 : ℝ) ≤ ‖(p.1 : Euc 2)‖ at hp
    by_cases hRm : R_m ≤ ‖(p.1 : Euc 2)‖
    · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc 2)‖
      have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
      let p' : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      have hDm_eq : D_m.disc.framing p = D_merid.disc.framing p' := by
        rw [← D_m.disc.extMap_eq p, ← D_merid.disc.extMap_eq p']
        change D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p)) = _
        simp [thinNormalMap4D, p', s, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hDm_eq] at hZ
      exact hCol_avoid p' hRm hZ
    · have hlt : ‖(p.1 : Euc 2)‖ < R_m := lt_of_not_ge hRm
      rw [D_merid.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm1 p hlt.le] at hZ
      have hmem_th : scaleV4D ρ_m (handleToEuc4 p) ∈ Metric.thickening η_m L_ann := by
        rw [Metric.mem_thickening_iff]
        refine ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨⟨hp, hlt.le⟩, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        unfold scaleV4D handleToEuc4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsub : euc2ProdToEuc4 (p.1.1, ρ_m • p.2.1) - euc2ProdToEuc4 (p.1.1, 0) =
            euc2ProdToEuc4 (0, ρ_m • p.2.1) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), ρ_m • p.2.1)‖ ^ 2 = ‖ρ_m • p.2.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]
        have hn : ‖euc2ProdToEuc4 ((0 : Euc 2), ρ_m • p.2.1)‖ = ‖ρ_m • p.2.1‖ := by
          nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), ρ_m • p.2.1)), norm_nonneg (ρ_m • p.2.1)]
        rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0]
        have hρ_le : ρ_m ≤ η_m / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
      exact hηm_sub hmem_th hZ

set_option maxHeartbeats 3200000 in
/-- **Master Alternating-Boundary `±1` Self-Intersection Twist (Cross-Balanced General Version)
(`exists_altBdyTwist_pm_one_crossBalanced_4d`)**:
Given:
- a self-transverse, finite, triple-free cap `D_self : SmoothCap4D b_self`,
- an embedded meridional cap `D_merid : SmoothCap4D b_merid` hitting `D_self.disc.core` uniquely
  and transversely at `(u_hit, 0)` with `|sign| = 1`,
- a balanced (`discSelfInterSignSum = 0`), self-transverse, finite, triple-free contraction cap
  `D_contr : SmoothCap4D b_merid` (open interior disjoint from `D_merid`'s open interior) whose
  intersections with `D_self.disc.core` are finite, simple (avoiding self-DPs of both `D_self` and
  `D_contr`), transverse, and have **zero cross-intersection sign sum** (`∑ sign(D_self, D_contr) = 0`),
- an open surgery room `U_room` (disjoint from `K`) containing `D_self`'s open interior, `D_contr`,
  `D_merid`, and an open seam neighborhood `V_seam ⊇ range b_merid.map` disjoint from `range D_self.disc.core`,
- any prescribed sign `δ_sgn ∈ {1, -1}`,

constructs `D_out : SmoothCap4D b_self` strictly inside `U_room`, preserving an outer collar
identically, avoiding `C_avoid` on the newly added tube/seam, preserving `cap_sign`, `cap_finite`,
`cap_no_triple`, and shifting the algebraic self-intersection sign sum by **EXACTLY `δ_sgn`**:
`discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ_sgn`! -/
theorem exists_altBdyTwist_pm_one_crossBalanced_4d
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_self b_merid : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {u_hit : ClosedD2} (hu_open : (u_hit : Euc 2) ∈ OpenD2)
    (hHit_only : ∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hHit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0)
    (hHit_sign_pm : |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0| = 1)
    (hCross_tr : ∀ x u : ClosedD2, D_self.disc.core x = D_contr.disc.core u →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_contr.disc) x.1 u.1 ≠ 0)
    (hCross_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hNT_self : ∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ D_contr.disc.core u)
    (hNT_contr : ∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D_contr.disc.core u₁ = D_contr.disc.core u₂ →
      D_contr.disc.core u₁ ≠ D_self.disc.core x)
    (hCross_zero : ∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_contr.disc.core p.2}.Finite,
      ∑ q ∈ hfin_cr.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_contr.disc) q.1.1 q.2.1 = 0)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hD_disj_Vseam : Disjoint (range D_self.disc.core) V_seam)
    (hbD_disj_contr : Disjoint (range b_self.map) (range D_contr.disc.framing))
    (hbD_disj_merid : Disjoint (range b_self.map) (range D_merid.disc.framing))
    (hbD_disj_Vseam : Disjoint (range b_self.map) V_seam)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hHit_not_C : D_self.disc.core u_hit ∉ C_avoid)
    (hBdy_avoid_C : Disjoint (range b_merid.map) C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room) (hU_K : Disjoint U_room K)
    (hD_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ U_room)
    (hContr_U : range D_contr.disc.framing ⊆ U_room)
    (hMerid_U : range D_merid.disc.framing ⊆ U_room)
    (hVseam_U : V_seam ⊆ U_room)
    (δ_sgn : ℤ) (hδ_pm : δ_sgn = 1 ∨ δ_sgn = -1) :
    ∃ D_out : SmoothCap4D b_self,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.framing ⊆
        range D_self.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪
          (U_room \ C_avoid) ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc 2)‖ →
        D_out.disc.framing p = D_self.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ_sgn := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hSelf_core_closed : IsClosed (range D_self.disc.core) :=
    (isCompact_range D_self.disc.core.continuous).isClosed
  -- Step 1: Ensure `D_contr1 : SmoothCap4D b_merid` satisfies EITHER `Cross = ∅` OR `∃ self-DP`
  -- by inserting a fixed-boundary balanced 2-kink inside `range D_contr.disc.framing` if needed!
  have hex_contr1 : ∃ D_c : SmoothCap4D b_merid,
      range D_c.disc.framing ⊆ range D_contr.disc.framing ∧
      D_c.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      (∀ x y : ClosedD2, x ≠ y → D_c.disc.core x = D_c.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_c.disc) (discCoreMap4D D_c.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_c.disc.core p.1 = D_c.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_c.disc.core x = D_c.disc.core y → D_c.disc.core x ≠ D_c.disc.core z) ∧
      discSelfInterSignSum orient D_c.disc = 0 ∧
      (∀ x u : ClosedD2, D_self.disc.core x = D_c.disc.core u →
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) x.1 u.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_c.disc.core p.2}.Finite ∧
      (∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
        D_self.disc.core x₁ ≠ D_c.disc.core u) ∧
      (∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D_c.disc.core u₁ = D_c.disc.core u₂ →
        D_c.disc.core u₁ ≠ D_self.disc.core x) ∧
      (∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_c.disc.core p.2}.Finite,
        ∑ q ∈ hfin_cr.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) q.1.1 q.2.1 = 0) ∧
      ((∃ a b : ClosedD2, a ≠ b ∧ D_c.disc.core a = D_c.disc.core b) ∨
        Disjoint (range D_self.disc.core) (range D_c.disc.core)) := by
    by_cases hhas : (∃ a b : ClosedD2, a ≠ b ∧ D_contr.disc.core a = D_contr.disc.core b) ∨
        Disjoint (range D_self.disc.core) (range D_contr.disc.core)
    · exact ⟨D_contr, Subset.rfl, Subset.rfl, hC_transv, hC_fin, hC_nt, hC_bal,
        hCross_tr, hCross_fin, hNT_self, hNT_contr, hCross_zero, hhas⟩
    · push Not at hhas
      have hC_emb : ∀ a b : ClosedD2, D_contr.disc.core a = D_contr.disc.core b → a = b := fun a b hEq => by
        by_contra hne; exact hhas.1 a b hne hEq
      let S_cr_u : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.2 : Euc 2)) ''
        {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_contr.disc.core p.2}
      have hScr_fin : S_cr_u.Finite := hCross_fin.image _
      have hOpen_inf : (OpenD2 \ S_cr_u).Infinite :=
        ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image
          (f := fun t : ℝ => WithLp.toLp 2 ![t, 0])
          (fun a _ b _ h => by simpa using congrArg (fun z : Euc 2 => z 0) h)).mono
          (by
            rintro _ ⟨t, ht, rfl⟩
            rw [mem_ball_zero_iff]
            have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ^ 2 = t ^ 2 := by rw [euc2_norm_sq_expand]; simp
            have h1 : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ = t := by
              nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ)]), ht.1]
            rw [h1]; exact ht.2) |>.sdiff hScr_fin
      obtain ⟨u₀, hu₀_open, hu₀_notCr⟩ := hOpen_inf.nonempty
      have hu₀_avoid : D_contr.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ ∉ range D_self.disc.core := by
        rintro ⟨x, hx⟩
        exact hu₀_notCr ⟨(x, ⟨u₀, ball_subset_closedBall hu₀_open⟩), hx, rfl⟩
      obtain ⟨ρ_k, D_c, hρk_pos, _, _, hDc_core_out, hDc_old_avoid, hDc_in_avoid, hDc_rng, hDc_open,
          hDc_sign, hDc_fin, hDc_nt, hDc_bal, hDc_hasDP⟩ :=
        exists_cap_insert_balanced_2kink_4d orient D_contr hC_transv hC_fin hC_nt hu₀_open
          (fun v hv hEq => hv (congrArg Subtype.val (hC_emb v _ hEq))) hSelf_core_closed hu₀_avoid
      have hCr_iff : ∀ x u : ClosedD2, D_self.disc.core x = D_c.disc.core u ↔
          D_self.disc.core x = D_contr.disc.core u := fun x u => by
        constructor
        · intro hEq
          have hge : ρ_k ≤ ‖(u : Euc 2) - u₀‖ := by
            by_contra hlt; exact hDc_in_avoid u (lt_of_not_ge hlt) ⟨x, hEq⟩
          rwa [hDc_core_out u hge] at hEq
        · intro hEq
          have hgt : ρ_k < ‖(u : Euc 2) - u₀‖ := by
            by_contra hle; exact hDc_old_avoid u (not_lt.mp hle) ⟨x, hEq⟩
          rw [hDc_core_out u hgt.le]; exact hEq
      have hCr_sign_eq : ∀ x u : ClosedD2, D_self.disc.core x = D_c.disc.core u →
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) x.1 u.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_contr.disc) x.1 u.1 := by
        intro x u hEq
        have hEq0 : D_self.disc.core x = D_contr.disc.core u := (hCr_iff x u).mp hEq
        have hgt : ρ_k < ‖(u : Euc 2) - u₀‖ := by
          by_contra hle; exact hDc_old_avoid u (not_lt.mp hle) ⟨x, hEq0⟩
        have hu_open' : (u : Euc 2) ∈ OpenD2 :=
          smoothCap_core_mem_openD2_of_not_bdy D_contr fun hb =>
            Set.disjoint_left.mp hD_disj_Vseam ⟨x, hEq0⟩ (hVseam_bdy hb)
        have hnh : discCoreMap4D D_c.disc =ᶠ[𝓝 u.1] discCoreMap4D D_contr.disc := by
          have hO : IsOpen (OpenD2 ∩ {q : Euc 2 | ρ_k < ‖q - u₀‖}) :=
            Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
          filter_upwards [hO.mem_nhds ⟨hu_open', hgt⟩] with q ⟨hq_o, hq_gt⟩
          rw [← smoothCap_core_eq_discCoreMap4D D_c.disc ⟨q, ball_subset_closedBall hq_o⟩,
            ← smoothCap_core_eq_discCoreMap4D D_contr.disc ⟨q, ball_subset_closedBall hq_o⟩]
          exact hDc_core_out ⟨q, ball_subset_closedBall hq_o⟩ hq_gt.le
        exact manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl hnh
      have hCr_set_eq : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_c.disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_contr.disc.core p.2} := by
        ext ⟨x, u⟩; exact hCr_iff x u
      obtain ⟨hfin_cr0, hsum0⟩ := hCross_zero
      refine ⟨D_c, hDc_rng, hDc_open, hDc_sign, hDc_fin, hDc_nt, hDc_bal.trans hC_bal,
        fun x u hEq => by rw [hCr_sign_eq x u hEq]; exact hCross_tr x u ((hCr_iff x u).mp hEq),
        hCr_set_eq ▸ hCross_fin,
        fun x₁ x₂ u hne hEq1 hEq2 => hNT_self x₁ x₂ u hne hEq1 ((hCr_iff x₁ u).mp hEq2),
        fun x u₁ u₂ hne hEq1 hEq2 => by
          by_cases hu1 : ρ_k ≤ ‖(u₁ : Euc 2) - u₀‖
          · by_cases hu2 : ρ_k ≤ ‖(u₂ : Euc 2) - u₀‖
            · rw [hDc_core_out u₁ hu1, hDc_core_out u₂ hu2] at hEq1
              exact hne (hC_emb u₁ u₂ hEq1)
            · exact hDc_in_avoid u₂ (lt_of_not_ge hu2) ⟨x, (hEq1.symm.trans hEq2).symm⟩
          · exact hDc_in_avoid u₁ (lt_of_not_ge hu1) ⟨x, hEq2.symm⟩,
        ⟨hCr_set_eq ▸ hfin_cr0, ?_⟩, Or.inl hDc_hasDP⟩
      have hfs_eq : (hCr_set_eq ▸ hfin_cr0).toFinset = hfin_cr0.toFinset := by
        ext p; simp only [Set.Finite.mem_toFinset, hCr_set_eq]
      rw [hfs_eq]
      have hcongr : ∑ q ∈ hfin_cr0.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) q.1.1 q.2.1 =
        ∑ q ∈ hfin_cr0.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_contr.disc) q.1.1 q.2.1 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        exact hCr_sign_eq q.1 q.2 ((hCr_iff q.1 q.2).mpr ((hfin_cr0.mem_toFinset).mp hq))
      rw [hcongr, hsum0]
  obtain ⟨D_c, hDc_rng_sub, hDc_open_sub, hDc_tr, hDc_fin, hDc_nt, hDc_bal,
      hCr_tr, hCr_fin, hNT_s, hNT_c, ⟨hfin_cr, hsum_cr⟩, hDc_hasDP_or_disj⟩ := hex_contr1
  have hDc_disj_M : Disjoint (D_c.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hC_disj_M.mono_left hDc_open_sub
  have hbD_disj_Dc : Disjoint (range b_self.map) (range D_c.disc.framing) :=
    hbD_disj_contr.mono_right hDc_rng_sub
  have hDc_U : range D_c.disc.framing ⊆ U_room := hDc_rng_sub.trans hContr_U
  -- Step 2: Thin `D_merid` via `altBdy_thin_merid_collar_off_closed` so its `{2/3 ≤ ‖p.1‖}` collar avoids `range D_self.disc.core`!
  obtain ⟨D_m, hDm_rng_sub, hDm_open_sub, hDm_coreEq, hDm_coreMap, hDm_inj, hSelf_disj_DmCol⟩ :=
    altBdy_thin_merid_collar_off_closed D_merid hM_inj hSelf_core_closed
      (hD_disj_Vseam.mono_right hVseam_bdy) fun u hu hmem => by
        rcases hmem with ⟨x, hx⟩
        have hu0 : u = ⟨0, mem_closedBall_self zero_le_one⟩ := ((hHit_only x u).mp hx).2
        rw [hu0] at hu; simp at hu; linarith
  have hDc_disj_Dm : Disjoint (D_c.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hDc_disj_M.mono_right hDm_open_sub
  have hHit_only_m : ∀ u q : ClosedD2, D_self.disc.core u = D_m.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩ := fun u q => by
    rw [hDm_coreEq q]; exact hHit_only u q
  have hHit_nodp : ∀ u : ClosedD2, D_self.disc.core u = D_self.disc.core u_hit → u = u_hit := fun u hEq => by
    have h0 : D_self.disc.core u = D_m.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
      hEq.trans ((hHit_only_m u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩)
    exact ((hHit_only_m u ⟨0, mem_closedBall_self zero_le_one⟩).mp h0).1
  -- Step 3: Shrink `V_seam` to `V_seam' := V_seam \ (D_c.disc.core '' closedBall 0 r_in)` enclosing all DPs and crossings of `D_c`!
  let S_c_pts : Set ClosedD2 :=
    (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_c.disc.core p.1 = D_c.disc.core p.2}) ∪
    (Prod.snd '' {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_c.disc.core p.2})
  have hScpts_fin : S_c_pts.Finite := (hDc_fin.image _).union (hCr_fin.image _)
  have hScpts_lt1 : ∀ u ∈ S_c_pts, ‖(u : Euc 2)‖ < 1 := by
    rintro u (⟨⟨a, b⟩, ⟨hab, hEq⟩, rfl⟩ | ⟨⟨x, a⟩, hEq, rfl⟩)
    · exact mem_ball_zero_iff.mp (smoothCap_core_dp_open D_c hab hEq).1
    · exact mem_ball_zero_iff.mp (smoothCap_core_mem_openD2_of_not_bdy D_c fun hb =>
        Set.disjoint_left.mp hD_disj_Vseam ⟨x, hEq⟩ (hVseam_bdy hb))
  have hex_rin : ∃ r_in : ℝ, 0 < r_in ∧ r_in < 1 ∧ ∀ u ∈ S_c_pts, ‖(u : Euc 2)‖ < r_in := by
    let F := hScpts_fin.toFinset
    by_cases hne : F.Nonempty
    · let M_rad : ℝ := F.sup' hne (fun u : ClosedD2 => ‖(u : Euc 2)‖)
      have hM_lt1 : M_rad < 1 := (Finset.sup'_lt_iff hne).mpr fun u hu => hScpts_lt1 u ((hScpts_fin.mem_toFinset).mp hu)
      have hM_nonneg : 0 ≤ M_rad := le_trans (norm_nonneg _) (Finset.le_sup' (fun u : ClosedD2 => ‖(u : Euc 2)‖) hne.choose_spec)
      refine ⟨(M_rad + 1) / 2, by linarith, by linarith, fun u hu => ?_⟩
      have hle : ‖(u : Euc 2)‖ ≤ M_rad := Finset.le_sup' (fun v : ClosedD2 => ‖(v : Euc 2)‖) ((hScpts_fin.mem_toFinset).mpr hu)
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun u hu => absurd ⟨u, (hScpts_fin.mem_toFinset).mpr hu⟩ hne⟩
  obtain ⟨r_in, hrin_pos, hrin_lt1, hrin_all⟩ := hex_rin
  let K_cin : Set M := D_c.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_in}
  have hKcin_cl : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D_c.disc.core.continuous).isClosed
  let V_seam' : Set M := V_seam ∩ K_cinᶜ
  have hVs'_open : IsOpen V_seam' := hVseam_open.inter hKcin_cl.isOpen_compl
  have hVs'_sub : V_seam' ⊆ V_seam := inter_subset_left
  have hVs'_bdy : range b_merid.map ⊆ V_seam' := fun m hm =>
    ⟨hVseam_bdy hm, by
      rintro ⟨u, hu, rfl⟩
      exact smoothCap_core_not_mem_bdy_of_openD2 D_c (mem_ball_zero_iff.mpr (lt_of_le_of_lt hu hrin_lt1)) hm⟩
  -- Step 4: Build the local diagonal guiding disc `F_aux` with exact `target_flip := decide (s₀ = δ_sgn)`!
  let s₀ : ℤ := manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0
  have hs₀_pm : s₀ = 1 ∨ s₀ = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHit_sign_pm
  let target_flip : Bool := decide (s₀ = δ_sgn)
  have hflip_formula : (if target_flip then (1 : ℤ) else -1) * s₀ = δ_sgn := by
    rcases hs₀_pm with h1 | h1 <;> rcases hδ_pm with h2 | h2 <;> simp [target_flip, h1, h2]
  let S_selfDP_M : Set M := (fun p : ClosedD2 × ClosedD2 => D_self.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}
  have hSelfDP_M_cl : IsClosed S_selfDP_M := (hSelf_fin.image _).isClosed
  let A_avoid : Set M := range D_c.disc.framing ∪ range b_self.map ∪ S_selfDP_M
  have hA_cl : IsClosed A_avoid :=
    ((isCompact_range D_c.disc.framing.continuous).isClosed.union
      (isCompact_range b_self.isEmbedding.continuous).isClosed).union hSelfDP_M_cl
  have hp_hit_in_Mopen : D_self.disc.core u_hit ∈ D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    have heq := (hHit_only_m u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩
    exact ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      Metric.mem_ball_self zero_lt_one, heq.symm⟩
  have hp_not_Dc : D_self.disc.core u_hit ∉ range D_c.disc.framing := fun hmem => by
    rcases sepCap_range_subset_open_union_boundary D_c hmem with hopen | hbdy
    · exact Set.disjoint_left.mp hDc_disj_Dm hopen hp_hit_in_Mopen
    · exact Set.disjoint_left.mp D_m.open_disj_bdy hp_hit_in_Mopen hbdy
  have hp_not_bSelf : D_self.disc.core u_hit ∉ range b_self.map :=
    smoothCap_core_not_mem_bdy_of_openD2 D_self hu_open
  have hp_not_selfDP : D_self.disc.core u_hit ∉ S_selfDP_M := by
    rintro ⟨⟨a, b⟩, ⟨hab, hEq⟩, ha⟩
    have ha' : a = u_hit := hHit_nodp a ha
    have hb' : b = u_hit := hHit_nodp b (hEq.symm.trans ha)
    exact hab (ha'.trans hb'.symm)
  have hp_not_A : D_self.disc.core u_hit ∉ A_avoid := by
    rintro ((h1 | h2) | h3)
    · exact hp_not_Dc h1
    · exact hp_not_bSelf h2
    · exact hp_not_selfDP h3
  let V_hit : Set M := U_room ∩ C_avoidᶜ
  have hVhit_open : IsOpen V_hit := hU_open.inter hC_cpt.isClosed.isOpen_compl
  have hVhit_mem : D_self.disc.core u_hit ∈ V_hit :=
    ⟨hD_open_U ⟨(u_hit, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩, hHit_not_C⟩
  obtain ⟨c, D_m', b_F, F_aux, y_D, x_start, x_end, w_hit,
      hc_pos, hc_64, hyD_eq, hyD_open, hxs_eq, hxe_eq, hwhit_eq, hwhit_norm,
      hDm'_rng, hDm'_open, hDm'_col, hDm'_inj, hDm'_only, hDm'_sign_eq,
      hF_bij, hF_inj, hF_in_Vhit, hF_disj_A, hF_not_phit,
      hDF_eq, hDF_tr, hMF_eq, hMF_tr, hProd_eq, hD_uniq_F, hM'_uniq_F, hM'col_disj_F, hbM_disj_F⟩ :=
    exists_local_diag_guiding_disc_4d orient D_self D_m hDm_inj hu_open hHit_only_m
      (by rwa [hDm_coreMap]) hHit_nodp V_hit hVhit_open hVhit_mem (hU_K.mono_left inter_subset_left)
      A_avoid hA_cl hp_not_A target_flip
  -- Step 5: Pick `ρ_cap := min (c / 4) (r_dp / 2)` separating `y_D` from all self-DPs, crossings with `D_c`, and `u_hit`!
  let S_excl : Set (Euc 2) :=
    ((fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}) ∪
    ((fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
      {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_c.disc.core p.2}) ∪
    {u_hit.1}
  have hSexcl_fin : S_excl.Finite := ((hSelf_fin.image _).union (hCr_fin.image _)).union (Set.finite_singleton _)
  have hyD_not_excl : y_D ∉ S_excl := by
    rintro ((⟨⟨a, b⟩, ⟨hab, hEq⟩, rfl⟩ | ⟨⟨a, u⟩, hEq, rfl⟩) | hy_u)
    · have hmF : D_self.disc.core a ∈ range F_aux.framing := by
        rw [smoothCap_core_eq_discCoreMap4D D_self.disc a, hDF_eq]
        have hxs_cl : x_start ∈ ClosedD2 := by
          rw [hxs_eq, mem_closedBall_zero_iff]
          have hsq : ‖WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0])]
        exact F_aux.range_core_subset ⟨⟨x_start, hxs_cl⟩, smoothCap_core_eq_discCoreMap4D F_aux _⟩
      exact Set.disjoint_left.mp hF_disj_A hmF (Or.inr ⟨(a, b), ⟨hab, hEq⟩, rfl⟩)
    · have hmF : D_self.disc.core a ∈ range F_aux.framing := by
        rw [smoothCap_core_eq_discCoreMap4D D_self.disc a, hDF_eq]
        have hxs_cl : x_start ∈ ClosedD2 := by
          rw [hxs_eq, mem_closedBall_zero_iff]
          have hsq : ‖WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0])]
        exact F_aux.range_core_subset ⟨⟨x_start, hxs_cl⟩, smoothCap_core_eq_discCoreMap4D F_aux _⟩
      exact Set.disjoint_left.mp hF_disj_A hmF (Or.inl (Or.inl (D_c.disc.range_core_subset ⟨u, hEq.symm⟩)))
    · have hdist : ‖y_D - u_hit.1‖ = c := by
        rw [hyD_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        have h1 : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ = 1 := by
          have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0])]
        rw [h1, mul_one]
      have hy_u' : y_D = u_hit.1 := hy_u
      rw [hy_u', sub_self, norm_zero] at hdist; linarith
  obtain ⟨r_dp, hrdp_pos, hrdp_sub⟩ :=
    Metric.isOpen_iff.mp hSexcl_fin.isClosed.isOpen_compl y_D hyD_not_excl
  let ρ_cap : ℝ := min (c / 4) (r_dp / 2)
  have hρcap_pos : 0 < ρ_cap := lt_min (by positivity) (by positivity)
  -- Step 6: Invoke `disc_tube_along_guiding_arc_into_cap_4d` with `Z = ∅`, `F = F_aux`, `D_merid = D_m'`, `D_contr = D_c`!
  let C_ext : Set M := C_avoid ∪ range b_self.map
  have hCext_cpt : IsCompact C_ext := hC_cpt.union (isCompact_range b_self.isEmbedding.continuous)
  have hF_core_sub_Vhit : discCoreMap4D F_aux '' (OpenD2 \ ∅) ⊆ V_hit := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← smoothCap_core_eq_discCoreMap4D F_aux ⟨x, ball_subset_closedBall hx.1⟩]
    exact hF_in_Vhit (F_aux.range_core_subset ⟨⟨x, ball_subset_closedBall hx.1⟩, rfl⟩)
  have hF_core_disj_A : Disjoint (discCoreMap4D F_aux '' (OpenD2 \ ∅)) A_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hA
    rw [← smoothCap_core_eq_discCoreMap4D F_aux ⟨x, ball_subset_closedBall hx.1⟩] at hA
    exact Set.disjoint_left.mp hF_disj_A (F_aux.range_core_subset ⟨⟨x, ball_subset_closedBall hx.1⟩, rfl⟩) hA
  have hCext_disj : Disjoint (discCoreMap4D F_aux '' (OpenD2 \ ∅)) C_ext :=
    Disjoint.union_right
      (Set.disjoint_left.mpr fun _ hx hC => (hF_core_sub_Vhit hx).2 hC)
      (hF_core_disj_A.mono_right (subset_union_right.trans subset_union_left))
  have hBdy_avoid_Cext : Disjoint (range b_merid.map) C_ext :=
    hBdy_avoid_C.union_right (hbD_disj_Vseam.symm.mono_left hVseam_bdy)
  have hxs_open : x_start ∈ OpenD2 := by
    rw [hxs_eq, mem_ball_zero_iff]
    have hsq : ‖WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0])]
  have hxe_open : x_end ∈ OpenD2 := by
    rw [hxe_eq, mem_ball_zero_iff]
    have hsq : ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])]
  have hxse_ne : x_start ≠ x_end := fun h => by
    rw [hxs_eq, hxe_eq] at h
    have h0 := congrArg (fun z : Euc 2 => z 0) h; simp at h0; norm_num at h0
  have hF_core_sub_rng : discCoreMap4D F_aux '' (OpenD2 \ ∅) ⊆ range F_aux.core := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx.1⟩, smoothCap_core_eq_discCoreMap4D F_aux _⟩
  obtain ⟨D', flip_b, D_cz, _F_cap, ρ₀, δ_s, _r_in_t, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, hBall_open, hδs_pos, hδs_le, _, _, hrout_le,
      _, hKarc_sub, _, _, hUtube_sub, hFtube_disj_Cext,
      _, hVs0_sub_Vs', _, hVs0_disj_Cext, _, hFlipSign,
      hDcz_fr, hDcz_co, hDcz_dp, hDcz_fin, hDcz_nt, hDcz_bal,
      hD'_bij, hZ1_eq, hZ1_nhds, _, hZ3a_eq, hZ3a_nhds,
      hZ3_seam, hZ3_col, hZ3_merid, hZ3_merid_nhds,
      hZ3b_inj, hZ3a_disj_Z3b, hZ2_inj, _, hZ2_disj_Z1, hZ2_disj_Z3, _,
      hD'_rng, hD'_open, hD'_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d orient F_aux hF_bij D_self D_m' hDm'_inj D_c
      (by rw [hDm'_open]; exact hDc_disj_Dm) hDc_tr hDc_fin hDc_nt hDc_bal
      hxs_open hxe_open hxse_ne Set.finite_empty (Set.notMem_empty _) (Set.notMem_empty _) hyD_open
      hDF_eq hDF_tr hMF_eq hMF_tr
      (fun x₁ x₂ hx₁ hx₂ hEq => by
        have h1 := hF_inj (a₁ := (⟨x₁, ball_subset_closedBall hx₁.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
          (a₂ := (⟨x₂, ball_subset_closedBall hx₂.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
          (by rw [← F_aux.extMap_eq, ← F_aux.extMap_eq]; exact hEq)
        exact congrArg (fun p : StandardHandle => (p.1 : Euc 2)) h1)
      (fun x₁ hx₁ x₂ hEq => by
        have h1 := hF_inj (a₁ := (x₂, ⟨0, mem_closedBall_self zero_le_one⟩))
          (a₂ := (⟨x₁, ball_subset_closedBall hx₁.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
          (by rw [← F_aux.extMap_eq (⟨x₁, ball_subset_closedBall hx₁.1⟩, _)]; exact hEq)
        exact congrArg (fun p : StandardHandle => (p.1 : Euc 2)) h1)
      (fun x hx => hD_uniq_F x (hF_core_sub_rng hx))
      (fun w hw => hM'_uniq_F w (hF_core_sub_rng hw))
      (hM'col_disj_F.mono_right hF_core_sub_rng)
      (hF_core_disj_A.symm.mono_left (D_c.disc.range_core_subset.trans (subset_union_left.trans subset_union_left)))
      V_seam' hVs'_open hVs'_bdy (hVseam_K.mono_left hVs'_sub)
      (hbM_disj_F.mono_right hF_core_sub_rng)
      hCext_cpt hCext_disj hBdy_avoid_Cext zero_lt_one hρcap_pos
  -- Step 7: Verify `D_out : SmoothCap4D b_self`, room containment, and exact `flip_b = target_flip`!
  have hflip_eq : flip_b = target_flip := by
    have hEq : (if flip_b then (-1 : ℤ) else 1) = (if target_flip then (-1 : ℤ) else 1) :=
      hFlipSign.trans hProd_eq
    revert hEq
    generalize target_flip = tf
    intro hEq
    cases flip_b <;> cases tf <;> first | rfl | (exfalso; norm_num at hEq)
  have hUtube_in_F : U_tube ⊆ range F_aux.framing := by
    rintro x hx
    rcases hUtube_sub hx with ⟨z, ⟨⟨u, v⟩, ⟨huK, hvB⟩, rfl⟩, rfl⟩
    have huD : u ∈ ClosedD2 := ball_subset_closedBall (hKarc_sub huK).1
    have hvD : v ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hv1 : ‖v‖ < r_out := mem_ball_zero_iff.mp hvB
      have hr1 : r_out ≤ 1 := hrout_le.trans (min_le_left _ _)
      linarith
    exact ⟨(⟨u, huD⟩, ⟨v, hvD⟩), (F_aux.extMap_eq _).symm⟩
  have hUtube_in_Usdiff : U_tube ⊆ U_room \ C_avoid := hUtube_in_F.trans hF_in_Vhit
  have hUtube_in_U : U_tube ⊆ U_room := hUtube_in_Usdiff.trans sdiff_subset
  have hVs0_in_Usdiff : V_s0 ⊆ U_room \ C_avoid := fun x hx =>
    ⟨hVseam_U (hVs'_sub (hVs0_sub_Vs' hx)), fun hC => Set.disjoint_left.mp hVs0_disj_Cext hx (Or.inl hC)⟩
  have hUtube_disj_Cext : Disjoint U_tube C_ext := hFtube_disj_Cext.mono_left hUtube_sub
  have hD'_open_disj_bdy : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (range b_self.map) := by
    refine ((((D_self.open_disj_bdy.union_left
      (hUtube_disj_Cext.mono_right subset_union_right)).union_left
      hbD_disj_Dc.symm).union_left
      (by rw [hDm'_rng]; exact (hbD_disj_merid.mono_right hDm_rng_sub).symm)).union_left
      (hVs0_disj_Cext.mono_right subset_union_right)).mono_left hD'_open
  let D_out : SmoothCap4D b_self := ⟨D', hD'_bij, hD'_open_disj_bdy⟩
  -- Step 8: Geometry of `ρ₀`, `ψ`, `x_hit`, and simple-locus diffeomorphism `(h_fwd, h_inv)` between `D_cz` and `D_c`!
  have hρ₀_le_quarter : ρ₀ ≤ 1 / 4 := hρ₀_le.trans (min_le_right _ _)
  have hρ₀_le_c4 : ρ₀ ≤ c / 4 := (hρ₀_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₀_lt_rdp : ρ₀ < r_dp := by
    have h1 : ρ₀ ≤ r_dp / 2 := (hρ₀_le.trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hQuarterSq_lt_inner : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith
  have hInner_lt_half : (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) < 1 / 2 * ρ₀ ^ 2 := by
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith
  let sc : ℝ := 1 / 2 * ρ₀ ^ 2
  have hsc_pos : 0 < sc := by positivity
  let ψ (q : Euc 2) : Euc 2 := sc⁻¹ • (q - y_D)
  let ψ_inv (u : Euc 2) : Euc 2 := y_D + sc • u
  have hψ_eq : ∀ q : Euc 2, ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)) = ψ q := fun q => by
    dsimp only [ψ, sc]; rw [smul_smul]; congr 1; field_simp
  have hψ_left : ∀ u : Euc 2, ψ (ψ_inv u) = u := fun u => by
    dsimp only [ψ, ψ_inv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsc_pos.ne', one_smul]
  have hψ_right : ∀ q : Euc 2, ψ_inv (ψ q) = q := fun q => by
    dsimp only [ψ, ψ_inv]; rw [smul_smul, mul_inv_cancel₀ hsc_pos.ne', one_smul, add_sub_cancel]
  have hψ_norm : ∀ q : Euc 2, ‖ψ q‖ = sc⁻¹ * ‖q - y_D‖ := fun q => by
    dsimp only [ψ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsc_pos]
  have hψinv_dist : ∀ u : Euc 2, ‖ψ_inv u - y_D‖ = sc * ‖u‖ := fun u => by
    dsimp only [ψ_inv]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
  -- Define `ψ_m` and `x_hit`, check `x_hit` lies strictly in Zone 3b, and `ψ_m x_hit = w_hit.1`!
  let ψ_m : Euc 2 → Euc 2 := fun q => flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))
  let x_hit : Euc 2 := y_D + (ρ₀ / 2) • (ρ₀ • circleInv2D (flipEuc2 flip_b w_hit.1))
  have hflw_ne : flipEuc2 flip_b w_hit.1 ≠ 0 := norm_pos_iff.mp (by rw [flipEuc2_norm, hwhit_norm]; exact hc_pos)
  have hxhit_dist : ‖x_hit - y_D‖ = ρ₀ ^ 2 / (2 * c) := by
    dsimp only [x_hit]
    rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (half_pos hρ₀_pos), abs_of_pos hρ₀_pos, circleInv2D_norm hflw_ne, flipEuc2_norm, hwhit_norm]
    field_simp [hc_pos.ne']
  have hxhit_lo : 5 / 8 * ρ₀ ^ 2 < ‖x_hit - y_D‖ := by
    rw [hxhit_dist, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    nlinarith [hc_64, hc_pos]
  have hxhit_hi : ‖x_hit - y_D‖ < 1 / 2 * ρ₀ := by
    rw [hxhit_dist, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
    nlinarith [hρ₀_le_c4, hρ₀_pos, hc_pos]
  have hxhit_ne_yD : x_hit ≠ y_D := fun h => by
    rw [h, sub_self, norm_zero] at hxhit_lo; nlinarith [sq_pos_of_pos hρ₀_pos]
  have hxhit_cl : x_hit ∈ ClosedD2 :=
    ball_subset_closedBall (hBall_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith))
  have hcircle_smul : ∀ {s : ℝ} {v : Euc 2}, 0 < s → v ≠ 0 → circleInv2D (s • v) = s⁻¹ • circleInv2D v := by
    intro s v hs hv; unfold circleInv2D
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, mul_inv, smul_smul, smul_smul]
    congr 1; field_simp [hs.ne', (norm_pos_iff.mpr hv).ne']
  have hψm_xhit : ψ_m x_hit = w_hit.1 := by
    dsimp only [ψ_m, x_hit]
    rw [add_sub_cancel_left, inv_smul_smul₀ (half_pos hρ₀_pos).ne',
      hcircle_smul hρ₀_pos (circleInv2D_ne_zero hflw_ne), circleInv2D_invol hflw_ne,
      smul_inv_smul₀ hρ₀_pos.ne', flipEuc2_involutive]
  have hψm_inj : ∀ q : Euc 2, q ≠ y_D → ψ_m q = w_hit.1 → q = x_hit := fun q hq hEq => by
    have h1 := congrArg (flipEuc2 flip_b) hEq
    dsimp only [ψ_m] at h1; rw [flipEuc2_involutive] at h1
    have hq_ne : (ρ₀ / 2)⁻¹ • (q - y_D) ≠ 0 := smul_ne_zero (inv_ne_zero (half_pos hρ₀_pos).ne') (sub_ne_zero.mpr hq)
    have h2 : circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)) = ρ₀⁻¹ • flipEuc2 flip_b w_hit.1 := by
      have := congrArg (fun v : Euc 2 => ρ₀⁻¹ • v) h1
      simpa [inv_smul_smul₀ hρ₀_pos.ne'] using this
    have h3 : (ρ₀ / 2)⁻¹ • (q - y_D) = ρ₀ • circleInv2D (flipEuc2 flip_b w_hit.1) := by
      have := congrArg circleInv2D h2
      rw [circleInv2D_invol hq_ne, hcircle_smul (inv_pos.mpr hρ₀_pos) hflw_ne, inv_inv] at this
      exact this
    have h4 : y_D + (ρ₀ / 2) • ((ρ₀ / 2)⁻¹ • (q - y_D)) = x_hit :=
      congrArg (fun v : Euc 2 => y_D + (ρ₀ / 2) • v) h3
    rwa [smul_inv_smul₀ (half_pos hρ₀_pos).ne', add_sub_cancel] at h4
  have huhit_dist : ‖u_hit.1 - y_D‖ = c := by
    rw [hyD_eq, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have h1 : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0])]
    rw [h1, mul_one]
  have huhit_gt_ρ₀ : ρ₀ < ‖u_hit.1 - y_D‖ := by rw [huhit_dist]; linarith [hρ₀_le_c4, hc_pos]
  have hD'_uhit_xhit : D'.core u_hit = D'.core ⟨x_hit, hxhit_cl⟩ := by
    rw [hZ1_eq u_hit huhit_gt_ρ₀.le, hZ3_merid ⟨x_hit, hxhit_cl⟩ hxhit_lo.le hxhit_hi]
    change D_self.disc.core u_hit = discCoreMap4D D_m'.disc (ψ_m x_hit)
    rw [hψm_xhit, ← smoothCap_core_eq_discCoreMap4D D_m'.disc w_hit]
    exact (hDm'_only u_hit w_hit).mpr ⟨rfl, rfl⟩
  -- Exact sign at `(u_hit, x_hit)` and `(x_hit, u_hit)` equals `δ_sgn`!
  have hDm'_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_m'.disc) :=
    D_m'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hDm'_diff_at : ∀ w : Euc 2,
      DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_m'.disc w) ∘ discCoreMap4D D_m'.disc) w := fun w => by
    let ch := chartAt Euc4 (discCoreMap4D D_m'.disc w)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source _ _))).comp w
        hDm'_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hSign_uhit_xhit :
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') u_hit.1 x_hit = δ_sgn := by
    rw [manifoldTransverseSign4D_congr_nhds orient
      (hZ1_nhds u_hit.1 hu_open huhit_gt_ρ₀) (hZ3_merid_nhds x_hit hxhit_lo hxhit_hi)]
    obtain ⟨hψm_diff, hψm_det_ne, hψm_det_sgn⟩ := det_fderiv_zone3b_map_sign flip_b y_D hρ₀_pos hxhit_ne_yD
    have hEq_core : discCoreMap4D D_self.disc u_hit.1 = discCoreMap4D D_m'.disc (ψ_m x_hit) := by
      rw [hψm_xhit, ← smoothCap_core_eq_discCoreMap4D D_self.disc u_hit, ← smoothCap_core_eq_discCoreMap4D D_m'.disc w_hit]
      exact (hDm'_only u_hit w_hit).mpr ⟨rfl, rfl⟩
    have hcomp := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discCoreMap4D D_self.disc) (β := discCoreMap4D D_m'.disc) (h := ψ_m) (x := u_hit.1) (y := x_hit)
      (by rw [hEq_core]; exact hDm'_diff_at (ψ_m x_hit)) hψm_diff hψm_det_ne
    change manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_m'.disc ∘ ψ_m) u_hit.1 x_hit = δ_sgn
    rw [hcomp, hψm_det_sgn, hψm_xhit, hDm'_sign_eq, hDm_coreMap, hflip_eq]
    exact hflip_formula
  have hSign_xhit_uhit :
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x_hit u_hit.1 = δ_sgn := by
    have hEq_core : discCoreMap4D D' u_hit.1 = discCoreMap4D D' x_hit := by
      rw [← smoothCap_core_eq_discCoreMap4D D' u_hit, ← smoothCap_core_eq_discCoreMap4D D' ⟨x_hit, hxhit_cl⟩]
      exact hD'_uhit_xhit
    exact (manifoldTransverseSign4D_symm orient (discCoreMap4D D') (discCoreMap4D D') u_hit.1 x_hit hEq_core).trans
      hSign_uhit_xhit
  -- Step 9: Simple-locus diffeomorphism `h_fwd : U_cz → U_c` and its inverse `h_inv : U_c → U_cz`!
  have hBdy_fl : range (b_merid.flipU flip_b).map = range b_merid.map := FramedDiskBoundary.range_flipU b_merid flip_b
  obtain ⟨h_fwd, ε_cz, hεcz_pm, hF1_fin, hF2_fin, hfwd_maps, hfwd_inj, hfwd_surj, hfwd_cd,
      hfwd_nhds, hfwd_diff, hP1_in_Dcz⟩ :=
    smoothCap_same_core_range_diffeo_on_simple_4d orient D_c D_cz hDcz_co hBdy_fl hDc_fin hDc_tr
      (fun x y hxy hEq => (hDcz_dp x y hxy hEq).2.2)
  obtain ⟨h_inv, _, _, _, _, hinv_maps, _, _, hinv_cd, hinv_nhds, _, _⟩ :=
    smoothCap_same_core_range_diffeo_on_simple_4d orient D_cz D_c hDcz_co.symm hBdy_fl.symm hDcz_fin
      (fun x y hxy hEq => (hDcz_dp x y hxy hEq).2.2) hDc_tr
  let P_c : Set M := (fun p : ClosedD2 × ClosedD2 => D_c.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_c.disc.core p.1 = D_c.disc.core p.2}
  let F_c : Set (Euc 2) := Subtype.val '' {u : ClosedD2 | D_c.disc.core u ∈ P_c}
  let F_cz : Set (Euc 2) := Subtype.val '' {q : ClosedD2 | D_cz.disc.core q ∈ P_c}
  let U_c : Set (Euc 2) := OpenD2 \ F_c
  let U_cz : Set (Euc 2) := OpenD2 \ F_cz
  -- `P_cz = P_c` (same set of self-DP image points!):
  have hPcz_eq_Pc :
      (fun p : ClosedD2 × ClosedD2 => D_cz.disc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2} = P_c := by
    ext m; constructor
    · rintro ⟨⟨q₁, q₂⟩, ⟨hq12, hEq⟩, rfl⟩
      by_contra hm_not
      obtain ⟨hq1_o, hq2_o⟩ := smoothCap_core_dp_open D_cz hq12 hEq
      have hq1_U : (q₁ : Euc 2) ∈ U_cz := ⟨hq1_o, by
        rintro ⟨q', hq'P, hval⟩
        simp only [mem_ofPred_eq] at hq'P
        rw [Subtype.ext hval] at hq'P
        exact hm_not hq'P⟩
      have hq2_U : (q₂ : Euc 2) ∈ U_cz := ⟨hq2_o, by
        rintro ⟨q', hq'P, hval⟩
        simp only [mem_ofPred_eq] at hq'P
        rw [Subtype.ext hval, ← hEq] at hq'P
        exact hm_not hq'P⟩
      have he1 := (hfwd_nhds q₁.1 hq1_U).self_of_nhds
      have he2 := (hfwd_nhds q₂.1 hq2_U).self_of_nhds
      have hu1_U : h_fwd q₁.1 ∈ U_c := hfwd_maps hq1_U
      have hu2_U : h_fwd q₂.1 ∈ U_c := hfwd_maps hq2_U
      have hEq12 : D_c.disc.core ⟨h_fwd q₁.1, ball_subset_closedBall hu1_U.1⟩ =
          D_c.disc.core ⟨h_fwd q₂.1, ball_subset_closedBall hu2_U.1⟩ := by
        rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]
        exact he1.symm.trans ((smoothCap_core_eq_discCoreMap4D D_cz.disc q₁).symm.trans
          (hEq.trans ((smoothCap_core_eq_discCoreMap4D D_cz.disc q₂).trans he2)))
      have hh_eq : h_fwd q₁.1 = h_fwd q₂.1 := by
        by_contra hne
        have hmP : D_c.disc.core ⟨h_fwd q₁.1, ball_subset_closedBall hu1_U.1⟩ ∈ P_c :=
          ⟨(⟨h_fwd q₁.1, ball_subset_closedBall hu1_U.1⟩, ⟨h_fwd q₂.1, ball_subset_closedBall hu2_U.1⟩),
            ⟨fun h => hne (congrArg Subtype.val h), hEq12⟩, rfl⟩
        exact hu1_U.2 ⟨⟨h_fwd q₁.1, ball_subset_closedBall hu1_U.1⟩, hmP, rfl⟩
      exact hq12 (Subtype.ext (hfwd_inj hq1_U hq2_U hh_eq))
    · intro hm; obtain ⟨q₁, q₂, hq12, h1, h2⟩ := hP1_in_Dcz m hm
      exact ⟨(q₁, q₂), ⟨hq12, h1.trans h2.symm⟩, h1⟩
  have hUc_eq_dom : OpenD2 \ (Subtype.val '' {u : ClosedD2 | D_c.disc.core u ∈
      (fun p : ClosedD2 × ClosedD2 => D_cz.disc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}}) = U_c := by
    rw [hPcz_eq_Pc]
  have hUcz_eq_cod : OpenD2 \ (Subtype.val '' {q : ClosedD2 | D_cz.disc.core q ∈
      (fun p : ClosedD2 × ClosedD2 => D_cz.disc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}}) = U_cz := by
    rw [hPcz_eq_Pc]
  have hinv_maps' : MapsTo h_inv U_c U_cz := by rwa [hUc_eq_dom, hUcz_eq_cod] at hinv_maps
  have hinv_cont : ContinuousOn h_inv U_c := (hUc_eq_dom ▸ hinv_cd).continuousOn
  have hfwd_inv : ∀ u ∈ U_c, h_fwd (h_inv u) = u := fun u hu => by
    have hq_U : h_inv u ∈ U_cz := hinv_maps' hu
    have he1 := (hinv_nhds u (hUc_eq_dom.symm ▸ hu)).self_of_nhds
    have he2 := (hfwd_nhds (h_inv u) hq_U).self_of_nhds
    have hfu_U : h_fwd (h_inv u) ∈ U_c := hfwd_maps hq_U
    have hEqC : D_c.disc.core ⟨h_fwd (h_inv u), ball_subset_closedBall hfu_U.1⟩ =
        D_c.disc.core ⟨u, ball_subset_closedBall hu.1⟩ := by
      rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]
      exact he2.symm.trans he1.symm
    by_contra hne
    exact hu.2 ⟨⟨u, ball_subset_closedBall hu.1⟩,
      ⟨(⟨u, ball_subset_closedBall hu.1⟩, ⟨h_fwd (h_inv u), ball_subset_closedBall hfu_U.1⟩),
        ⟨fun h => hne (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩, rfl⟩
  have hinv_fwd : ∀ q ∈ U_cz, h_inv (h_fwd q) = q := fun q hq =>
    hfwd_inj (hinv_maps' (hfwd_maps hq)) hq (hfwd_inv (h_fwd q) (hfwd_maps hq))
  -- Key connectedness bound: if `D_c` has a self-DP, EVERY `u ∈ ball 0 r_in \ F_c` has `‖h_inv u‖ < 1 - δ_s`!
  have hinv_lt_inner : ∀ (u : ClosedD2), (∃ x : ClosedD2, D_self.disc.core x = D_c.disc.core u) →
      u.1 ∈ U_c ∧ ‖h_inv u.1‖ < 1 - δ_s := by
    rintro u ⟨x, hxEq⟩
    have hu_rin : ‖(u : Euc 2)‖ < r_in := hrin_all u (Or.inr ⟨(x, u), hxEq, rfl⟩)
    have hu_notFc : u.1 ∉ F_c := by
      rintro ⟨v, ⟨⟨a, b⟩, ⟨hab, hEq⟩, ha⟩, hval⟩
      have hvu : v = u := Subtype.ext hval
      rw [hvu] at ha
      exact hNT_c x a b hab hEq (ha.trans hxEq.symm)
    have hu_Uc : u.1 ∈ U_c := ⟨mem_ball_zero_iff.mpr (hu_rin.trans hrin_lt1), hu_notFc⟩
    refine ⟨hu_Uc, ?_⟩
    -- Since `(x, u)` witnesses `¬ Disjoint (range D_self.core) (range D_c.core)`, `D_c` has a self-DP `m_dp ∈ P_c`!
    have hhas_dp : ∃ a b : ClosedD2, a ≠ b ∧ D_c.disc.core a = D_c.disc.core b :=
      hDc_hasDP_or_disj.resolve_right fun hdisj => Set.disjoint_left.mp hdisj ⟨x, rfl⟩ ⟨u, hxEq.symm⟩
    obtain ⟨a_dp, b_dp, hab_dp, hEq_dp⟩ := hhas_dp
    let m_dp : M := D_c.disc.core a_dp
    have hm_Pc : m_dp ∈ P_c := ⟨(a_dp, b_dp), ⟨hab_dp, hEq_dp⟩, rfl⟩
    -- `E := h_inv '' (ball 0 r_in \ F_c)` is preconnected, disjoint from `{‖q‖ = 1 - δ_s}`, and meets `{‖q‖ < 1 - δ_s}`!
    let B_in : Set (Euc 2) := Metric.ball (0 : Euc 2) r_in \ F_c
    have hBin_sub_Uc : B_in ⊆ U_c := fun w hw =>
      ⟨Metric.ball_subset_ball hrin_lt1.le hw.1, hw.2⟩
    have hBin_conn : IsPreconnected B_in := isPreconnected_ball_sdiff_finite hrin_pos hF1_fin
    let E : Set (Euc 2) := h_inv '' B_in
    have hE_conn : IsPreconnected E := hBin_conn.image h_inv (hinv_cont.mono hBin_sub_Uc)
    have hE_ne_circ : ∀ q ∈ E, ‖q‖ ≠ 1 - δ_s := by
      rintro q ⟨w, hwB, rfl⟩ hnorm
      have hw_Uc : w ∈ U_c := hBin_sub_Uc hwB
      have hq_dist : ‖ψ_inv (h_inv w) - y_D‖ = (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
        rw [hψinv_dist, hnorm]; dsimp only [sc]; ring
      have hq_cl : ψ_inv (h_inv w) ∈ ClosedD2 :=
        ball_subset_closedBall (hBall_open (by
          rw [Metric.mem_closedBall, dist_eq_norm, hq_dist]
          nlinarith [hδs_pos, hρ₀_pos, hρ₀_le_quarter]))
      have h1 : D'.core ⟨ψ_inv (h_inv w), hq_cl⟩ = discCoreMap4D D_cz.disc (h_inv w) := by
        rw [hZ3a_eq ⟨ψ_inv (h_inv w), hq_cl⟩ hq_dist.le, hψ_eq, hψ_left]
      have h2 : D'.core ⟨ψ_inv (h_inv w), hq_cl⟩ ∈ V_s0 :=
        hZ3_seam ⟨ψ_inv (h_inv w), hq_cl⟩ hq_dist.ge (by linarith [hInner_lt_half])
      have h3 : discCoreMap4D D_cz.disc (h_inv w) = discCoreMap4D D_c.disc w :=
        ((hinv_nhds w (hUc_eq_dom.symm ▸ hw_Uc)).self_of_nhds).symm
      have h4 : D'.core ⟨ψ_inv (h_inv w), hq_cl⟩ ∈ K_cin := by
        rw [h1, h3, ← smoothCap_core_eq_discCoreMap4D D_c.disc ⟨w, ball_subset_closedBall hw_Uc.1⟩]
        exact ⟨⟨w, ball_subset_closedBall hw_Uc.1⟩, (mem_ball_zero_iff.mp hwB.1).le, rfl⟩
      exact (hVs0_sub_Vs' h2).2 h4
    -- Find `q₀ ∈ E` with `‖q₀‖ < 1/2 < 1 - δ_s` close to a `D_cz`-preimage of `m_dp`!
    obtain ⟨x_dp, y_dp, hxy_dp, hx_dp_m, hy_dp_m⟩ := hP1_in_Dcz m_dp hm_Pc
    have hxdp_half : ‖(x_dp : Euc 2)‖ < 1 / 2 := (hDcz_dp x_dp y_dp hxy_dp (hx_dp_m.trans hy_dp_m.symm)).1
    let K_cfar : Set M := D_c.disc.core '' {v : ClosedD2 | r_in ≤ ‖(v : Euc 2)‖}
    have hKcfar_cl : IsClosed K_cfar :=
      ((isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image
        D_c.disc.core.continuous).isClosed
    have hmdp_not_far : m_dp ∉ K_cfar := by
      rintro ⟨v, hv_ge, hv_eq⟩
      have hv_lt : ‖(v : Euc 2)‖ < r_in := by
        by_cases hva : v = a_dp
        · rw [hva]; exact hrin_all a_dp (Or.inl ⟨(a_dp, b_dp), ⟨hab_dp, hEq_dp⟩, rfl⟩)
        · by_cases hvb : v = b_dp
          · rw [hvb]; exact hrin_all b_dp (Or.inl ⟨(b_dp, a_dp), ⟨hab_dp.symm, hEq_dp.symm⟩, rfl⟩)
          · exact False.elim (hDc_nt a_dp b_dp v hab_dp (Ne.symm hva) (Ne.symm hvb) hEq_dp hv_eq.symm)
      change r_in ≤ ‖(v : Euc 2)‖ at hv_ge; linarith
    have hDcz_core_cont : Continuous (discCoreMap4D D_cz.disc) :=
      D_cz.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    let W_near : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 / 2) ∩ (discCoreMap4D D_cz.disc) ⁻¹' K_cfarᶜ
    have hWnear_open : IsOpen W_near :=
      Metric.isOpen_ball.inter (hKcfar_cl.isOpen_compl.preimage hDcz_core_cont)
    have hxdp_Wnear : x_dp.1 ∈ W_near :=
      ⟨mem_ball_zero_iff.mpr hxdp_half, by
        rw [Set.mem_preimage, ← smoothCap_core_eq_discCoreMap4D D_cz.disc x_dp, hx_dp_m]; exact hmdp_not_far⟩
    obtain ⟨δ_q, hδq_pos, hδq_sub⟩ := Metric.isOpen_iff.mp hWnear_open x_dp.1 hxdp_Wnear
    have hW_inf : (Metric.ball x_dp.1 δ_q \ F_cz).Infinite :=
      ((Set.Ioo_infinite hδq_pos).image
        (f := fun t : ℝ => x_dp.1 + (t / 2) • WithLp.toLp 2 ![(1 : ℝ), 0])
        (fun a _ b _ h => by
          have h0 := congrArg (fun z : Euc 2 => z 0) h; simp at h0; linarith)).mono
        (by
          rintro _ ⟨t, ht, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos ht.1)]
          have h1 : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ = 1 := by
            have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
            nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0])]
          rw [h1, mul_one]; linarith [ht.2]) |>.sdiff hF2_fin
    obtain ⟨q₀, hq₀_B, hq₀_notFcz⟩ := hW_inf.nonempty
    have hq₀_W : q₀ ∈ W_near := hδq_sub hq₀_B
    have hq₀_lt_half : ‖q₀‖ < 1 / 2 := mem_ball_zero_iff.mp hq₀_W.1
    have hq₀_Ucz : q₀ ∈ U_cz := ⟨mem_ball_zero_iff.mpr (by linarith), hq₀_notFcz⟩
    have hfq₀_Uc : h_fwd q₀ ∈ U_c := hfwd_maps hq₀_Ucz
    have hfq₀_rin : ‖h_fwd q₀‖ < r_in := by
      by_contra hge
      have hEq_m : D_c.disc.core ⟨h_fwd q₀, ball_subset_closedBall hfq₀_Uc.1⟩ = discCoreMap4D D_cz.disc q₀ := by
        rw [smoothCap_core_eq_discCoreMap4D]; exact ((hfwd_nhds q₀ hq₀_Ucz).self_of_nhds).symm
      exact hq₀_W.2 ⟨⟨h_fwd q₀, ball_subset_closedBall hfq₀_Uc.1⟩, not_lt.mp hge, hEq_m⟩
    have hq₀_E : q₀ ∈ E := ⟨h_fwd q₀, ⟨mem_ball_zero_iff.mpr hfq₀_rin, hfq₀_Uc.2⟩, hinv_fwd q₀ hq₀_Ucz⟩
    -- Connectedness of `E` splits `{‖q‖ < 1 - δ_s}` vs `{1 - δ_s < ‖q‖}`!
    have hE_sub : E ⊆ {q : Euc 2 | ‖q‖ < 1 - δ_s} := by
      intro q hq
      by_contra hge
      have hgt : 1 - δ_s < ‖q‖ := lt_of_le_of_ne (not_lt.mp hge) (hE_ne_circ q hq).symm
      obtain ⟨w, _, hw1, hw2⟩ := hE_conn {z : Euc 2 | ‖z‖ < 1 - δ_s} {z : Euc 2 | 1 - δ_s < ‖z‖}
        (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
        (fun z hz => lt_or_gt_of_ne (hE_ne_circ z hz))
        ⟨q₀, hq₀_E, show ‖q₀‖ < 1 - δ_s by linarith [hq₀_lt_half, hδs_le]⟩ ⟨q, hq, hgt⟩
      have hw1' : ‖w‖ < 1 - δ_s := hw1
      have hw2' : 1 - δ_s < ‖w‖ := hw2
      linarith
    exact hE_sub ⟨u.1, ⟨mem_ball_zero_iff.mpr hu_rin, hu_notFc⟩, rfl⟩
  -- Step 10: Complete classification of EVERY double point `(x₁, x₂)` of `D'` into the 4 disjoint families!
  let CrossSet : Set (ClosedD2 × ClosedD2) := {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_c.disc.core p.2}
  have hDP_cases : ∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → D'.core x₁ = D'.core x₂ →
      (ρ₀ < ‖(x₁ : Euc 2) - y_D‖ ∧ ρ₀ < ‖(x₂ : Euc 2) - y_D‖ ∧ D_self.disc.core x₁ = D_self.disc.core x₂) ∨
      (‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧
        ‖ψ x₁.1‖ < 1 / 2 ∧ ‖ψ x₂.1‖ < 1 / 2 ∧
        discCoreMap4D D_cz.disc (ψ x₁.1) = discCoreMap4D D_cz.disc (ψ x₂.1)) ∨
      ((x₁.1 = u_hit.1 ∧ x₂.1 = x_hit) ∨ (x₁.1 = x_hit ∧ x₂.1 = u_hit.1)) ∨
      ((ρ₀ < ‖(x₁ : Euc 2) - y_D‖ ∧ ‖(x₂ : Euc 2) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ∧
        ψ x₂.1 ∈ U_cz ∧ D_self.disc.core x₁ = discCoreMap4D D_cz.disc (ψ x₂.1)) ∨
       (ρ₀ < ‖(x₂ : Euc 2) - y_D‖ ∧ ‖(x₁ : Euc 2) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ∧
        ψ x₁.1 ∈ U_cz ∧ D_self.disc.core x₂ = discCoreMap4D D_cz.disc (ψ x₁.1))) := by
    intro x₁ x₂ hne hEq
    have hNotZ2 : ∀ a b : ClosedD2, a ≠ b → D'.core a = D'.core b →
        ¬ (1 / 2 * ρ₀ ≤ ‖(a : Euc 2) - y_D‖ ∧ ‖(a : Euc 2) - y_D‖ < ρ₀) := fun a b hab hE ⟨ha1, ha2⟩ => by
      by_cases hb1 : ρ₀ ≤ ‖(b : Euc 2) - y_D‖
      · exact hZ2_disj_Z1 a b ha1 ha2 hb1 (hE.trans (hZ1_eq b hb1))
      · by_cases hb2 : 1 / 2 * ρ₀ ≤ ‖(b : Euc 2) - y_D‖
        · exact hab (hZ2_inj ⟨ha1, ha2⟩ ⟨hb2, lt_of_not_ge hb1⟩ hE)
        · exact hZ2_disj_Z3 a b ha1 ha2 (lt_of_not_ge hb2) hE
    -- Helper: Zone 1 (`a`) meets Zone 3 (`b`) ONLY at `(u_hit, x_hit)` OR in Zone 3a (`CrossSet`)!
    have hZ1_Z3 : ∀ a b : ClosedD2, ρ₀ ≤ ‖(a : Euc 2) - y_D‖ → ‖(b : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
        D'.core a = D'.core b →
        (a.1 = u_hit.1 ∧ b.1 = x_hit) ∨
        (ρ₀ < ‖(a : Euc 2) - y_D‖ ∧ ‖(b : Euc 2) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ∧
          ψ b.1 ∈ U_cz ∧ D_self.disc.core a = discCoreMap4D D_cz.disc (ψ b.1)) := by
      intro a b ha hb hE
      rw [hZ1_eq a ha] at hE
      by_cases h1 : ‖(b : Euc 2) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
      · right
        have hEb : D'.core b = discCoreMap4D D_cz.disc (ψ b.1) := by
          rw [hZ3a_eq b h1.le, hψ_eq]
        rw [hEb] at hE
        have hψb_lt1 : ‖ψ b.1‖ < 1 := by
          rw [hψ_norm]
          have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hsc_pos)
          have hsimp : sc⁻¹ * ((1 - δ_s) * (1 / 2 * ρ₀ ^ 2)) = 1 - δ_s := by dsimp only [sc]; field_simp
          linarith [hδs_pos]
        have hψb_cl : ψ b.1 ∈ ClosedD2 := ball_subset_closedBall (mem_ball_zero_iff.mpr hψb_lt1)
        have hmem_Dc : D_self.disc.core a ∈ range D_c.disc.core := by
          rw [hE, ← smoothCap_core_eq_discCoreMap4D D_cz.disc ⟨ψ b.1, hψb_cl⟩, ← hDcz_co]
          exact ⟨⟨ψ b.1, hψb_cl⟩, rfl⟩
        rcases hmem_Dc with ⟨u_c, hu_c⟩
        have ha_gt : ρ₀ < ‖(a : Euc 2) - y_D‖ := by
          have hm : a.1 ∈ S_excl := Or.inl (Or.inr ⟨(a, u_c), hu_c.symm, rfl⟩)
          have hnotB : a.1 ∉ Metric.ball y_D r_dp := fun hb' => hrdp_sub hb' hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hψb_Ucz : ψ b.1 ∈ U_cz := by
          refine ⟨mem_ball_zero_iff.mpr hψb_lt1, ?_⟩
          rintro ⟨q', ⟨⟨c₁, c₂⟩, ⟨hc12, hEqc⟩, hc1_eq⟩, hval⟩
          have hq'_eq : q' = ⟨ψ b.1, hψb_cl⟩ := Subtype.ext hval
          rw [hq'_eq, smoothCap_core_eq_discCoreMap4D D_cz.disc _, ← hE] at hc1_eq
          exact hNT_c a c₁ c₂ hc12 hEqc hc1_eq
        exact ⟨ha_gt, h1, hψb_Ucz, hE⟩
      · by_cases h2 : ‖(b : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
        · exfalso
          exact Set.disjoint_left.mp hD_disj_Vseam ⟨a, hE⟩
            (hVs'_sub (hVs0_sub_Vs' (hZ3_seam b (not_lt.mp h1) h2)))
        · by_cases h3 : ‖(b : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
          · exfalso
            have hcol_mem := hZ3_col b (le_of_not_ge h2) h3
            have hcol_m : D'.core b ∈ D_m.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc 2)‖} := by
              rcases hcol_mem with ⟨p, hp, hpEq⟩
              refine ⟨p, hp, ?_⟩
              rw [← hpEq]
              exact (hDm'_col p (by change (2 / 3 : ℝ) ≤ ‖(p.1 : Euc 2)‖ at hp; linarith)).symm
            exact Set.disjoint_left.mp hSelf_disj_DmCol ⟨a, hE⟩ hcol_m
          · left
            have hEb : D'.core b = discCoreMap4D D_m'.disc (ψ_m b.1) :=
              hZ3_merid b (le_of_not_ge h3) hb
            rw [hEb] at hE
            have hb_ne_yD : b.1 ≠ y_D := fun h => by
              have hlt : 5 / 8 * ρ₀ ^ 2 < ‖(b : Euc 2) - y_D‖ := lt_of_not_ge h3
              rw [h, sub_self, norm_zero] at hlt; nlinarith [sq_pos_of_pos hρ₀_pos]
            have hψm_le1 : ‖ψ_m b.1‖ ≤ 1 := by
              dsimp only [ψ_m]
              have hq_norm : (5 / 4 : ℝ) * ρ₀ ≤ ‖(ρ₀ / 2)⁻¹ • ((b : Euc 2) - y_D)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos)]
                have hlt : 5 / 8 * ρ₀ ^ 2 < ‖(b : Euc 2) - y_D‖ := lt_of_not_ge h3
                have hmul := mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr (half_pos hρ₀_pos)).le
                have hsimp : (ρ₀ / 2)⁻¹ * (5 / 8 * ρ₀ ^ 2) = 5 / 4 * ρ₀ := by field_simp; ring
                linarith
              have hq_pos : 0 < ‖(ρ₀ / 2)⁻¹ • ((b : Euc 2) - y_D)‖ := by nlinarith
              rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                circleInv2D_norm (norm_pos_iff.mp hq_pos)]
              have hmul := mul_le_mul_of_nonneg_left
                (inv_anti₀ (by nlinarith : 0 < (5 / 4 : ℝ) * ρ₀) hq_norm) hρ₀_pos.le
              have hsimp : ρ₀ * ((5 / 4 : ℝ) * ρ₀)⁻¹ = 4 / 5 := by field_simp
              linarith
            let w_b : ClosedD2 := ⟨ψ_m b.1, mem_closedBall_zero_iff.mpr hψm_le1⟩
            have hE' : D_self.disc.core a = D_m'.disc.core w_b := by
              rw [smoothCap_core_eq_discCoreMap4D D_m'.disc w_b]; exact hE
            obtain ⟨ha_u, hwb_eq⟩ := (hDm'_only a w_b).mp hE'
            exact ⟨congrArg Subtype.val ha_u, hψm_inj b.1 hb_ne_yD (congrArg Subtype.val hwb_eq)⟩
    by_cases h1 : ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖
    · by_cases h2 : ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
      · left
        have hEqD : D_self.disc.core x₁ = D_self.disc.core x₂ := by
          rw [← hZ1_eq x₁ h1, ← hZ1_eq x₂ h2]; exact hEq
        have hgt1 : ρ₀ < ‖(x₁ : Euc 2) - y_D‖ := by
          have hm : x₁.1 ∈ S_excl := Or.inl (Or.inl ⟨(x₁, x₂), ⟨hne, hEqD⟩, rfl⟩)
          have hnotB : x₁.1 ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hgt2 : ρ₀ < ‖(x₂ : Euc 2) - y_D‖ := by
          have hm : x₂.1 ∈ S_excl := Or.inl (Or.inl ⟨(x₂, x₁), ⟨hne.symm, hEqD.symm⟩, rfl⟩)
          have hnotB : x₂.1 ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        exact ⟨hgt1, hgt2, hEqD⟩
      · have h2_lt : ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by
          by_contra hge; exact hNotZ2 x₂ x₁ hne.symm hEq.symm ⟨le_of_not_gt hge, lt_of_not_ge h2⟩
        rcases hZ1_Z3 x₁ x₂ h1 h2_lt hEq with hhit | hcr
        · exact Or.inr (Or.inr (Or.inl (Or.inl hhit)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hcr)))
    · have h1_lt : ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by
        by_contra hge; exact hNotZ2 x₁ x₂ hne hEq ⟨le_of_not_gt hge, lt_of_not_ge h1⟩
      by_cases h2 : ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
      · rcases hZ1_Z3 x₂ x₁ h2 h1_lt hEq.symm with hhit | hcr
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hhit.2, hhit.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hcr)))
      · have h2_lt : ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by
          by_contra hge; exact hNotZ2 x₂ x₁ hne.symm hEq.symm ⟨le_of_not_gt hge, lt_of_not_ge h2⟩
        have h1_in : ‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          by_contra hge1
          by_cases hge2 : 1 / 4 * ρ₀ ^ 2 ≤ ‖(x₂ : Euc 2) - y_D‖
          · exact hne (hZ3b_inj ⟨le_of_not_gt hge1, h1_lt⟩ ⟨hge2, h2_lt⟩ hEq)
          · exact Set.disjoint_left.mp hZ3a_disj_Z3b
              ⟨x₂, lt_of_not_ge hge2, hEq.symm⟩ ⟨x₁, ⟨le_of_not_gt hge1, h1_lt⟩, rfl⟩
        have h2_in : ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          by_contra hge2
          exact Set.disjoint_left.mp hZ3a_disj_Z3b
            ⟨x₁, h1_in, rfl⟩ ⟨x₂, ⟨not_lt.mp hge2, h2_lt⟩, hEq.symm⟩
        have hψ1 : ‖ψ x₁.1‖ < 1 / 2 := by
          rw [hψ_norm]
          have hmul := mul_lt_mul_of_pos_left h1_in (inv_pos.mpr hsc_pos)
          have hsimp : sc⁻¹ * (1 / 4 * ρ₀ ^ 2) = 1 / 2 := by dsimp only [sc]; field_simp; ring
          linarith
        have hψ2 : ‖ψ x₂.1‖ < 1 / 2 := by
          rw [hψ_norm]
          have hmul := mul_lt_mul_of_pos_left h2_in (inv_pos.mpr hsc_pos)
          have hsimp : sc⁻¹ * (1 / 4 * ρ₀ ^ 2) = 1 / 2 := by dsimp only [sc]; field_simp; ring
          linarith
        have hEqC : discCoreMap4D D_cz.disc (ψ x₁.1) = discCoreMap4D D_cz.disc (ψ x₂.1) := by
          have e1 := hZ3a_eq x₁ (h1_in.trans hQuarterSq_lt_inner).le
          have e2 := hZ3a_eq x₂ (h2_in.trans hQuarterSq_lt_inner).le
          rw [hψ_eq] at e1 e2
          exact e1.symm.trans (hEq.trans e2)
        exact Or.inr (Or.inl ⟨h1_in, h2_in, hψ1, hψ2, hEqC⟩)
  -- Step 11: Sign transport on Zone 1, Zone 3a, and Zone 1 × Zone 3a crossings!
  have hDcz_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_cz.disc) :=
    D_cz.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hDc_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_c.disc) :=
    D_c.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hDcz_diff_at : ∀ u : Euc 2,
      DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_cz.disc u) ∘ discCoreMap4D D_cz.disc) u := fun u => by
    let ch := chartAt Euc4 (discCoreMap4D D_cz.disc u)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source _ _))).comp u
        hDcz_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hDc_diff_at : ∀ u : Euc 2,
      DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_c.disc u) ∘ discCoreMap4D D_c.disc) u := fun u => by
    let ch := chartAt Euc4 (discCoreMap4D D_c.disc u)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source _ _))).comp u
        hDc_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hψ_diff : ∀ q : Euc 2, DifferentiableAt ℝ ψ q := fun q =>
    (((hasFDerivAt_id q).sub_const y_D).const_smul sc⁻¹).differentiableAt
  have hψ_det_pos : ∀ q : Euc 2, 0 < LinearMap.det (fderiv ℝ ψ q).toLinearMap := fun q =>
    det_fderiv_affInv2D_pos y_D hsc_pos q
  have hZ1_sign : ∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      ρ₀ < ‖(x₁ : Euc 2) - y_D‖ → ρ₀ < ‖(x₂ : Euc 2) - y_D‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x₁.1 x₂.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x₁.1 x₂.1 := by
    intro x₁ x₂ hne hEq h1 h2
    obtain ⟨ho1, ho2⟩ := smoothCap_core_dp_open D_self hne hEq
    exact manifoldTransverseSign4D_congr_nhds orient (hZ1_nhds x₁.1 ho1 h1) (hZ1_nhds x₂.1 ho2 h2)
  have hZ3a_sign : ∀ x₁ x₂ : Euc 2,
      ‖x₁ - y_D‖ < 1 / 4 * ρ₀ ^ 2 → ‖x₂ - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
      discCoreMap4D D_cz.disc (ψ x₁) = discCoreMap4D D_cz.disc (ψ x₂) →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x₁ x₂ =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) (ψ x₁) (ψ x₂) := by
    intro x₁ x₂ hx₁ hx₂ hEq
    have hnh1 : discCoreMap4D D' =ᶠ[𝓝 x₁] discCoreMap4D D_cz.disc ∘ ψ := by
      filter_upwards [hZ3a_nhds x₁ (hx₁.trans hQuarterSq_lt_inner)] with q hq; rw [hq, hψ_eq]; rfl
    have hnh2 : discCoreMap4D D' =ᶠ[𝓝 x₂] discCoreMap4D D_cz.disc ∘ ψ := by
      filter_upwards [hZ3a_nhds x₂ (hx₂.trans hQuarterSq_lt_inner)] with q hq; rw [hq, hψ_eq]; rfl
    rw [manifoldTransverseSign4D_congr_nhds orient hnh1 hnh2]
    have h1 := manifoldTransverseSign4D_comp_diffeo_left orient
      (α := discCoreMap4D D_cz.disc) (β := discCoreMap4D D_cz.disc ∘ ψ) (h := ψ) (x := x₁) (y := x₂)
      (hDcz_diff_at (ψ x₁)) (hψ_diff x₁) (hψ_det_pos x₁).ne'
    have h2 := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discCoreMap4D D_cz.disc) (β := discCoreMap4D D_cz.disc) (h := ψ) (x := ψ x₁) (y := x₂)
      (by rw [hEq]; exact hDcz_diff_at (ψ x₂)) (hψ_diff x₂) (hψ_det_pos x₂).ne'
    rw [h1, h2, ite_eq_left (hψ_det_pos x₁), ite_eq_left (hψ_det_pos x₂), one_mul, one_mul]
  have hCross_sign : ∀ (x : ClosedD2) (q : Euc 2),
      (x : Euc 2) ∈ OpenD2 → ρ₀ < ‖(x : Euc 2) - y_D‖ →
      ‖q - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
      ψ q ∈ U_cz →
      D_self.disc.core x = discCoreMap4D D_cz.disc (ψ q) →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 q =
        ε_cz * manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc)
          x.1 (h_fwd (ψ q)) := by
    intro x q hx_o hx_gt hq_lt hψq_U hEq
    have hnh2 : discCoreMap4D D' =ᶠ[𝓝 q] discCoreMap4D D_c.disc ∘ (h_fwd ∘ ψ) := by
      have hψ_cont : ContinuousAt ψ q := (hψ_diff q).continuousAt
      filter_upwards [hZ3a_nhds q hq_lt, hψ_cont.eventually (hfwd_nhds (ψ q) hψq_U)] with z hz1 hz2
      rw [hz1, hψ_eq]; exact hz2
    rw [manifoldTransverseSign4D_congr_nhds orient (hZ1_nhds x.1 hx_o hx_gt) hnh2]
    obtain ⟨hh_diff, hh_det_ne, hh_det_sgn⟩ := hfwd_diff (ψ q) hψq_U
    have hcomp_diff : DifferentiableAt ℝ (h_fwd ∘ ψ) q := hh_diff.comp q (hψ_diff q)
    have hcomp_det : LinearMap.det (fderiv ℝ (h_fwd ∘ ψ) q).toLinearMap =
        LinearMap.det (fderiv ℝ h_fwd (ψ q)).toLinearMap * LinearMap.det (fderiv ℝ ψ q).toLinearMap := by
      rw [fderiv_comp q hh_diff (hψ_diff q), ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have hcomp_det_ne : LinearMap.det (fderiv ℝ (h_fwd ∘ ψ) q).toLinearMap ≠ 0 := by
      rw [hcomp_det]; exact mul_ne_zero hh_det_ne (hψ_det_pos q).ne'
    have hcomp_det_sgn :
        (if 0 < LinearMap.det (fderiv ℝ (h_fwd ∘ ψ) q).toLinearMap then (1 : ℤ) else -1) = ε_cz := by
      rw [hcomp_det]
      rcases lt_or_gt_of_ne hh_det_ne with hneg | hpos
      · rw [ite_eq_right (not_lt.mpr (mul_neg_of_neg_of_pos hneg (hψ_det_pos q)).le),
          ← hh_det_sgn, ite_eq_right (not_lt.mpr hneg.le)]
      · rw [ite_eq_left (mul_pos hpos (hψ_det_pos q)), ← hh_det_sgn, ite_eq_left hpos]
    have hEq_core : discCoreMap4D D_self.disc x.1 = discCoreMap4D D_c.disc (h_fwd (ψ q)) := by
      rw [← smoothCap_core_eq_discCoreMap4D D_self.disc x, hEq]
      exact (hfwd_nhds (ψ q) hψq_U).self_of_nhds
    have htr := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discCoreMap4D D_self.disc) (β := discCoreMap4D D_c.disc) (h := h_fwd ∘ ψ) (x := x.1) (y := q)
      (by rw [hEq_core]; exact hDc_diff_at (h_fwd (ψ q))) hcomp_diff hcomp_det_ne
    rw [htr, hcomp_det_sgn]; rfl
  -- Step 12: Build the exact 4-way bijection `((orderedDPSet4D D_self ⊕ orderedDPSet4D D_cz) ⊕ Bool) ⊕ (CrossSet × Bool) ≃ orderedDPSet4D D'`!
  have hS1_fin : (orderedDPSet4D (discCoreMap4D D_self.disc)).Finite := by
    refine (hSelf_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
  have hS2_fin : (orderedDPSet4D (discCoreMap4D D_cz.disc)).Finite := by
    refine (hDcz_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
  let toDP : ((orderedDPSet4D (discCoreMap4D D_self.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc)) ⊕ Bool) ⊕
      (CrossSet × Bool) → orderedDPSet4D (discCoreMap4D D')
    | Sum.inl (Sum.inl (Sum.inl p)) => ⟨p.1, by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D_self.disc.core ⟨u, hu⟩ = D_self.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ₀ < ‖u - y_D‖ := by
          have hm : u ∈ S_excl := Or.inl (Or.inl ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩)
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hv_gt : ρ₀ < ‖v - y_D‖ := by
          have hm : v ∈ S_excl := Or.inl (Or.inl ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩)
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        refine ⟨hu, hv, huv, ?_⟩
        rw [← smoothCap_core_eq_discCoreMap4D D' ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D' ⟨v, hv⟩,
          hZ1_eq ⟨u, hu⟩ hu_gt.le, hZ1_eq ⟨v, hv⟩ hv_gt.le]; exact hEqC⟩
    | Sum.inl (Sum.inl (Sum.inr p)) => ⟨(ψ_inv p.1.1, ψ_inv p.1.2), by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        have hx1_lt : ‖ψ_inv u - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [sc]; nlinarith [hbd.1]
        have hx2_lt : ‖ψ_inv v - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [sc]; nlinarith [hbd.2.1]
        have hx1_cl : ψ_inv u ∈ ClosedD2 :=
          ball_subset_closedBall (hBall_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith))
        have hx2_cl : ψ_inv v ∈ ClosedD2 :=
          ball_subset_closedBall (hBall_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith))
        refine ⟨hx1_cl, hx2_cl, fun h => huv (by have := congrArg ψ h; rwa [hψ_left, hψ_left] at this), ?_⟩
        rw [← smoothCap_core_eq_discCoreMap4D D' ⟨ψ_inv u, hx1_cl⟩, ← smoothCap_core_eq_discCoreMap4D D' ⟨ψ_inv v, hx2_cl⟩,
          hZ3a_eq ⟨ψ_inv u, hx1_cl⟩ (hx1_lt.trans hQuarterSq_lt_inner).le,
          hZ3a_eq ⟨ψ_inv v, hx2_cl⟩ (hx2_lt.trans hQuarterSq_lt_inner).le,
          hψ_eq, hψ_eq, hψ_left, hψ_left]; exact hEq⟩
    | Sum.inl (Sum.inr false) => ⟨(u_hit.1, x_hit),
        ⟨u_hit.2, hxhit_cl, fun h => by dsimp only at h; rw [h] at huhit_gt_ρ₀; linarith [hxhit_hi, hρ₀_pos],
         by rw [← smoothCap_core_eq_discCoreMap4D D' u_hit, ← smoothCap_core_eq_discCoreMap4D D' ⟨x_hit, hxhit_cl⟩]; exact hD'_uhit_xhit⟩⟩
    | Sum.inl (Sum.inr true) => ⟨(x_hit, u_hit.1),
        ⟨hxhit_cl, u_hit.2, fun h => by dsimp only at h; rw [← h] at huhit_gt_ρ₀; linarith [hxhit_hi, hρ₀_pos],
         by rw [← smoothCap_core_eq_discCoreMap4D D' u_hit, ← smoothCap_core_eq_discCoreMap4D D' ⟨x_hit, hxhit_cl⟩]; exact hD'_uhit_xhit.symm⟩⟩
    | Sum.inr (q, b_ord) =>
        let x := q.1.1; let u := q.1.2
        have hcr_info := hinv_lt_inner u ⟨x, q.2⟩
        have hq_dist : ‖ψ_inv (h_inv u.1) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
          rw [hψinv_dist]; dsimp only [sc]; nlinarith [hcr_info.2, sq_pos_of_pos hρ₀_pos]
        have hq_cl : ψ_inv (h_inv u.1) ∈ ClosedD2 :=
          ball_subset_closedBall (hBall_open (by
            rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hq_dist, hδs_pos, hρ₀_pos, hρ₀_le_quarter]))
        have hx_gt : ρ₀ < ‖(x : Euc 2) - y_D‖ := by
          have hm : x.1 ∈ S_excl := Or.inl (Or.inr ⟨(x, u), q.2, rfl⟩)
          have hnotB : x.1 ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hne_xq : x.1 ≠ ψ_inv (h_inv u.1) := fun h => by
          rw [h] at hx_gt; nlinarith [hq_dist, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
        have hEq_xq : discCoreMap4D D' x.1 = discCoreMap4D D' (ψ_inv (h_inv u.1)) := by
          rw [← smoothCap_core_eq_discCoreMap4D D' x, ← smoothCap_core_eq_discCoreMap4D D' ⟨ψ_inv (h_inv u.1), hq_cl⟩,
            hZ1_eq x hx_gt.le, hZ3a_eq ⟨ψ_inv (h_inv u.1), hq_cl⟩ hq_dist.le, hψ_eq, hψ_left]
          have h1 : discCoreMap4D D_cz.disc (h_inv u.1) = discCoreMap4D D_c.disc u.1 :=
            ((hinv_nhds u.1 (hUc_eq_dom.symm ▸ hcr_info.1)).self_of_nhds).symm
          rw [h1, ← smoothCap_core_eq_discCoreMap4D D_c.disc u]; exact q.2
        if b_ord then ⟨(ψ_inv (h_inv u.1), x.1), ⟨hq_cl, x.2, hne_xq.symm, hEq_xq.symm⟩⟩
        else ⟨(x.1, ψ_inv (h_inv u.1)), ⟨x.2, hq_cl, hne_xq, hEq_xq⟩⟩
  -- Prove `toDP` is bijective (cleanly by cases on Zone 1 / Zone 3a / Zone 3b distances!):
  have htoDP_bij : Function.Bijective toDP := by
    constructor
    · intro s₁ s₂ hEq
      have hv1 := congrArg (fun p : orderedDPSet4D (discCoreMap4D D') => p.1.1) hEq
      have hv2 := congrArg (fun p : orderedDPSet4D (discCoreMap4D D') => p.1.2) hEq
      -- Helper bounds on `‖(toDP s).1.1 - y_D‖` and `‖(toDP s).1.2 - y_D‖`:
      have hbd_self : ∀ p : orderedDPSet4D (discCoreMap4D D_self.disc),
          ρ₀ < ‖p.1.1 - y_D‖ ∧ ρ₀ < ‖p.1.2 - y_D‖ := fun ⟨⟨u, v⟩, hu, hv, huv, hE⟩ => by
        have hEqC : D_self.disc.core ⟨u, hu⟩ = D_self.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hE
        have h1 : ρ₀ < ‖u - y_D‖ := by
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb (Or.inl (Or.inl ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩))
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have h2 : ρ₀ < ‖v - y_D‖ := by
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb (Or.inl (Or.inl ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩))
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        exact ⟨h1, h2⟩
      have hbd_cz : ∀ p : orderedDPSet4D (discCoreMap4D D_cz.disc),
          ‖ψ_inv p.1.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖ψ_inv p.1.2 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := fun ⟨⟨u, v⟩, hu, hv, huv, hE⟩ => by
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hE
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        exact ⟨by rw [hψinv_dist]; dsimp only [sc]; nlinarith [hbd.1],
               by rw [hψinv_dist]; dsimp only [sc]; nlinarith [hbd.2.1]⟩
      have hbd_cr : ∀ q : CrossSet,
          ρ₀ < ‖q.1.1.1 - y_D‖ ∧ ‖ψ_inv (h_inv q.1.2.1) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := fun q => by
        have h1 : ρ₀ < ‖q.1.1.1 - y_D‖ := by
          have hnotB : q.1.1.1 ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb (Or.inl (Or.inr ⟨q.1, q.2, rfl⟩))
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have h2 : ‖ψ_inv (h_inv q.1.2.1) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
          rw [hψinv_dist]; dsimp only [sc]; nlinarith [(hinv_lt_inner q.1.2 ⟨q.1.1, q.2⟩).2, sq_pos_of_pos hρ₀_pos]
        exact ⟨h1, h2⟩
      cases s₁ with
      | inl s₁' =>
        cases s₁' with
        | inl s₁'' =>
          cases s₁'' with
          | inl p₁ =>
            obtain ⟨h1a, h1b⟩ := hbd_self p₁
            cases s₂ with
            | inl s₂' =>
              cases s₂' with
              | inl s₂'' =>
                cases s₂'' with
                | inl p₂ => exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Subtype.ext (Prod.ext hv1 hv2))
                | inr p₂ => obtain ⟨h2a, _⟩ := hbd_cz p₂; dsimp only [toDP] at hv1; rw [hv1] at h1a; nlinarith [hρ₀_pos, hρ₀_le_quarter]
              | inr b₂ =>
                cases b₂
                · dsimp only [toDP] at hv2; rw [hv2] at h1b; linarith [hxhit_hi, hρ₀_pos]
                · dsimp only [toDP] at hv1; rw [hv1] at h1a; linarith [hxhit_hi, hρ₀_pos]
            | inr q₂ =>
              rcases q₂ with ⟨q₂, b₂⟩; obtain ⟨_, h2b⟩ := hbd_cr q₂
              cases b₂
              · dsimp only [toDP] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2
                rw [hv2] at h1b; nlinarith [h2b, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
              · dsimp only [toDP] at hv1; simp only [↓reduceIte] at hv1
                rw [hv1] at h1a; nlinarith [h2b, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
          | inr p₁ =>
            obtain ⟨h1a, h1b⟩ := hbd_cz p₁
            cases s₂ with
            | inl s₂' =>
              cases s₂' with
              | inl s₂'' =>
                cases s₂'' with
                | inl p₂ => obtain ⟨h2a, _⟩ := hbd_self p₂; dsimp only [toDP] at hv1; rw [← hv1] at h2a; nlinarith [hρ₀_pos, hρ₀_le_quarter]
                | inr p₂ =>
                  dsimp only [toDP] at hv1 hv2
                  have hu1 := congrArg ψ hv1; have hu2 := congrArg ψ hv2
                  rw [hψ_left, hψ_left] at hu1 hu2
                  exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Subtype.ext (Prod.ext hu1 hu2))
              | inr b₂ =>
                cases b₂
                · dsimp only [toDP] at hv1; rw [hv1] at h1a; nlinarith [huhit_gt_ρ₀, hρ₀_pos, hρ₀_le_quarter]
                · dsimp only [toDP] at hv1; rw [hv1] at h1a; linarith [hxhit_lo, sq_pos_of_pos hρ₀_pos]
            | inr q₂ =>
              rcases q₂ with ⟨q₂, b₂⟩; obtain ⟨h2a, _⟩ := hbd_cr q₂
              cases b₂
              · dsimp only [toDP] at hv1; simp only [Bool.false_eq_true, ↓reduceIte] at hv1
                rw [hv1] at h1a; nlinarith [h2a, hρ₀_pos, hρ₀_le_quarter]
              · dsimp only [toDP] at hv2; simp only [↓reduceIte] at hv2
                rw [hv2] at h1b; nlinarith [h2a, hρ₀_pos, hρ₀_le_quarter]
        | inr b₁ =>
          cases s₂ with
          | inl s₂' =>
            cases s₂' with
            | inl s₂'' =>
              cases s₂'' with
              | inl p₂ =>
                obtain ⟨h2a, h2b⟩ := hbd_self p₂
                cases b₁
                · dsimp only [toDP] at hv2; rw [← hv2] at h2b; linarith [hxhit_hi, hρ₀_pos]
                · dsimp only [toDP] at hv1; rw [← hv1] at h2a; linarith [hxhit_hi, hρ₀_pos]
              | inr p₂ =>
                obtain ⟨h2a, _⟩ := hbd_cz p₂
                cases b₁
                · dsimp only [toDP] at hv1; rw [← hv1] at h2a; nlinarith [huhit_gt_ρ₀, hρ₀_pos, hρ₀_le_quarter]
                · dsimp only [toDP] at hv1; rw [← hv1] at h2a; linarith [hxhit_lo, sq_pos_of_pos hρ₀_pos]
            | inr b₂ =>
              cases b₁ <;> cases b₂
              · rfl
              · exfalso; dsimp only [toDP] at hv1; rw [hv1] at huhit_gt_ρ₀; linarith [hxhit_hi, hρ₀_pos]
              · exfalso; dsimp only [toDP] at hv1; rw [← hv1] at huhit_gt_ρ₀; linarith [hxhit_hi, hρ₀_pos]
              · rfl
          | inr q₂ =>
            rcases q₂ with ⟨q₂, b₂⟩; obtain ⟨_, h2b⟩ := hbd_cr q₂
            cases b₁ <;> cases b₂
            · exfalso; dsimp only [toDP] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2
              rw [← hv2] at h2b; linarith [hxhit_lo, hInner_lt_half]
            · exfalso; dsimp only [toDP] at hv1; simp only [↓reduceIte] at hv1
              rw [← hv1] at h2b; nlinarith [huhit_gt_ρ₀, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
            · exfalso; dsimp only [toDP] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2
              rw [← hv2] at h2b; nlinarith [huhit_gt_ρ₀, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
            · exfalso; dsimp only [toDP] at hv1; simp only [↓reduceIte] at hv1
              rw [← hv1] at h2b; linarith [hxhit_lo, hInner_lt_half]
      | inr q₁ =>
        rcases q₁ with ⟨q₁, b₁⟩; obtain ⟨h1a, h1b⟩ := hbd_cr q₁
        cases s₂ with
        | inl s₂' =>
          cases s₂' with
          | inl s₂'' =>
            cases s₂'' with
            | inl p₂ =>
              obtain ⟨h2a, h2b⟩ := hbd_self p₂
              cases b₁
              · dsimp only [toDP] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2
                rw [← hv2] at h2b; nlinarith [h1b, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
              · dsimp only [toDP] at hv1; simp only [↓reduceIte] at hv1
                rw [← hv1] at h2a; nlinarith [h1b, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
            | inr p₂ =>
              obtain ⟨h2a, h2b⟩ := hbd_cz p₂
              cases b₁
              · dsimp only [toDP] at hv1; simp only [Bool.false_eq_true, ↓reduceIte] at hv1
                rw [← hv1] at h2a; nlinarith [h1a, hρ₀_pos, hρ₀_le_quarter]
              · dsimp only [toDP] at hv2; simp only [↓reduceIte] at hv2
                rw [← hv2] at h2b; nlinarith [h1a, hρ₀_pos, hρ₀_le_quarter]
          | inr b₂ =>
            cases b₁ <;> cases b₂
            · exfalso; dsimp only [toDP] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2
              rw [hv2] at h1b; linarith [hxhit_lo, hInner_lt_half]
            · exfalso; dsimp only [toDP] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2
              rw [hv2] at h1b; nlinarith [huhit_gt_ρ₀, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
            · exfalso; dsimp only [toDP] at hv1; simp only [↓reduceIte] at hv1
              rw [hv1] at h1b; nlinarith [huhit_gt_ρ₀, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
            · exfalso; dsimp only [toDP] at hv1; simp only [↓reduceIte] at hv1
              rw [hv1] at h1b; linarith [hxhit_lo, hInner_lt_half]
        | inr q₂ =>
          rcases q₂ with ⟨q₂, b₂⟩; obtain ⟨h2a, h2b⟩ := hbd_cr q₂
          have h1U := (hinv_lt_inner q₁.1.2 ⟨q₁.1.1, q₁.2⟩).1
          have h2U := (hinv_lt_inner q₂.1.2 ⟨q₂.1.1, q₂.2⟩).1
          cases b₁ <;> cases b₂
          · dsimp only [toDP] at hv1 hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2
            have hu_eq : q₁.1.2.1 = q₂.1.2.1 := by
              have h1 := congrArg (h_fwd ∘ ψ) hv2
              simp only [Function.comp_apply, hψ_left, hfwd_inv _ h1U, hfwd_inv _ h2U] at h1; exact h1
            exact congrArg (fun x => Sum.inr (x, false)) (Subtype.ext (Prod.ext (Subtype.ext hv1) (Subtype.ext hu_eq)))
          · exfalso; dsimp only [toDP] at hv1; simp only [Bool.false_eq_true, ↓reduceIte] at hv1
            rw [hv1] at h1a; nlinarith [h2b, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
          · exfalso; dsimp only [toDP] at hv1; simp only [Bool.false_eq_true, ↓reduceIte] at hv1
            rw [← hv1] at h2a; nlinarith [h1b, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
          · dsimp only [toDP] at hv1 hv2; simp only [↓reduceIte] at hv1 hv2
            have hu_eq : q₁.1.2.1 = q₂.1.2.1 := by
              have h1 := congrArg (h_fwd ∘ ψ) hv1
              simp only [Function.comp_apply, hψ_left, hfwd_inv _ h1U, hfwd_inv _ h2U] at h1; exact h1
            exact congrArg (fun x => Sum.inr (x, true)) (Subtype.ext (Prod.ext (Subtype.ext hv2) (Subtype.ext hu_eq)))
    · -- Surjectivity of `toDP` directly from `hDP_cases`!
      rintro ⟨⟨x₁, x₂⟩, hx1, hx2, hne, hEq⟩
      have hEqC : D'.core ⟨x₁, hx1⟩ = D'.core ⟨x₂, hx2⟩ := by
        rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
      rcases hDP_cases ⟨x₁, hx1⟩ ⟨x₂, hx2⟩ (fun h => hne (congrArg Subtype.val h)) hEqC with
        ⟨_, _, hD⟩ | ⟨_, _, hψ1, hψ2, hC⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨_, _, hψ2_U, hCr⟩ | ⟨_, _, hψ1_U, hCr⟩)
      · refine ⟨Sum.inl (Sum.inl (Sum.inl ⟨(x₁, x₂), ⟨hx1, hx2, hne, ?_⟩⟩)), Subtype.ext rfl⟩
        rw [← smoothCap_core_eq_discCoreMap4D D_self.disc ⟨x₁, hx1⟩, ← smoothCap_core_eq_discCoreMap4D D_self.disc ⟨x₂, hx2⟩]
        exact hD
      · refine ⟨Sum.inl (Sum.inl (Sum.inr ⟨(ψ x₁, ψ x₂),
          ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith),
           fun h => hne (by have := congrArg ψ_inv h; rwa [hψ_right, hψ_right] at this), hC⟩⟩)),
          Subtype.ext (Prod.ext (hψ_right x₁) (hψ_right x₂))⟩
      · exact ⟨Sum.inl (Sum.inr false), Subtype.ext (Prod.ext h1.symm h2.symm)⟩
      · exact ⟨Sum.inl (Sum.inr true), Subtype.ext (Prod.ext h1.symm h2.symm)⟩
      · let u_c : ClosedD2 := ⟨h_fwd (ψ x₂), ball_subset_closedBall (hfwd_maps hψ2_U).1⟩
        have hCr' : D_self.disc.core ⟨x₁, hx1⟩ = D_c.disc.core u_c := by
          rw [hCr, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ x₂) hψ2_U).self_of_nhds
        refine ⟨Sum.inr (⟨(⟨x₁, hx1⟩, u_c), hCr'⟩, false), Subtype.ext (Prod.ext rfl ?_)⟩
        dsimp only [toDP]; simp only [Bool.false_eq_true, ↓reduceIte, u_c]
        rw [hinv_fwd (ψ x₂) hψ2_U, hψ_right]
      · let u_c : ClosedD2 := ⟨h_fwd (ψ x₁), ball_subset_closedBall (hfwd_maps hψ1_U).1⟩
        have hCr' : D_self.disc.core ⟨x₂, hx2⟩ = D_c.disc.core u_c := by
          rw [hCr, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ x₁) hψ1_U).self_of_nhds
        refine ⟨Sum.inr (⟨(⟨x₂, hx2⟩, u_c), hCr'⟩, true), Subtype.ext (Prod.ext ?_ rfl)⟩
        dsimp only [toDP]; simp only [↓reduceIte, u_c]
        rw [hinv_fwd (ψ x₁) hψ1_U, hψ_right]
  let eDP : ((orderedDPSet4D (discCoreMap4D D_self.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc)) ⊕ Bool) ⊕
      (CrossSet × Bool) ≃ orderedDPSet4D (discCoreMap4D D') := Equiv.ofBijective toDP htoDP_bij
  have hS'_fin : (orderedDPSet4D (discCoreMap4D D')).Finite := by
    have := hS1_fin.to_subtype
    have := hS2_fin.to_subtype
    have := hCr_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ eDP)
  have hD'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite := by
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hS'_fin.preimage hinj.injOn).subset ?_
    rintro ⟨a, b⟩ ⟨hab, hEq⟩
    refine ⟨a.2, b.2, fun h => hab (Subtype.ext h), ?_⟩
    rw [← smoothCap_core_eq_discCoreMap4D, ← smoothCap_core_eq_discCoreMap4D]; exact hEq
  -- Step 13: Apply `discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv`!
  have hShift : discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ_sgn := by
    let _ : Fintype CrossSet := hfin_cr.fintype
    have hcr_zero : ∑ q : CrossSet,
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) q.1.1.1 q.1.2.1 = 0 :=
      (sum_toFinset_eq_fintype_sum hfin_cr (fun p : ClosedD2 × ClosedD2 =>
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) p.1.1 p.2.1)).symm.trans
        hsum_cr
    have hAdd := discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv orient hS1_fin hS2_fin hS'_fin eDP
      δ_sgn ε_cz
      (fun q : CrossSet => manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_c.disc) q.1.1.1 q.1.2.1)
      hcr_zero
      (fun ⟨⟨u, v⟩, hu, hv, huv, hEq⟩ => by
        have hEqC : D_self.disc.core ⟨u, hu⟩ = D_self.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ₀ < ‖u - y_D‖ := by
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb (Or.inl (Or.inl ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩))
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hv_gt : ρ₀ < ‖v - y_D‖ := by
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb (Or.inl (Or.inl ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩))
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        exact hZ1_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC hu_gt hv_gt)
      (fun ⟨⟨u, v⟩, hu, hv, huv, hEq⟩ => by
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        have hx1_lt : ‖ψ_inv u - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [sc]; nlinarith [hbd.1]
        have hx2_lt : ‖ψ_inv v - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [sc]; nlinarith [hbd.2.1]
        change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (ψ_inv u) (ψ_inv v) = _
        have hEq' : discCoreMap4D D_cz.disc (ψ (ψ_inv u)) = discCoreMap4D D_cz.disc (ψ (ψ_inv v)) := by
          rw [hψ_left, hψ_left]; exact hEq
        simpa [hψ_left] using hZ3a_sign (ψ_inv u) (ψ_inv v) hx1_lt hx2_lt hEq')
      (fun b => by cases b <;> [exact hSign_uhit_xhit; exact hSign_xhit_uhit])
      (fun q b => by
        rcases q with ⟨⟨x, u⟩, hCr⟩
        have hinfo := hinv_lt_inner u ⟨x, hCr⟩
        have hx_o : (x : Euc 2) ∈ OpenD2 := smoothCap_core_mem_openD2_of_not_bdy D_self fun hb =>
          Set.disjoint_left.mp hbD_disj_Dc hb (D_c.disc.range_core_subset ⟨u, hCr.symm⟩)
        have hx_gt : ρ₀ < ‖(x : Euc 2) - y_D‖ := by
          have hnotB : x.1 ∉ Metric.ball y_D r_dp := fun hb => hrdp_sub hb (Or.inl (Or.inr ⟨(x, u), hCr, rfl⟩))
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hq_lt : ‖ψ_inv (h_inv u.1) - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
          rw [hψinv_dist]; dsimp only [sc]; nlinarith [hinfo.2, sq_pos_of_pos hρ₀_pos]
        have hψq_U : ψ (ψ_inv (h_inv u.1)) ∈ U_cz := by rw [hψ_left]; exact hinv_maps' hinfo.1
        have hEq_cz : D_self.disc.core x = discCoreMap4D D_cz.disc (ψ (ψ_inv (h_inv u.1))) := by
          rw [hψ_left]
          exact hCr.trans ((smoothCap_core_eq_discCoreMap4D D_c.disc u).trans
            ((hinv_nhds u.1 (hUc_eq_dom.symm ▸ hinfo.1)).self_of_nhds))
        have hfwd_eq : h_fwd (ψ (ψ_inv (h_inv u.1))) = u.1 := by rw [hψ_left, hfwd_inv u.1 hinfo.1]
        have hcs := hCross_sign x (ψ_inv (h_inv u.1)) hx_o hx_gt hq_lt hψq_U hEq_cz
        rw [hfwd_eq] at hcs
        cases b
        · exact hcs
        · have hq_cl : ψ_inv (h_inv u.1) ∈ ClosedD2 :=
            ball_subset_closedBall (hBall_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hq_lt, hδs_pos, hρ₀_pos, hρ₀_le_quarter]))
          have hEqD' : discCoreMap4D D' x.1 = discCoreMap4D D' (ψ_inv (h_inv u.1)) := by
            rw [← smoothCap_core_eq_discCoreMap4D D' x, ← smoothCap_core_eq_discCoreMap4D D' ⟨ψ_inv (h_inv u.1), hq_cl⟩,
              hZ1_eq x hx_gt.le, hZ3a_eq ⟨ψ_inv (h_inv u.1), hq_cl⟩ hq_lt.le, hψ_eq]; exact hEq_cz
          exact (manifoldTransverseSign4D_symm orient (discCoreMap4D D') (discCoreMap4D D')
            x.1 (ψ_inv (h_inv u.1)) hEqD').trans hcs)
    change discSelfInterSignSum orient D' = discSelfInterSignSum orient D_self.disc + δ_sgn
    rw [hAdd, hDcz_bal, add_zero]
  -- Step 14: Package all 7 conclusions!
  refine ⟨D_out, ?_, ?_, hD'_col, ?_, hD'_fin, ?_, hShift⟩
  · -- Open interior in `U_room`:
    exact hD'_open.trans (union_subset (union_subset (union_subset (union_subset
      hD_open_U hUtube_in_U) hDc_U) (by rw [hDm'_rng]; exact hDm_rng_sub.trans hMerid_U))
      (hVs0_sub_Vs'.trans (hVs'_sub.trans hVseam_U)))
  · -- Range bound preserving `C_avoid`:
    refine hD'_rng.trans (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_)
    · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    · exact hUtube_in_Usdiff.trans subset_union_right
    · exact hDc_rng_sub.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))
    · rw [hDm'_rng]; exact hDm_rng_sub.trans (subset_union_right.trans subset_union_left)
    · exact hVs0_in_Usdiff.trans subset_union_right
  · -- Self-transversality (`cap_sign`):
    intro x y hne hEq
    rcases hDP_cases x y hne hEq with
      ⟨h1, h2, hD⟩ | ⟨h1, h2, hψ1, hψ2, hC⟩ | (⟨hx, hy⟩ | ⟨hx, hy⟩) |
        (⟨h1, h2, hψ2_U, hCr⟩ | ⟨h2, h1, hψ1_U, hCr⟩)
    · rw [hZ1_sign x y hne hD h1 h2]; exact hSelf_sign x y hne hD
    · rw [hZ3a_sign x.1 y.1 h1 h2 hC]
      let u : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      let v : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have huv : u ≠ v := fun h => hne (Subtype.ext (by have := congrArg ψ_inv (congrArg Subtype.val h); rwa [hψ_right, hψ_right] at this))
      have hC' : D_cz.disc.core u = D_cz.disc.core v := by rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hC
      exact (hDcz_dp u v huv hC').2.2
    · rw [hx, hy, hSign_uhit_xhit]; rcases hδ_pm with rfl | rfl <;> norm_num
    · rw [hx, hy, hSign_xhit_uhit]; rcases hδ_pm with rfl | rfl <;> norm_num
    · let u_c : ClosedD2 := ⟨h_fwd (ψ y.1), ball_subset_closedBall (hfwd_maps hψ2_U).1⟩
      have hCr' : D_self.disc.core x = D_c.disc.core u_c := by
        rw [hCr, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ y.1) hψ2_U).self_of_nhds
      have hx_o : (x : Euc 2) ∈ OpenD2 := smoothCap_core_mem_openD2_of_not_bdy D_self fun hb =>
        Set.disjoint_left.mp hbD_disj_Dc hb (D_c.disc.range_core_subset ⟨u_c, hCr'.symm⟩)
      rw [hCross_sign x y.1 hx_o h1 h2 hψ2_U hCr]
      exact mul_ne_zero (by rcases hεcz_pm with rfl | rfl <;> norm_num) (hCr_tr x u_c hCr')
    · let u_c : ClosedD2 := ⟨h_fwd (ψ x.1), ball_subset_closedBall (hfwd_maps hψ1_U).1⟩
      have hCr' : D_self.disc.core y = D_c.disc.core u_c := by
        rw [hCr, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ x.1) hψ1_U).self_of_nhds
      have hy_o : (y : Euc 2) ∈ OpenD2 := smoothCap_core_mem_openD2_of_not_bdy D_self fun hb =>
        Set.disjoint_left.mp hbD_disj_Dc hb (D_c.disc.range_core_subset ⟨u_c, hCr'.symm⟩)
      have hEq_core : discCoreMap4D D' y.1 = discCoreMap4D D' x.1 := by
        rw [← smoothCap_core_eq_discCoreMap4D D' y, ← smoothCap_core_eq_discCoreMap4D D' x]; exact hEq.symm
      rw [manifoldTransverseSign4D_symm orient (discCoreMap4D D') (discCoreMap4D D') y.1 x.1 hEq_core,
        hCross_sign y x.1 hy_o h2 h1 hψ1_U hCr]
      exact mul_ne_zero (by rcases hεcz_pm with rfl | rfl <;> norm_num) (hCr_tr y u_c hCr')
  · -- Triple-freeness (`cap_no_triple`):
    intro x y z hxy hxz hyz hEq1 hEq2
    rcases hDP_cases x y hxy hEq1 with
      ⟨h1x, _, hD1⟩ | ⟨h1x, _, hψx, hψy, hC1⟩ | (⟨hx1, hy1⟩ | ⟨hx1, hy1⟩) |
        (⟨h1x, _, hψy_U, hCr1⟩ | ⟨_, h1x, hψx_U, hCr1⟩)
    · rcases hDP_cases x z hxz hEq2 with
        ⟨_, _, hD2⟩ | ⟨h2x, _, _, _, _⟩ | (⟨hx2, _⟩ | ⟨hx2, _⟩) |
          (⟨_, _, hψz_U, hCr2⟩ | ⟨_, h2x, _, _⟩)
      · exact hSelf_nt x y z hxy hxz hyz hD1 hD2
      · nlinarith [hρ₀_pos, hρ₀_le_quarter]
      · have hxu : x = u_hit := Subtype.ext hx2
        have hyu : y = u_hit := hHit_nodp y (hD1.symm.trans (congrArg D_self.disc.core hxu))
        exact hxy (hxu.trans hyu.symm)
      · rw [hx2] at h1x; linarith [hxhit_hi, hρ₀_pos]
      · let u_c : ClosedD2 := ⟨h_fwd (ψ z.1), ball_subset_closedBall (hfwd_maps hψz_U).1⟩
        have hCr2' : D_self.disc.core x = D_c.disc.core u_c := by
          rw [hCr2, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ z.1) hψz_U).self_of_nhds
        exact hNT_s x y u_c hxy hD1 hCr2'
      · nlinarith [hδs_pos, hρ₀_pos, hρ₀_le_quarter]
    · rcases hDP_cases x z hxz hEq2 with
        ⟨h2x, _, _⟩ | ⟨_, _, _, hψz, hC2⟩ | (⟨hx2, _⟩ | ⟨hx2, _⟩) |
          (⟨h2x, _, _, _⟩ | ⟨_, _, hψx_U, hCr2⟩)
      · nlinarith [hρ₀_pos, hρ₀_le_quarter]
      · let ux : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uy : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uz : ClosedD2 := ⟨ψ z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have hne_fn : ∀ a b : ClosedD2, a ≠ b → ψ a.1 ≠ ψ b.1 := fun a b hab h =>
          hab (Subtype.ext (by have := congrArg ψ_inv h; rwa [hψ_right, hψ_right] at this))
        have hC1' : D_cz.disc.core ux = D_cz.disc.core uy := by rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hC1
        have hC2' : D_cz.disc.core ux = D_cz.disc.core uz := by rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hC2
        exact hDcz_nt ux uy uz (fun h => hne_fn x y hxy (congrArg Subtype.val h))
          (fun h => hne_fn x z hxz (congrArg Subtype.val h))
          (fun h => hne_fn y z hyz (congrArg Subtype.val h)) hC1' hC2'
      · rw [hx2] at h1x; nlinarith [huhit_gt_ρ₀, hρ₀_pos, hρ₀_le_quarter]
      · rw [hx2] at h1x; linarith [hxhit_lo, sq_pos_of_pos hρ₀_pos]
      · nlinarith [hρ₀_pos, hρ₀_le_quarter]
      · -- `x` is in `U_cz` (`hψx_U`), contradicting `(ux, uy)` being a self-DP of `D_cz`!
        let ux : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uy : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have huxy : ux ≠ uy := fun h => hxy (Subtype.ext (by have := congrArg ψ_inv (congrArg Subtype.val h); rwa [hψ_right, hψ_right] at this))
        have hC1' : D_cz.disc.core ux = D_cz.disc.core uy := by rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hC1
        have hm_Pc : D_cz.disc.core ux ∈ P_c := by rw [← hPcz_eq_Pc]; exact ⟨(ux, uy), ⟨huxy, hC1'⟩, rfl⟩
        exact hψx_U.2 ⟨ux, hm_Pc, rfl⟩
    · rcases hDP_cases x z hxz hEq2 with
        ⟨_, _, hD2⟩ | ⟨h2x, _, _, _, _⟩ | (⟨_, hz2⟩ | ⟨hx2, _⟩) |
          (⟨_, _, hψz_U, hCr2⟩ | ⟨_, h2x, _, _⟩)
      · have hxu : x = u_hit := Subtype.ext hx1
        have hzu : z = u_hit := hHit_nodp z (hD2.symm.trans (congrArg D_self.disc.core hxu))
        exact hxz (hxu.trans hzu.symm)
      · rw [hx1] at h2x; nlinarith [huhit_gt_ρ₀, hρ₀_pos, hρ₀_le_quarter]
      · exact hyz (Subtype.ext (hy1.trans hz2.symm))
      · rw [hx1] at hx2; rw [hx2] at huhit_gt_ρ₀; linarith [hxhit_hi, hρ₀_pos]
      · let u_c : ClosedD2 := ⟨h_fwd (ψ z.1), ball_subset_closedBall (hfwd_maps hψz_U).1⟩
        have hCr2' : D_self.disc.core u_hit = D_c.disc.core u_c := by
          rw [← Subtype.ext hx1, hCr2, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ z.1) hψz_U).self_of_nhds
        exact hp_not_Dc (D_c.disc.range_core_subset ⟨u_c, hCr2'.symm⟩)
      · rw [hx1] at h2x; nlinarith [huhit_gt_ρ₀, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
    · rcases hDP_cases x z hxz hEq2 with
        ⟨h2x, _, _⟩ | ⟨h2x, _, _, _, _⟩ | (⟨hx2, _⟩ | ⟨_, hz2⟩) |
          (⟨h2x, _, _, _⟩ | ⟨_, h2x, _, _⟩)
      · rw [hx1] at h2x; linarith [hxhit_hi, hρ₀_pos]
      · rw [hx1] at h2x; linarith [hxhit_lo, sq_pos_of_pos hρ₀_pos]
      · rw [hx1] at hx2; rw [← hx2] at huhit_gt_ρ₀; linarith [hxhit_hi, hρ₀_pos]
      · exact hyz (Subtype.ext (hy1.trans hz2.symm))
      · rw [hx1] at h2x; linarith [hxhit_hi, hρ₀_pos]
      · rw [hx1] at h2x; linarith [hxhit_lo, hInner_lt_half]
    · rcases hDP_cases x z hxz hEq2 with
        ⟨_, _, hD2⟩ | ⟨h2x, _, _, _, _⟩ | (⟨hx2, _⟩ | ⟨hx2, _⟩) |
          (⟨_, _, hψz_U, hCr2⟩ | ⟨_, h2x, _, _⟩)
      · let u_c : ClosedD2 := ⟨h_fwd (ψ y.1), ball_subset_closedBall (hfwd_maps hψy_U).1⟩
        have hCr1' : D_self.disc.core x = D_c.disc.core u_c := by
          rw [hCr1, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ y.1) hψy_U).self_of_nhds
        exact hNT_s x z u_c hxz hD2 hCr1'
      · nlinarith [hρ₀_pos, hρ₀_le_quarter]
      · let u_c : ClosedD2 := ⟨h_fwd (ψ y.1), ball_subset_closedBall (hfwd_maps hψy_U).1⟩
        have hCr1' : D_self.disc.core u_hit = D_c.disc.core u_c := by
          rw [← Subtype.ext hx2, hCr1, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ y.1) hψy_U).self_of_nhds
        exact hp_not_Dc (D_c.disc.range_core_subset ⟨u_c, hCr1'.symm⟩)
      · rw [hx2] at h1x; linarith [hxhit_hi, hρ₀_pos]
      · -- `D_cz.core (ψ y) = D_self.core x = D_cz.core (ψ z)` with BOTH in `U_cz` (`InjOn h_fwd U_cz`)!
        have huy_U : h_fwd (ψ y.1) ∈ U_c := hfwd_maps hψy_U
        have huz_U : h_fwd (ψ z.1) ∈ U_c := hfwd_maps hψz_U
        have hEq_yz : D_c.disc.core ⟨h_fwd (ψ y.1), ball_subset_closedBall huy_U.1⟩ =
            D_c.disc.core ⟨h_fwd (ψ z.1), ball_subset_closedBall huz_U.1⟩ := by
          have hy_eq : discCoreMap4D D_c.disc (h_fwd (ψ y.1)) = discCoreMap4D D_cz.disc (ψ y.1) :=
            ((hfwd_nhds (ψ y.1) hψy_U).self_of_nhds).symm
          have hz_eq : discCoreMap4D D_c.disc (h_fwd (ψ z.1)) = discCoreMap4D D_cz.disc (ψ z.1) :=
            ((hfwd_nhds (ψ z.1) hψz_U).self_of_nhds).symm
          exact (smoothCap_core_eq_discCoreMap4D D_c.disc ⟨h_fwd (ψ y.1), ball_subset_closedBall huy_U.1⟩).trans
            (hy_eq.trans (hCr1.symm.trans (hCr2.trans
              (hz_eq.symm.trans
                (smoothCap_core_eq_discCoreMap4D D_c.disc ⟨h_fwd (ψ z.1), ball_subset_closedBall huz_U.1⟩).symm))))
        have hh_eq : h_fwd (ψ y.1) = h_fwd (ψ z.1) := by
          by_contra hne_f
          exact huy_U.2 ⟨⟨h_fwd (ψ y.1), ball_subset_closedBall huy_U.1⟩,
            ⟨(⟨h_fwd (ψ y.1), ball_subset_closedBall huy_U.1⟩, ⟨h_fwd (ψ z.1), ball_subset_closedBall huz_U.1⟩),
              ⟨fun h => hne_f (congrArg Subtype.val h), hEq_yz⟩, rfl⟩, rfl⟩
        have hψ_eq' := hfwd_inj hψy_U hψz_U hh_eq
        exact hyz (Subtype.ext (by have := congrArg ψ_inv hψ_eq'; rwa [hψ_right, hψ_right] at this))
      · nlinarith [hδs_pos, hρ₀_pos, hρ₀_le_quarter]
    · rcases hDP_cases x z hxz hEq2 with
        ⟨h2x, _, _⟩ | ⟨_, _, hψx, hψz, hC2⟩ | (⟨hx2, _⟩ | ⟨hx2, _⟩) |
          (⟨h2x, _, _, _⟩ | ⟨_, _, _, hCr2⟩)
      · nlinarith [hδs_pos, hρ₀_pos, hρ₀_le_quarter]
      · let ux : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uz : ClosedD2 := ⟨ψ z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have huxz : ux ≠ uz := fun h => hxz (Subtype.ext (by have := congrArg ψ_inv (congrArg Subtype.val h); rwa [hψ_right, hψ_right] at this))
        have hC2' : D_cz.disc.core ux = D_cz.disc.core uz := by rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hC2
        have hm_Pc : D_cz.disc.core ux ∈ P_c := by rw [← hPcz_eq_Pc]; exact ⟨(ux, uz), ⟨huxz, hC2'⟩, rfl⟩
        exact hψx_U.2 ⟨ux, hm_Pc, rfl⟩
      · rw [hx2] at h1x; nlinarith [huhit_gt_ρ₀, hδs_pos, hρ₀_pos, hρ₀_le_quarter]
      · rw [hx2] at h1x; linarith [hxhit_lo, hInner_lt_half]
      · nlinarith [hδs_pos, hρ₀_pos, hρ₀_le_quarter]
      · -- `D_self.core y = D_cz.core (ψ x) = D_self.core z` with `y ≠ z`, contradicting `hNT_s`!
        let u_c : ClosedD2 := ⟨h_fwd (ψ x.1), ball_subset_closedBall (hfwd_maps hψx_U).1⟩
        have hCr1' : D_self.disc.core y = D_c.disc.core u_c := by
          rw [hCr1, smoothCap_core_eq_discCoreMap4D]; exact (hfwd_nhds (ψ x.1) hψx_U).self_of_nhds
        exact hNT_s y z u_c hyz (hCr1.trans hCr2.symm) hCr1'

/-- **Disjoint-Contraction Specialization (`exists_altBdyTwist_pm_one_4d`)**:
Clean specialization of `exists_altBdyTwist_pm_one_crossBalanced_4d` when `D_self.disc.core` is
completely disjoint from `D_contr.disc.core`. -/
theorem exists_altBdyTwist_pm_one_4d
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_self b_merid : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {u_hit : ClosedD2} (hu_open : (u_hit : Euc 2) ∈ OpenD2)
    (hHit_only : ∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hHit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0)
    (hHit_sign_pm : |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0| = 1)
    (hD_disj_contr : Disjoint (range D_self.disc.core) (range D_contr.disc.core))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hD_disj_Vseam : Disjoint (range D_self.disc.core) V_seam)
    (hbD_disj_contr : Disjoint (range b_self.map) (range D_contr.disc.framing))
    (hbD_disj_merid : Disjoint (range b_self.map) (range D_merid.disc.framing))
    (hbD_disj_Vseam : Disjoint (range b_self.map) V_seam)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hHit_not_C : D_self.disc.core u_hit ∉ C_avoid)
    (hBdy_avoid_C : Disjoint (range b_merid.map) C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room) (hU_K : Disjoint U_room K)
    (hD_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ U_room)
    (hContr_U : range D_contr.disc.framing ⊆ U_room)
    (hMerid_U : range D_merid.disc.framing ⊆ U_room)
    (hVseam_U : V_seam ⊆ U_room)
    (δ_sgn : ℤ) (hδ_pm : δ_sgn = 1 ∨ δ_sgn = -1) :
    ∃ D_out : SmoothCap4D b_self,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.framing ⊆
        range D_self.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪
          (U_room \ C_avoid) ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc 2)‖ →
        D_out.disc.framing p = D_self.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ_sgn := by
  have hempty : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_contr.disc.core p.2} = ∅ := by
    ext ⟨x, u⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hEq => Set.disjoint_left.mp hD_disj_contr ⟨x, rfl⟩ ⟨u, hEq.symm⟩
  exact exists_altBdyTwist_pm_one_crossBalanced_4d orient D_self hSelf_sign hSelf_fin hSelf_nt
    D_merid hM_inj D_contr hC_disj_M hC_transv hC_fin hC_nt hC_bal hu_open hHit_only hHit_tr hHit_sign_pm
    (fun x u hEq => False.elim (Set.disjoint_left.mp hD_disj_contr ⟨x, rfl⟩ ⟨u, hEq.symm⟩))
    (hempty ▸ Set.finite_empty)
    (fun x₁ _ u _ _ hEq => Set.disjoint_left.mp hD_disj_contr ⟨x₁, rfl⟩ ⟨u, hEq.symm⟩)
    (fun x u₁ _ _ _ hEq => Set.disjoint_left.mp hD_disj_contr ⟨x, rfl⟩ ⟨u₁, hEq⟩)
    ⟨hempty ▸ Set.finite_empty, by
      have h0 : (hempty ▸ Set.finite_empty : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_contr.disc.core p.2}.Finite).toFinset = ∅ := by
        ext p; simp [hempty]
      rw [h0, Finset.sum_empty]⟩
    V_seam hVseam_open hVseam_bdy hVseam_K hD_disj_Vseam hbD_disj_contr hbD_disj_merid hbD_disj_Vseam
    hC_cpt hHit_not_C hBdy_avoid_C hU_open hU_K hD_open_U hContr_U hMerid_U hVseam_U δ_sgn hδ_pm

end AltBdyTwistStep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv
#print axioms Poincare4DModern.Core.smoothCap_same_core_range_diffeo_on_simple_4d
#print axioms Poincare4DModern.Core.exists_cap_insert_balanced_2kink_4d
#print axioms Poincare4DModern.Core.exists_altBdyTwist_pm_one_crossBalanced_4d
#print axioms Poincare4DModern.Core.exists_altBdyTwist_pm_one_4d
