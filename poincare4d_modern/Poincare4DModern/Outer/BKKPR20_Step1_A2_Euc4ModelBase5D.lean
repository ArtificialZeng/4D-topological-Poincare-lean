import Poincare4DModern.Outer.BKKPR20_Step1_A2_ZigzagObstruction5D
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingLocalModels5D

/-!
# W2-A2 — Concrete `Euc4` Capped-Cylinder Base, Local `(1, 2)` Birth, and Height Reparametrization

Reusable smooth building blocks on the literal capped cylinder `CappedCylinder (Set.univ : Set Euc4)`:

1. **`A2Euc4CappedBase`**:
   - Constant control radius `a2Euc4Delta ≡ 1 / 8`, canonical end equivalences `a2Euc4EndData`,
     explicit `ProperControlMapWitness` `a2Euc4Wctrl` with `r (x, t) = ‖x‖` (via `sphere3_loop_extends`
     and IVT on `BoundaryS1`), smooth proper control map `a2Euc4Rsm (x, t) = √(‖x‖² + 1 / 100)`,
     and automatic `HasControlledEndPaths5D S 1` whenever `S.r_sm = a2Euc4Rsm`.
2. **`A2Euc4GlobalChartBridge`**:
   - Global smooth chart `a2GlobChart` on `CappedInterior (Set.univ : Set Euc4)` and affine vertical
     coordinate `z = 6 t - 1 / 2` transferring Euclidean functions `F_z : Euc 5 → ℝ` and vector fields
     `V_z : Euc 5 → Euc 5` to `CappedCylinder Set.univ`, `SmoothVectorField 5`, critical points,
     Morse nondegeneracy, diagonal-Hessian Sylvester index uniqueness (`a2_index_of_diag_hessian`),
     Lie derivatives, vertical collars, and integral curves.
3. **`A2LocalBirth12`**:
   - Explicit smooth `(1, 2)` local birth function `a2LocalBirth12Fun ρ δ` (index 1 at `z = 3δ/4`,
     index 2 at `z = -3δ/4`, vertical gap `c₀ ∈ [δ, 3δ/2]`), exact separated flow field `a2Birth12LocVF`
     on the inner ball `r_⊥² ≤ ρ² / 2`, and globally ascending blended field `a2Birth12VF` equal to
     `6 e_4` outside the birth box.
4. **`A2HeightReparam`**:
   - Explicit `C^∞` strictly increasing height reparametrization `a2HeightReparam c₀ : ℝ → ℝ` with
     `deriv ≥ 1 / 2`, equal to `id` on `(-∞, 0] ∪ [5, ∞)`, exact affine slope `1 / (5 ε)` on
     `[1 - 4ε/5, 1]` (mapping `[1 - ε/2, 1)` onto `[9/10, 1)`), and exact slope `1` on
     `[1 + 3ε, 1 + 5ε]` mapping into `[2, 2 + 2ε] ⊂ (7/4, 9/4)`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical RealInnerProductSpace

private abbrev Euc5 := Euc 5

/-! ## Section 1: Concrete `Euc4` Capped Cylinder, Control Map, and Smooth Radius -/

section A2Euc4CappedBase

/-- Constant control radius `δ ≡ 1 / 8`. -/
def a2Euc4Delta : ControlRadius where
  toFun _ := (1 / 8 : ℝ)
  continuous_toFun := continuous_const
  pos _ := by norm_num

lemma a2Euc4Delta_le : ∀ t : HalfLine, a2Euc4Delta t ≤ 1 / 8 := fun _ => le_rfl

/-- Canonical homeomorphism `(Set.univ : Set Euc4) ≃ₜ Euc4`. -/
def a2Euc4Equiv : (Set.univ : Set Euc4) ≃ₜ Euc4 := Homeomorph.Set.univ Euc4

private lemma a2_isProperMap_proj_ret (f : unitInterval × CappedCylinder (Set.univ : Set Euc4) →
    CappedCylinder (Set.univ : Set Euc4))
    (hf_cont : Continuous f)
    (hf_fst : ∀ p, (f p).1.1 = p.2.1.1) : IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf_cont, fun K hK => ?_⟩
  have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
    hK.image (continuous_fst.comp continuous_subtype_val)
  let K1 : Set Euc4 := (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K
  let box : Set (unitInterval × CappedCylinder (Set.univ : Set Euc4)) :=
    Set.univ ×ˢ {w : CappedCylinder (Set.univ : Set Euc4) | w.1.1 ∈ K1}
  have hbox_cpt : IsCompact box := by
    refine isCompact_univ.prod ?_
    let emb : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, Or.inr trivial⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    have hEq : {w : CappedCylinder (Set.univ : Set Euc4) | w.1.1 ∈ K1} =
        emb.symm '' (K1 ×ˢ (Set.univ : Set unitInterval)) := by
      ext w
      constructor
      · intro hw
        exact ⟨w.1, ⟨hw, trivial⟩, Subtype.ext rfl⟩
      · rintro ⟨z, ⟨hz, _⟩, rfl⟩
        exact hz
    rw [hEq]
    exact (hK1.prod isCompact_univ).image emb.symm.continuous
  refine hbox_cpt.of_isClosed_subset (hK.isClosed.preimage hf_cont) fun p hp => ?_
  refine ⟨trivial, ?_⟩
  change p.2.1.1 ∈ K1
  rw [← hf_fst p]
  exact ⟨f p, hp, rfl⟩

/-- Canonical linear proper end-equivalence data on `CappedCylinder (Set.univ : Set Euc4)`. -/
def a2Euc4EndData : CappedProperEndData (Set.univ : Set Euc4) where
  r₀ := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  R₀ :=
    { toFun := fun p => ⟨(p.2.1.1, ⟨p.1.1 * p.2.1.2.1,
        ⟨mul_nonneg p.1.2.1 p.2.1.2.2.1,
         mul_le_one₀ p.1.2.2 p.2.1.2.2.1 p.2.1.2.2.2⟩⟩), Or.inr trivial⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun w => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; simp [cappedBottom]
      map_one_left := fun w => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; simp }
  hR₀_proper := a2_isProperMap_proj_ret _ (by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    (fun _ => rfl)
  r₁ := ⟨fun w => ⟨w.1.1, trivial⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  R₁ :=
    { toFun := fun p => ⟨(p.2.1.1, ⟨1 - p.1.1 + p.1.1 * p.2.1.2.1,
        ⟨by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1],
         by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.2]⟩⟩), Or.inr trivial⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun p : unitInterval × CappedCylinder (Set.univ : Set Euc4) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous (fun p : unitInterval × CappedCylinder (Set.univ : Set Euc4) => (p.2.1.2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
        exact (continuous_const.sub h1).add (h1.mul h2)
      map_zero_left := fun w => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; simp [cappedTop]
      map_one_left := fun w => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; simp }
  hR₁_proper := a2_isProperMap_proj_ret _ (by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : unitInterval × CappedCylinder (Set.univ : Set Euc4) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : unitInterval × CappedCylinder (Set.univ : Set Euc4) => (p.2.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_const.sub h1).add (h1.mul h2))
    (fun _ => rfl)

private lemma a2_isPreconnected_boundaryS1 : IsPreconnected (Set.univ : Set BoundaryS1) := by
  let cp : unitInterval → BoundaryS1 := fun u =>
    ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1)], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
  have hcp_cont : Continuous cp := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
  have hcp_surj : Set.range cp = Set.univ := by
    ext z; simp only [mem_range, mem_univ, iff_true]
    have hz1 : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
      have hsq : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    let w : ℂ := ⟨z.1 0, z.1 1⟩
    have hw : ‖w‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have : w.re * w.re + w.im * w.im = 1 := by simpa [w, sq] using hz1
      rw [this, Real.sqrt_one]
    let θ := Complex.arg w
    have h2pi : 0 < 2 * Real.pi := by positivity
    let t0 : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
    have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases h : 0 ≤ θ
      · simp only [t0, h, ↓reduceIte, mem_Icc]
        exact ⟨div_nonneg h h2pi.le, (div_le_one h2pi).mpr (by linarith [Complex.arg_le_pi w, Real.pi_pos])⟩
      · simp only [t0, h, ↓reduceIte, mem_Icc]
        exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) h2pi.le,
          (div_le_one h2pi).mpr (by linarith)⟩
    refine ⟨⟨t0, ht0⟩, ?_⟩
    have hcos : Real.cos (2 * Real.pi * t0) = z.1 0 := by
      have h1 : Real.cos θ = z.1 0 := by
        have := Complex.cos_arg (show w ≠ 0 by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw)
        simpa [w, hw] using this
      by_cases h : 0 ≤ θ
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, h1]
    have hsin : Real.sin (2 * Real.pi * t0) = z.1 1 := by
      have h1 : Real.sin θ = z.1 1 := by
        have := Complex.sin_arg w
        simpa [w, hw] using this
      by_cases h : 0 ≤ θ
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.sin_add_two_pi, h1]
    ext i; fin_cases i
    · simpa [cp] using hcos
    · simpa [cp] using hsin
  rw [← hcp_surj, ← Set.image_univ]
  exact isPreconnected_univ.image cp hcp_cont.continuousOn

private lemma a2_radial_cone_real_continuous (f : C(BoundaryS1, ℝ)) (z₁ : BoundaryS1) :
    let cone : ClosedD2 → ℝ := fun x =>
      if hx : (x : Euc2) = 0 then f z₁
      else
        let r := ‖(x : Euc2)‖
        let u : BoundaryS1 := ⟨r⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        (1 - r) * f z₁ + r * f u
    Continuous cone := by
  intro cone
  have hS1_cpt : IsCompact (Set.univ : Set BoundaryS1) := isCompact_univ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ u : BoundaryS1, |f u - f z₁| ≤ M := by
    have hcont : Continuous (fun u : BoundaryS1 => |f u - f z₁|) :=
      continuous_abs.comp (f.continuous.sub continuous_const)
    obtain ⟨u₀, _, hu₀⟩ := hS1_cpt.exists_isMaxOn ⟨z₁, trivial⟩ hcont.continuousOn
    exact ⟨max 1 |f u₀ - f z₁|, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun u => (hu₀ trivial).trans (le_max_right _ _)⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : Euc2) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / M, div_pos hε hM.1, fun y hy => ?_⟩
    have hy_norm : ‖(y : Euc2)‖ < ε / M := by
      simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
    have hcx : cone x = f z₁ := by simp [cone, hx]
    rw [hcx]
    by_cases hy0 : (y : Euc2) = 0
    · simp [cone, hy0, hε]
    · simp only [cone, hy0, ↓reduceDIte, Real.dist_eq]
      set u : BoundaryS1 := ⟨‖(y : Euc2)‖⁻¹ • (y : Euc2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hy0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
      have hdiff : ((1 - ‖(y : Euc2)‖) * f z₁ + ‖(y : Euc2)‖ * f u) - f z₁ =
          ‖(y : Euc2)‖ * (f u - f z₁) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc ‖(y : Euc2)‖ * |f u - f z₁|
          ≤ ‖(y : Euc2)‖ * M := mul_le_mul_of_nonneg_left (hM.2 u) (norm_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hy_norm hM.1
        _ = ε := div_mul_cancel₀ ε hM.1.ne'
  · let uFun : ClosedD2 → BoundaryS1 := fun y =>
      ⟨if h : (y : Euc2) = 0 then z₁.1 else ‖(y : Euc2)‖⁻¹ • (y : Euc2), by
        by_cases h : (y : Euc2) = 0
        · simp [h]
        · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    let g : ClosedD2 → ℝ := fun y => (1 - ‖(y : Euc2)‖) * f z₁ + ‖(y : Euc2)‖ * f (uFun y)
    have hopen : IsOpen {y : ClosedD2 | (y : Euc2) ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    have heq : cone =ᶠ[𝓝 x] g := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [cone, g, uFun, hy]
    rw [continuousAt_congr heq]
    have hunit : ContinuousAt uFun x := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      exact (((continuous_subtype_val.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)).smul
        continuous_subtype_val.continuousAt).congr (by
          filter_upwards [hopen.mem_nhds hx] with y hy; simp [uFun, hy])
    exact ((continuousAt_const.sub continuous_subtype_val.norm.continuousAt).mul continuousAt_const).add
      (continuous_subtype_val.norm.continuousAt.mul (f.continuous.continuousAt.comp hunit))

/-- Explicit proper control map `r(x, t) = ‖x‖` on `CappedCylinder (Set.univ : Set Euc4)`
with exact zero-tracking deformation retractions and exact zero-error loop filling. -/
def a2Euc4Wctrl :
    ProperControlMapWitness
      (singleEndProperHCobordismOfCapped (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv)
      a2Euc4Delta where
  r w := ⟨‖w.1.1‖, norm_nonneg _⟩
  continuous_r := (continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  proper_r := by
    rw [Filter.tendsto_def]
    intro s hs
    rw [Filter.mem_cocompact] at hs ⊢
    obtain ⟨K, hK, hKsub⟩ := hs
    have hK_bdd : Bornology.IsBounded ((Subtype.val : HalfLine → ℝ) '' K) :=
      (hK.image continuous_subtype_val).isBounded
    obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℝ)
    let emb : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, Or.inr trivial⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    let B : Set (CappedCylinder (Set.univ : Set Euc4)) :=
      emb.symm '' (Metric.closedBall (0 : Euc4) (max R 0) ×ˢ (Set.univ : Set unitInterval))
    have hB_cpt : IsCompact B :=
      ((isCompact_closedBall (0 : Euc4) (max R 0)).prod isCompact_univ).image emb.symm.continuous
    refine ⟨B, hB_cpt, fun w hw => hKsub fun hrK => hw ?_⟩
    refine ⟨w.1, ⟨?_, trivial⟩, Subtype.ext rfl⟩
    have hmem : ‖w.1.1‖ ∈ Metric.closedBall (0 : ℝ) R := hR ⟨⟨‖w.1.1‖, norm_nonneg _⟩, hrK, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hmem (le_max_left R 0)
  track_H₀ := fun w s₁ s₂ => by
    have hEq : (⟨‖((singleEndProperHCobordismOfCapped (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv).H₀ (w, s₁)).1.1‖, norm_nonneg _⟩ : HalfLine) =
      ⟨‖((singleEndProperHCobordismOfCapped (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv).H₀ (w, s₂)).1.1‖, norm_nonneg _⟩ := rfl
    rw [hEq, dist_self]; exact a2Euc4Delta.pos _
  track_H₁ := fun w s₁ s₂ => by
    have hEq : (⟨‖((singleEndProperHCobordismOfCapped (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv).H₁ (w, s₁)).1.1‖, norm_nonneg _⟩ : HalfLine) =
      ⟨‖((singleEndProperHCobordismOfCapped (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv).H₁ (w, s₂)).1.1‖, norm_nonneg _⟩ := rfl
    rw [hEq, dist_self]; exact a2Euc4Delta.pos _
  loop_fill := fun γ => by
    let γx : C(BoundaryS1, Euc4) :=
      ⟨fun z => (γ z).1.1, continuous_fst.comp (continuous_subtype_val.comp γ.continuous)⟩
    let γt : C(BoundaryS1, ℝ) :=
      ⟨fun z => ((γ z).1.2 : ℝ),
       continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp γ.continuous))⟩
    let z₁ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]; simp⟩
    let coneT : ClosedD2 → ℝ := fun x =>
      if hx : (x : Euc2) = 0 then γt z₁
      else
        let r := ‖(x : Euc2)‖
        let u : BoundaryS1 := ⟨r⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        (1 - r) * γt z₁ + r * γt u
    have hconeT_cont : Continuous coneT := a2_radial_cone_real_continuous γt z₁
    have hconeT_mem : ∀ x : ClosedD2, coneT x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
      by_cases hx : (x : Euc2) = 0
      · simp only [coneT, hx, ↓reduceDIte]; exact (γ z₁).1.2.2
      · simp only [coneT, hx, ↓reduceDIte]
        have hr0 : 0 ≤ ‖(x : Euc2)‖ := norm_nonneg _
        have hr1 : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
        set u : BoundaryS1 := ⟨‖(x : Euc2)‖⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        have h1 : 0 ≤ γt z₁ ∧ γt z₁ ≤ 1 := (γ z₁).1.2.2
        have h2 : 0 ≤ γt u ∧ γt u ≤ 1 := (γ u).1.2.2
        exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
    have hconeT_bdry : ∀ z : BoundaryS1, coneT (boundaryS1ToD2 z) = γt z := fun z => by
      have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hz0 : (z : Euc2) ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
      simp only [coneT, boundaryS1ToD2, hz0, ↓reduceDIte, hz1, sub_self, zero_mul, zero_add, one_mul]
      have hz_eq : (⟨(1 : ℝ)⁻¹ • (z : Euc2), by rw [inv_one, one_smul]; exact z.2⟩ : BoundaryS1) = z := by
        ext1; simp
      rw [hz_eq]
    -- Build `Fx : C(ClosedD2, Euc4)` extending `γx` whose norm always lies between two `‖γx z‖` values.
    have hFx : ∃ Fx : C(ClosedD2, Euc4),
        (∀ z : BoundaryS1, Fx (boundaryS1ToD2 z) = γx z) ∧
        ∀ x : ClosedD2, ∃ z : BoundaryS1, ‖Fx x‖ = ‖γx z‖ := by
      have hivt : ∀ (a b : BoundaryS1) (v : ℝ),
          min ‖γx a‖ ‖γx b‖ ≤ v → v ≤ max ‖γx a‖ ‖γx b‖ →
          ∃ z : BoundaryS1, v = ‖γx z‖ := by
        intro a b v hlo hhi
        rcases le_total ‖γx a‖ ‖γx b‖ with hab | hba
        · rw [min_eq_left hab] at hlo; rw [max_eq_right hab] at hhi
          obtain ⟨z, _, hz⟩ := a2_isPreconnected_boundaryS1.intermediate_value (mem_univ a) (mem_univ b)
            γx.continuous.norm.continuousOn ⟨hlo, hhi⟩
          exact ⟨z, hz.symm⟩
        · rw [min_eq_right hba] at hlo; rw [max_eq_left hba] at hhi
          obtain ⟨z, _, hz⟩ := a2_isPreconnected_boundaryS1.intermediate_value (mem_univ b) (mem_univ a)
            γx.continuous.norm.continuousOn ⟨hlo, hhi⟩
          exact ⟨z, hz.symm⟩
      by_cases hzero : ∃ z₀ : BoundaryS1, γx z₀ = 0
      · obtain ⟨z₀, hz₀⟩ := hzero
        obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ u : BoundaryS1, ‖γx u‖ ≤ M := by
          obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn ⟨z₁, trivial⟩ γx.continuous.norm.continuousOn
          exact ⟨max 1 ‖γx u₀‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
            fun u => (hu₀ trivial).trans (le_max_right _ _)⟩
        let FxFun : ClosedD2 → Euc4 := fun x =>
          if hx : (x : Euc2) = 0 then 0
          else
            let r := ‖(x : Euc2)‖
            let u : BoundaryS1 := ⟨r⁻¹ • (x : Euc2), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
            r • γx u
        have hFx_cont : Continuous FxFun := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : (x : Euc2) = 0
          · rw [Metric.continuousAt_iff]
            intro ε hε
            refine ⟨ε / M, div_pos hε hM.1, fun y hy => ?_⟩
            have hy_norm : ‖(y : Euc2)‖ < ε / M := by
              simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
            have hFx0 : FxFun x = 0 := by simp [FxFun, hx]
            rw [hFx0, dist_zero_right]
            by_cases hy0 : (y : Euc2) = 0
            · simp [FxFun, hy0, hε]
            · simp only [FxFun, hy0, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (norm_nonneg _)]
              calc ‖(y : Euc2)‖ * ‖γx _‖
                  ≤ ‖(y : Euc2)‖ * M := mul_le_mul_of_nonneg_left (hM.2 _) (norm_nonneg _)
                _ < (ε / M) * M := mul_lt_mul_of_pos_right hy_norm hM.1
                _ = ε := div_mul_cancel₀ ε hM.1.ne'
          · let uFun : ClosedD2 → BoundaryS1 := fun y =>
              ⟨if h : (y : Euc2) = 0 then z₁.1 else ‖(y : Euc2)‖⁻¹ • (y : Euc2), by
                by_cases h : (y : Euc2) = 0
                · simp [h]
                · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                    abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
            let g : ClosedD2 → Euc4 := fun y => ‖(y : Euc2)‖ • γx (uFun y)
            have hopen : IsOpen {y : ClosedD2 | (y : Euc2) ≠ 0} :=
              isOpen_ne.preimage continuous_subtype_val
            have heq : FxFun =ᶠ[𝓝 x] g := by
              filter_upwards [hopen.mem_nhds hx] with y hy; simp [FxFun, g, uFun, hy]
            rw [continuousAt_congr heq]
            have hunit : ContinuousAt uFun x := by
              rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
              exact (((continuous_subtype_val.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)).smul
                continuous_subtype_val.continuousAt).congr (by
                  filter_upwards [hopen.mem_nhds hx] with y hy; simp [uFun, hy])
            exact continuous_subtype_val.norm.continuousAt.smul (γx.continuous.continuousAt.comp hunit)
        refine ⟨⟨FxFun, hFx_cont⟩, ?_, ?_⟩
        · intro z
          have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
          have hz0 : (z : Euc2) ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
          simp [FxFun, boundaryS1ToD2, hz0, hz1]
        · intro x
          by_cases hx : (x : Euc2) = 0
          · refine ⟨z₀, ?_⟩; simp [FxFun, hx, hz₀]
          · set u : BoundaryS1 := ⟨‖(x : Euc2)‖⁻¹ • (x : Euc2), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
            have hnorm : ‖FxFun x‖ = ‖(x : Euc2)‖ * ‖γx u‖ := by
              simp [FxFun, hx, norm_smul, u]
            have h0 : ‖γx z₀‖ = 0 := by rw [hz₀, norm_zero]
            have hle : ‖FxFun x‖ ≤ ‖γx u‖ := by
              rw [hnorm]
              calc ‖(x : Euc2)‖ * ‖γx u‖ ≤ 1 * ‖γx u‖ :=
                    mul_le_mul_of_nonneg_right (norm_le_one_of_closedD2 x) (norm_nonneg _)
                _ = ‖γx u‖ := one_mul _
            exact hivt z₀ u ‖FxFun x‖
              (by rw [h0, min_eq_left (norm_nonneg _)]; exact norm_nonneg _)
              (by rw [h0, max_eq_right (norm_nonneg _)]; exact hle)
      · push Not at hzero
        let γS3 : C(BoundaryS1, Metric.sphere (0 : Euc4) 1) :=
          ⟨fun z => ⟨‖γx z‖⁻¹ • γx z, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (norm_pos_iff.mpr (hzero z)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero z))]⟩,
           by
             refine Continuous.subtype_mk ?_ _
             exact (γx.continuous.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hzero z)).smul γx.continuous⟩
        obtain ⟨G, hG⟩ := sphere3_loop_extends γS3
        let normS1 : C(BoundaryS1, ℝ) := ⟨fun z => ‖γx z‖, γx.continuous.norm⟩
        let rad : ClosedD2 → ℝ := fun x =>
          if hx : (x : Euc2) = 0 then normS1 z₁
          else
            let r := ‖(x : Euc2)‖
            let u : BoundaryS1 := ⟨r⁻¹ • (x : Euc2), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
            (1 - r) * normS1 z₁ + r * normS1 u
        have hrad_cont : Continuous rad := a2_radial_cone_real_continuous normS1 z₁
        have hrad_nn : ∀ x : ClosedD2, 0 ≤ rad x := fun x => by
          by_cases hx : (x : Euc2) = 0
          · simp only [rad, hx, ↓reduceDIte]; change 0 ≤ ‖γx z₁‖; exact norm_nonneg _
          · simp only [rad, hx, ↓reduceDIte]
            have hr0 : 0 ≤ ‖(x : Euc2)‖ := norm_nonneg _
            have hr1 : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
            have h1 : 0 ≤ normS1 z₁ := by change 0 ≤ ‖γx z₁‖; exact norm_nonneg _
            have h2 : ∀ u : BoundaryS1, 0 ≤ normS1 u := fun u => by change 0 ≤ ‖γx u‖; exact norm_nonneg _
            nlinarith [h2 ⟨‖(x : Euc2)‖⁻¹ • (x : Euc2), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩]
        refine ⟨⟨fun x => rad x • (G x : Euc4),
            hrad_cont.smul (continuous_subtype_val.comp G.continuous)⟩, ?_, ?_⟩
        · intro z
          have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
          have hz0 : (z : Euc2) ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
          have hradz : rad (boundaryS1ToD2 z) = ‖γx z‖ := by
            simp only [rad, boundaryS1ToD2, hz0, ↓reduceDIte, hz1, sub_self, zero_mul, zero_add, one_mul]
            have hz_eq : (⟨(1 : ℝ)⁻¹ • (z : Euc2), by rw [inv_one, one_smul]; exact z.2⟩ : BoundaryS1) = z := by
              ext1; simp
            rw [hz_eq]; rfl
          change rad (boundaryS1ToD2 z) • (G (boundaryS1ToD2 z) : Euc4) = γx z
          rw [hradz, hG z]
          change ‖γx z‖ • (‖γx z‖⁻¹ • γx z) = γx z
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero z)), one_smul]
        · intro x
          have hG1 : ‖(G x : Euc4)‖ = 1 := by simp [mem_sphere_zero_iff_norm]
          have hnorm : ‖rad x • (G x : Euc4)‖ = rad x := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrad_nn x), hG1, mul_one]
          change ∃ z, ‖rad x • (G x : Euc4)‖ = ‖γx z‖
          rw [hnorm]
          by_cases hx : (x : Euc2) = 0
          · refine ⟨z₁, ?_⟩; simp [rad, normS1, hx]
          · set u : BoundaryS1 := ⟨‖(x : Euc2)‖⁻¹ • (x : Euc2), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
            have hrx : rad x = (1 - ‖(x : Euc2)‖) * ‖γx z₁‖ + ‖(x : Euc2)‖ * ‖γx u‖ := by
              simp [rad, normS1, hx, u]
            have hr0 : 0 ≤ ‖(x : Euc2)‖ := norm_nonneg _
            have hr1 : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
            exact hivt z₁ u (rad x)
              (by rw [hrx]; nlinarith [min_le_left ‖γx z₁‖ ‖γx u‖, min_le_right ‖γx z₁‖ ‖γx u‖])
              (by rw [hrx]; nlinarith [le_max_left ‖γx z₁‖ ‖γx u‖, le_max_right ‖γx z₁‖ ‖γx u‖])
    obtain ⟨Fx, hFx_bdry, hFx_norm⟩ := hFx
    let F : C(ClosedD2, CappedCylinder (Set.univ : Set Euc4)) :=
      ⟨fun x => ⟨(Fx x, ⟨coneT x, hconeT_mem x⟩), Or.inr trivial⟩,
       (Fx.continuous.prodMk (hconeT_cont.subtype_mk hconeT_mem)).subtype_mk _⟩
    refine ⟨F, ?_, ?_⟩
    · intro z
      apply Subtype.ext; apply Prod.ext
      · exact hFx_bdry z
      · apply Subtype.ext; exact hconeT_bdry z
    · intro x
      obtain ⟨z, hz⟩ := hFx_norm x
      refine ⟨z, ?_⟩
      change dist (⟨‖Fx x‖, norm_nonneg _⟩ : HalfLine) ⟨‖γx z‖, norm_nonneg _⟩ < a2Euc4Delta _
      have hEq : (⟨‖Fx x‖, norm_nonneg _⟩ : HalfLine) = ⟨‖γx z‖, norm_nonneg _⟩ := Subtype.ext hz
      rw [hEq, dist_self]
      exact a2Euc4Delta.pos _

/-- Smooth proper radial control map `r_sm (x, t) = √(‖x‖² + 1 / 100)` on `CappedCylinder Set.univ`. -/
def a2Euc4Rsm (w : CappedCylinder (Set.univ : Set Euc4)) : ℝ :=
  Real.sqrt (‖w.1.1‖ ^ 2 + 1 / 100)

lemma a2Euc4Rsm_continuous : Continuous a2Euc4Rsm :=
  Real.continuous_sqrt.comp
    (((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).pow 2).add continuous_const)

lemma a2Euc4Rsm_close (w : CappedCylinder (Set.univ : Set Euc4)) :
    |a2Euc4Rsm w - (a2Euc4Wctrl.r w).1| < 1 / 8 := by
  unfold a2Euc4Rsm a2Euc4Wctrl
  dsimp only
  have hnn : 0 ≤ ‖w.1.1‖ := norm_nonneg _
  have hge : ‖w.1.1‖ ≤ Real.sqrt (‖w.1.1‖ ^ 2 + 1 / 100) := by
    calc ‖w.1.1‖ = Real.sqrt (‖w.1.1‖ ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (‖w.1.1‖ ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
  have hle : Real.sqrt (‖w.1.1‖ ^ 2 + 1 / 100) ≤ ‖w.1.1‖ + 1 / 10 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

lemma a2Euc4Rsm_proper : Tendsto a2Euc4Rsm (cocompact (CappedCylinder (Set.univ : Set Euc4))) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let emb : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, Or.inr trivial⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let K : Set (CappedCylinder (Set.univ : Set Euc4)) :=
    emb.symm '' (Metric.closedBall (0 : Euc4) (max B 0) ×ˢ (Set.univ : Set unitInterval))
  have hK_cpt : IsCompact K :=
    ((isCompact_closedBall (0 : Euc4) (max B 0)).prod isCompact_univ).image emb.symm.continuous
  filter_upwards [hK_cpt.compl_mem_cocompact] with w hw
  have hgt : max B 0 < ‖w.1.1‖ := by
    by_contra hle
    push Not at hle
    apply hw
    refine ⟨w.1, ⟨?_, trivial⟩, Subtype.ext rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hge : ‖w.1.1‖ ≤ a2Euc4Rsm w := by
    unfold a2Euc4Rsm
    calc ‖w.1.1‖ = Real.sqrt (‖w.1.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w.1.1)).symm
      _ ≤ Real.sqrt (‖w.1.1‖ ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
  linarith [le_max_left B 0]

lemma a2Euc4Rsm_lipschitz (w₁ w₂ : CappedCylinder (Set.univ : Set Euc4)) :
    |a2Euc4Rsm w₁ - a2Euc4Rsm w₂| ≤ ‖w₁.1.1 - w₂.1.1‖ := by
  unfold a2Euc4Rsm
  set a := ‖w₁.1.1‖
  set b := ‖w₂.1.1‖
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hsum_pos : 0 < Real.sqrt (a ^ 2 + 1 / 100) + Real.sqrt (b ^ 2 + 1 / 100) := by positivity
  have hmul : (Real.sqrt (a ^ 2 + 1 / 100) - Real.sqrt (b ^ 2 + 1 / 100)) *
      (Real.sqrt (a ^ 2 + 1 / 100) + Real.sqrt (b ^ 2 + 1 / 100)) = (a - b) * (a + b) := by
    have h1 : Real.sqrt (a ^ 2 + 1 / 100) ^ 2 = a ^ 2 + 1 / 100 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (b ^ 2 + 1 / 100) ^ 2 = b ^ 2 + 1 / 100 := Real.sq_sqrt (by positivity)
    nlinarith
  have hge_a : a ≤ Real.sqrt (a ^ 2 + 1 / 100) :=
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_nn).symm
      _ ≤ Real.sqrt (a ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
  have hge_b : b ≤ Real.sqrt (b ^ 2 + 1 / 100) :=
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb_nn).symm
      _ ≤ Real.sqrt (b ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)
  have hab : |a - b| ≤ ‖w₁.1.1 - w₂.1.1‖ := abs_norm_sub_norm_le w₁.1.1 w₂.1.1
  have hab_sq : |Real.sqrt (a ^ 2 + 1 / 100) - Real.sqrt (b ^ 2 + 1 / 100)| *
      (Real.sqrt (a ^ 2 + 1 / 100) + Real.sqrt (b ^ 2 + 1 / 100)) = |a - b| * (a + b) := by
    have := congrArg abs hmul
    rw [abs_mul, abs_mul, abs_of_pos hsum_pos, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at this
    exact this
  have hle_prod : |Real.sqrt (a ^ 2 + 1 / 100) - Real.sqrt (b ^ 2 + 1 / 100)| *
      (Real.sqrt (a ^ 2 + 1 / 100) + Real.sqrt (b ^ 2 + 1 / 100)) ≤
      ‖w₁.1.1 - w₂.1.1‖ * (Real.sqrt (a ^ 2 + 1 / 100) + Real.sqrt (b ^ 2 + 1 / 100)) := by
    rw [hab_sq]
    calc |a - b| * (a + b)
        ≤ ‖w₁.1.1 - w₂.1.1‖ * (a + b) :=
          mul_le_mul_of_nonneg_right hab (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖w₁.1.1 - w₂.1.1‖ * (Real.sqrt (a ^ 2 + 1 / 100) + Real.sqrt (b ^ 2 + 1 / 100)) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  exact le_of_mul_le_mul_right hle_prod hsum_pos

/-- Automatic `HasControlledEndPaths5D S 1` on `Euc4` whenever `S.r_sm = a2Euc4Rsm`. -/
lemma a2Euc4HasControlledEndPaths
    (S : BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
    (hr : S.r_sm = a2Euc4Rsm) :
    HasControlledEndPaths5D S 1 := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · intro x₁ x₂ a b γ hγ
    refine ⟨{ toFun := fun t => (γ t).1.1
              continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
              source' := by rw [γ.source]; rfl
              target' := by rw [γ.target]; rfl }, fun t => ?_⟩
    rw [hr]
    change a - 1 ≤ a2Euc4Rsm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1) ∧
      a2Euc4Rsm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1) ≤ b + 1
    have hEq : a2Euc4Rsm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1) = a2Euc4Rsm (γ t) := rfl
    rw [hEq, ← hr]
    exact ⟨by linarith [(hγ t).1], by linarith [(hγ t).2]⟩
  · intro u₁ u₂ a b γ hγ
    refine ⟨{ toFun := fun t => ⟨(γ t).1.1, trivial⟩
              continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _
              source' := by apply Subtype.ext; rw [γ.source]; rfl
              target' := by apply Subtype.ext; rw [γ.target]; rfl }, fun t => ?_⟩
    rw [hr]
    change a - 1 ≤ a2Euc4Rsm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1, trivial⟩) ∧
      a2Euc4Rsm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1, trivial⟩) ≤ b + 1
    have hEq : a2Euc4Rsm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1, trivial⟩) = a2Euc4Rsm (γ t) := rfl
    rw [hEq, ← hr]
    exact ⟨by linarith [(hγ t).1], by linarith [(hγ t).2]⟩

end A2Euc4CappedBase

/-! ## Section 2: Global Chart & Affine-Height Coordinate Bridge on `CappedInterior Set.univ` -/

section A2Euc4GlobalChartBridge

/-- Single global smooth chart on `CappedInterior (Set.univ : Set Euc4)`. -/
def a2GlobChart : OpenPartialHomeomorph (CappedInterior (Set.univ : Set Euc4)) Euc5 :=
  mkCappedInteriorChart (Set.univ : Set Euc4) (OpenPartialHomeomorph.refl Euc4)

lemma a2GlobChart_eq_chartAt (w : CappedInterior (Set.univ : Set Euc4)) :
    chartAt Euc5 w = a2GlobChart := rfl

lemma a2GlobChart_mem_maximalAtlas :
    a2GlobChart ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior (Set.univ : Set Euc4)) := by
  let w₀ : CappedInterior (Set.univ : Set Euc4) :=
    ⟨⟨(0, ⟨1 / 2, by norm_num, by norm_num⟩), Or.inr trivial⟩, by norm_num, by norm_num⟩
  simpa only [a2GlobChart_eq_chartAt w₀] using
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w₀)

lemma a2GlobChart_source : a2GlobChart.source = Set.univ := by
  ext w; simp [a2GlobChart, mkCappedInteriorChart_source]

lemma a2GlobChart_target : a2GlobChart.target = {y : Euc5 | y 4 ∈ Set.Ioo (0 : ℝ) 1} := by
  ext y; simp [a2GlobChart, mkCappedInteriorChart_target]

/-- Affine vertical rescaling `(x₀, x₁, x₂, x₃, t) ↦ (x₀, x₁, x₂, x₃, 6 t - 1/2)`. -/
def a2ToZ (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (y 1) (y 2) (y 3) (6 * y 4 - 1 / 2)

/-- Inverse vertical rescaling `(x₀, x₁, x₂, x₃, z) ↦ (x₀, x₁, x₂, x₃, (z + 1/2) / 6)`. -/
def a2FromZ (z : Euc5) : Euc5 :=
  mkEuc5 (z 0) (z 1) (z 2) (z 3) ((z 4 + 1 / 2) / 6)

/-- Linear part of `a2ToZ`: `(v₀, v₁, v₂, v₃, v₄) ↦ (v₀, v₁, v₂, v₃, 6 v₄)`. -/
def a2ToZLin : Euc5 ≃L[ℝ] Euc5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => mkEuc5 (v 0) (v 1) (v 2) (v 3) (6 * v 4)
      invFun := fun v => mkEuc5 (v 0) (v 1) (v 2) (v 3) (v 4 / 6)
      map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
      map_smul' := fun r v => by apply euc5_ext <;> simp <;> ring
      left_inv := fun v => by apply euc5_ext <;> simp <;> ring
      right_inv := fun v => by apply euc5_ext <;> simp <;> ring }

lemma a2ToZ_a2FromZ (z : Euc5) : a2ToZ (a2FromZ z) = z := by
  apply euc5_ext <;> simp [a2ToZ, a2FromZ] <;> ring

lemma a2FromZ_a2ToZ (y : Euc5) : a2FromZ (a2ToZ y) = y := by
  apply euc5_ext <;> simp [a2ToZ, a2FromZ] <;> ring

lemma contDiff_a2ToZ : ContDiff ℝ ∞ a2ToZ := by
  have heq : a2ToZ = fun y => a2ToZLin y + mkEuc5 0 0 0 0 (-(1 / 2 : ℝ)) := by
    ext y i; fin_cases i <;> simp [a2ToZ, a2ToZLin] <;> ring
  rw [heq]
  exact a2ToZLin.contDiff.add contDiff_const

lemma contDiff_a2FromZ : ContDiff ℝ ∞ a2FromZ := by
  have heq : a2FromZ = fun z => a2ToZLin.symm z + mkEuc5 0 0 0 0 (1 / 12 : ℝ) := by
    ext z i; fin_cases i <;> simp [a2FromZ, a2ToZLin] <;> ring
  rw [heq]
  exact a2ToZLin.symm.contDiff.add contDiff_const

lemma hasFDerivAt_a2ToZ (y : Euc5) : HasFDerivAt a2ToZ (a2ToZLin : Euc5 →L[ℝ] Euc5) y := by
  have heq : a2ToZ = fun v => a2ToZLin v + mkEuc5 0 0 0 0 (-(1 / 2 : ℝ)) := by
    ext v i; fin_cases i <;> simp [a2ToZ, a2ToZLin] <;> ring
  rw [heq]
  simpa using a2ToZLin.hasFDerivAt.add_const (mkEuc5 0 0 0 0 (-(1 / 2 : ℝ)))

lemma a2Euc4Rsm_smooth_int :
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (a2Euc4Rsm ∘ Subtype.val : CappedInterior (Set.univ : Set Euc4) → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨a2Euc4Rsm_continuous.comp continuous_subtype_val, fun w _ => ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    Set.preimage_univ, Set.inter_univ, Function.id_comp]
  have hsq_pos : ∀ y : Euc5, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + 1 / 100 ≠ 0 := fun y => by
    positivity
  have hcd : ContDiff ℝ ∞ (fun y : Euc5 => Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + 1 / 100)) := by
    have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
    have hpoly : ContDiff ℝ ∞ (fun y : Euc5 => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + 1 / 100) :=
      (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)).add contDiff_const
    exact hpoly.sqrt hsq_pos
  refine hcd.contDiffOn.congr fun y _ => ?_
  change Real.sqrt (‖(a2GlobChart.symm y).1.1.1‖ ^ 2 + 1 / 100) = _
  have hnorm : ‖(a2GlobChart.symm y).1.1.1‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    have hx : ∀ i : Fin 4, (a2GlobChart.symm y).1.1.1 i = y ⟨i.1, by omega⟩ := fun i => by
      fin_cases i <;> rfl
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, hx]
  rw [hnorm]

/-- Lift a function `F_z : Euc5 → ℝ` in `(x₀, x₁, x₂, x₃, z)` coordinates to `CappedCylinder Set.univ`. -/
def a2LiftFun (F_z : Euc5 → ℝ) (w : CappedCylinder (Set.univ : Set Euc4)) : ℝ :=
  F_z (mkEuc5 (w.1.1 0) (w.1.1 1) (w.1.1 2) (w.1.1 3) (6 * (w.1.2 : ℝ) - 1 / 2))

lemma a2LiftFun_continuous {F_z : Euc5 → ℝ} (hF : Continuous F_z) : Continuous (a2LiftFun F_z) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hcoord : Continuous (fun w : CappedCylinder (Set.univ : Set Euc4) =>
      mkEuc5 (w.1.1 0) (w.1.1 1) (w.1.1 2) (w.1.1 3) (6 * (w.1.2 : ℝ) - 1 / 2)) := by
    refine toEuc.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj 0 : Euc4 →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    · exact (EuclideanSpace.proj 1 : Euc4 →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    · exact (EuclideanSpace.proj 2 : Euc4 →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    · exact (EuclideanSpace.proj 3 : Euc4 →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    · exact (continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub continuous_const
  exact hF.comp hcoord

lemma a2LiftFun_comp_globSymm (F_z : Euc5 → ℝ) {y : Euc5} (hy : y ∈ a2GlobChart.target) :
    (a2LiftFun F_z ∘ Subtype.val) (a2GlobChart.symm y) = F_z (a2ToZ y) := by
  have hht : ((a2GlobChart.symm y).1.1.2 : ℝ) = y 4 :=
    mkCappedInteriorChart_symm_height (Set.univ : Set Euc4) (OpenPartialHomeomorph.refl Euc4) hy
  have hx : ∀ i : Fin 4, (a2GlobChart.symm y).1.1.1 i = y ⟨i.1, by omega⟩ := fun i => by
    fin_cases i <;> rfl
  simp only [Function.comp_apply, a2LiftFun, a2ToZ, hht, hx 0, hx 1, hx 2, hx 3]
  rfl

lemma a2LiftFun_smooth_int {F_z : Euc5 → ℝ} (hF : ContDiff ℝ ∞ F_z) :
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (a2LiftFun F_z ∘ Subtype.val : CappedInterior (Set.univ : Set Euc4) → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨(a2LiftFun_continuous hF.continuous).comp continuous_subtype_val, fun w _ => ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    Set.preimage_univ, Set.inter_univ, Function.id_comp]
  refine (hF.comp contDiff_a2ToZ).contDiffOn.congr fun y hy => ?_
  have hy' : y ∈ a2GlobChart.target := hy.2
  exact a2LiftFun_comp_globSymm F_z hy'

lemma a2LiftFun_localRep_eventuallyEq (F_z : Euc5 → ℝ) (w : CappedInterior (Set.univ : Set Euc4)) :
    localRep 5 (a2LiftFun F_z ∘ Subtype.val) w =ᶠ[𝓝 (a2GlobChart w)] (F_z ∘ a2ToZ) := by
  have hw_tgt : a2GlobChart w ∈ a2GlobChart.target :=
    a2GlobChart.map_source (by simp [a2GlobChart_source])
  filter_upwards [a2GlobChart.open_target.mem_nhds hw_tgt] with y hy
  exact a2LiftFun_comp_globSymm F_z hy

lemma a2LiftFun_isCriticalPt_iff {F_z : Euc5 → ℝ} (hF : ContDiff ℝ ∞ F_z)
    (w : CappedInterior (Set.univ : Set Euc4)) :
    IsCriticalPt 5 (a2LiftFun F_z ∘ Subtype.val) w ↔ fderiv ℝ F_z (a2ToZ (a2GlobChart w)) = 0 := by
  have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (a2LiftFun F_z ∘ Subtype.val) w :=
    (a2LiftFun_smooth_int hF w).mdifferentiableAt (by simp)
  rw [isCriticalPt_iff_localRep hmd]
  have hext : extChartAt (𝓘(ℝ, Euc5)) w w = a2GlobChart w := rfl
  rw [hext, (a2LiftFun_localRep_eventuallyEq F_z w).fderiv_eq]
  have hcomp : HasFDerivAt (F_z ∘ a2ToZ)
      ((fderiv ℝ F_z (a2ToZ (a2GlobChart w))).comp (a2ToZLin : Euc5 →L[ℝ] Euc5)) (a2GlobChart w) :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp (a2GlobChart w) (hasFDerivAt_a2ToZ _)
  rw [hcomp.fderiv]
  constructor
  · intro h0
    ext v
    have hv := congrArg (fun L : Euc5 →L[ℝ] ℝ => L (a2ToZLin.symm v)) h0
    simpa using hv
  · intro h0; rw [h0, ContinuousLinearMap.zero_comp]

lemma a2LiftFun_isNondegenerateCrit_iff {F_z : Euc5 → ℝ} (hF : ContDiff ℝ ∞ F_z)
    (w : CappedInterior (Set.univ : Set Euc4)) :
    IsNondegenerateCrit 5 (a2LiftFun F_z ∘ Subtype.val) w ↔
      fderiv ℝ F_z (a2ToZ (a2GlobChart w)) = 0 ∧
      Function.Bijective (fderiv ℝ (fderiv ℝ F_z) (a2ToZ (a2GlobChart w))) := by
  unfold IsNondegenerateCrit
  rw [a2LiftFun_isCriticalPt_iff hF w]
  refine and_congr_right fun _ => ?_
  have hext : extChartAt (𝓘(ℝ, Euc5)) w w = a2GlobChart w := rfl
  rw [hext]
  have hfd_ev : fderiv ℝ (localRep 5 (a2LiftFun F_z ∘ Subtype.val) w) =ᶠ[𝓝 (a2GlobChart w)]
      fun y => (fderiv ℝ F_z (a2ToZ y)).comp (a2ToZLin : Euc5 →L[ℝ] Euc5) := by
    have hev0 := a2LiftFun_localRep_eventuallyEq F_z w
    have hopen := a2GlobChart.open_target.mem_nhds
      (a2GlobChart.map_source (by simp [a2GlobChart_source] : w ∈ a2GlobChart.source))
    filter_upwards [hopen] with y hy
    have hev_y : localRep 5 (a2LiftFun F_z ∘ Subtype.val) w =ᶠ[𝓝 y] (F_z ∘ a2ToZ) := by
      filter_upwards [a2GlobChart.open_target.mem_nhds hy] with z hz
      exact a2LiftFun_comp_globSymm F_z hz
    rw [hev_y.fderiv_eq]
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp y (hasFDerivAt_a2ToZ y)).fderiv
  rw [hfd_ev.fderiv_eq]
  let postComp : (Euc5 →L[ℝ] ℝ) ≃L[ℝ] (Euc5 →L[ℝ] ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun (L : Euc5 →L[ℝ] ℝ) => L.comp (a2ToZLin : Euc5 →L[ℝ] Euc5)
        invFun := fun (L : Euc5 →L[ℝ] ℝ) => L.comp (a2ToZLin.symm : Euc5 →L[ℝ] Euc5)
        map_add' := fun _ _ => ContinuousLinearMap.add_comp _ _ _
        map_smul' := fun _ _ => ContinuousLinearMap.smul_comp _ _ _
        left_inv := fun L => by ext v; simp
        right_inv := fun L => by ext v; simp }
  have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ F_z) := hF.fderiv_right (by simp)
  have hcomp : HasFDerivAt (fun y => postComp (fderiv ℝ F_z (a2ToZ y)))
      ((postComp : (Euc5 →L[ℝ] ℝ) →L[ℝ] (Euc5 →L[ℝ] ℝ)).comp
        ((fderiv ℝ (fderiv ℝ F_z) (a2ToZ (a2GlobChart w))).comp (a2ToZLin : Euc5 →L[ℝ] Euc5)))
      (a2GlobChart w) :=
    postComp.hasFDerivAt.comp (a2GlobChart w)
      ((hfd_cd.differentiable (by simp) _).hasFDerivAt.comp (a2GlobChart w) (hasFDerivAt_a2ToZ _))
  change Function.Bijective (fderiv ℝ (fun y => postComp (fderiv ℝ F_z (a2ToZ y))) (a2GlobChart w)) ↔ _
  rw [hcomp.fderiv]
  change Function.Bijective (postComp ∘ fderiv ℝ (fderiv ℝ F_z) (a2ToZ (a2GlobChart w)) ∘ a2ToZLin) ↔ _
  constructor
  · intro hbij
    have h1 : Function.Bijective (fderiv ℝ (fderiv ℝ F_z) (a2ToZ (a2GlobChart w)) ∘ a2ToZLin) :=
      (Function.Bijective.of_comp_iff' postComp.bijective _).mp hbij
    exact (Function.Bijective.of_comp_iff _ a2ToZLin.bijective).mp h1
  · intro hbij
    exact postComp.bijective.comp (hbij.comp a2ToZLin.bijective)

private lemma a2_chartVec_glob_eq
    (V : ∀ w : CappedInterior (Set.univ : Set Euc4), TangentSpace (𝓘(ℝ, Euc5)) w)
    {y : Euc5} (hy : y ∈ a2GlobChart.target) :
    chartVec a2GlobChart V y =
      tangentSpaceCastModel (𝓘(ℝ, Euc5)) (a2GlobChart.symm y) (V (a2GlobChart.symm y)) := by
  have hu_src : a2GlobChart.symm y ∈ a2GlobChart.source := by simp [a2GlobChart_source]
  have hright : a2GlobChart (a2GlobChart.symm y) = y := a2GlobChart.right_inv hy
  have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) a2GlobChart (a2GlobChart.symm y) :=
    ((contMDiffOn_of_mem_maximalAtlas a2GlobChart_mem_maximalAtlas).contMDiffAt
      (a2GlobChart.open_source.mem_nhds hu_src)).mdifferentiableAt (by simp)
  have hwr : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (a2GlobChart.symm y) a2GlobChart =ᶠ[𝓝 y] id := by
    filter_upwards [a2GlobChart.open_target.mem_nhds hy] with z hz
    change a2GlobChart (a2GlobChart.symm z) = z
    exact a2GlobChart.right_inv hz
  unfold chartVec
  simp only [mfderiv, hmd, ↓reduceIte]
  have hext : extChartAt (𝓘(ℝ, Euc5)) (a2GlobChart.symm y) (a2GlobChart.symm y) = y := hright
  have hrange : Set.range (𝓘(ℝ, Euc5)) = Set.univ := by simp
  change fderivWithin ℝ (writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (a2GlobChart.symm y) a2GlobChart)
      (Set.range (𝓘(ℝ, Euc5))) (extChartAt (𝓘(ℝ, Euc5)) (a2GlobChart.symm y) (a2GlobChart.symm y))
      (tangentSpaceCastModel (𝓘(ℝ, Euc5)) (a2GlobChart.symm y) (V (a2GlobChart.symm y))) = _
  rw [hrange, fderivWithin_univ, hext, hwr.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

/-- Lift a smooth Euclidean vector field `V_z : Euc5 → Euc5` (in `(x, z)` coordinates) to a
`SmoothVectorField 5 (CappedInterior Set.univ)`. -/
def a2LiftVF (V_z : Euc5 → Euc5) (hV : ContDiff ℝ ∞ V_z) :
    SmoothVectorField 5 (CappedInterior (Set.univ : Set Euc4)) where
  toFun w :=
    (tangentSpaceCastModel (𝓘(ℝ, Euc5)) w).symm (a2ToZLin.symm (V_z (a2ToZ (a2GlobChart w))))
  smooth_chartVec := fun e he => by
    intro y hy
    have hw_src : e.symm y ∈ a2GlobChart.source := by simp [a2GlobChart_source]
    have hy_g : a2GlobChart (e.symm y) ∈ a2GlobChart.target := a2GlobChart.map_source hw_src
    have hch_ev : chartVec e (fun w =>
        (tangentSpaceCastModel (𝓘(ℝ, Euc5)) w).symm (a2ToZLin.symm (V_z (a2ToZ (a2GlobChart w))))) =ᶠ[𝓝 y]
        fun u => fderiv ℝ (e ∘ a2GlobChart.symm) (a2GlobChart (e.symm u))
          (a2ToZLin.symm (V_z (a2ToZ (a2GlobChart (e.symm u))))) := by
      filter_upwards [e.open_target.mem_nhds hy] with u hu
      have hu_src : e.symm u ∈ a2GlobChart.source := by simp [a2GlobChart_source]
      have hu_g : a2GlobChart (e.symm u) ∈ a2GlobChart.target := a2GlobChart.map_source hu_src
      have hchg := SmoothVectorField.chartVec_change
        (fun w => (tangentSpaceCastModel (𝓘(ℝ, Euc5)) w).symm (a2ToZLin.symm (V_z (a2ToZ (a2GlobChart w)))))
        a2GlobChart_mem_maximalAtlas he hu_g (by rw [a2GlobChart.left_inv hu_src]; exact e.map_target hu)
      rw [a2GlobChart.left_inv hu_src, e.right_inv hu] at hchg
      have hcv_g := a2_chartVec_glob_eq
        (fun w => (tangentSpaceCastModel (𝓘(ℝ, Euc5)) w).symm (a2ToZLin.symm (V_z (a2ToZ (a2GlobChart w)))))
        hu_g
      rw [a2GlobChart.left_inv hu_src] at hcv_g
      simp only [ContinuousLinearEquiv.apply_symm_apply] at hcv_g
      rw [hchg, hcv_g]
    have hcomp_ge : ContDiffAt ℝ ∞ (a2GlobChart ∘ e.symm) y := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e.symm y :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hy)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ a2GlobChart (e.symm y) :=
        (contMDiffOn_of_mem_maximalAtlas a2GlobChart_mem_maximalAtlas).contMDiffAt
          (a2GlobChart.open_source.mem_nhds hw_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
    have hcomp_eg : ContDiffAt ℝ ∞ (e ∘ a2GlobChart.symm) (a2GlobChart (e.symm y)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ a2GlobChart.symm (a2GlobChart (e.symm y)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas a2GlobChart_mem_maximalAtlas).contMDiffAt
          (a2GlobChart.open_target.mem_nhds hy_g)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e (a2GlobChart.symm (a2GlobChart (e.symm y))) := by
        rw [a2GlobChart.left_inv hw_src]
        exact (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (e.map_target hy))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ a2GlobChart.symm)) (a2GlobChart (e.symm y)) :=
      hcomp_eg.fderiv_right (by simp)
    have h1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ (e ∘ a2GlobChart.symm) (a2GlobChart (e.symm u))) y :=
      hfd_cd.comp y hcomp_ge
    have h2 : ContDiffAt ℝ ∞ (fun u => a2ToZLin.symm (V_z (a2ToZ (a2GlobChart (e.symm u))))) y :=
      (a2ToZLin.symm.contDiff.comp (hV.comp contDiff_a2ToZ)).contDiffAt.comp y hcomp_ge
    exact ((h1.clm_apply h2).congr_of_eventuallyEq hch_ev).contDiffWithinAt

lemma a2LiftVF_chartVec_glob (V_z : Euc5 → Euc5) (hV : ContDiff ℝ ∞ V_z)
    {y : Euc5} (hy : y ∈ a2GlobChart.target) :
    chartVec a2GlobChart (a2LiftVF V_z hV).toFun y = a2ToZLin.symm (V_z (a2ToZ y)) := by
  rw [a2_chartVec_glob_eq (a2LiftVF V_z hV).toFun hy]
  change (tangentSpaceCastModel (𝓘(ℝ, Euc5)) (a2GlobChart.symm y))
    ((tangentSpaceCastModel (𝓘(ℝ, Euc5)) (a2GlobChart.symm y)).symm
      (a2ToZLin.symm (V_z (a2ToZ (a2GlobChart (a2GlobChart.symm y)))))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, a2GlobChart.right_inv hy]

lemma a2LiftVF_lieDeriv_eq {F_z : Euc5 → ℝ} (hF : ContDiff ℝ ∞ F_z)
    {V_z : Euc5 → Euc5} (hV : ContDiff ℝ ∞ V_z)
    (w : CappedInterior (Set.univ : Set Euc4)) :
    (a2LiftVF V_z hV).lieDeriv (a2LiftFun F_z ∘ Subtype.val) w =
      fderiv ℝ F_z (a2ToZ (a2GlobChart w)) (V_z (a2ToZ (a2GlobChart w))) := by
  have hw_tgt : a2GlobChart w ∈ a2GlobChart.target :=
    a2GlobChart.map_source (by simp [a2GlobChart_source])
  have hlie := (a2LiftVF V_z hV).lieDeriv_chart (a2LiftFun_smooth_int hF) a2GlobChart_mem_maximalAtlas hw_tgt
  rw [a2GlobChart.left_inv (by simp [a2GlobChart_source])] at hlie
  rw [hlie, a2LiftVF_chartVec_glob V_z hV hw_tgt]
  have hev : (a2LiftFun F_z ∘ Subtype.val) ∘ a2GlobChart.symm =ᶠ[𝓝 (a2GlobChart w)] (F_z ∘ a2ToZ) := by
    filter_upwards [a2GlobChart.open_target.mem_nhds hw_tgt] with y hy
    exact a2LiftFun_comp_globSymm F_z hy
  rw [hev.fderiv_eq]
  have hcomp : HasFDerivAt (F_z ∘ a2ToZ)
      ((fderiv ℝ F_z (a2ToZ (a2GlobChart w))).comp (a2ToZLin : Euc5 →L[ℝ] Euc5)) (a2GlobChart w) :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp (a2GlobChart w) (hasFDerivAt_a2ToZ _)
  rw [hcomp.fderiv]
  simp

lemma a2LiftVF_vertical_of_eq {V_z : Euc5 → Euc5} (hV : ContDiff ℝ ∞ V_z)
    {w : CappedInterior (Set.univ : Set Euc4)}
    (h6 : V_z (a2ToZ (a2GlobChart w)) = mkEuc5 0 0 0 0 6) :
    tangentSpaceCastModel (𝓘(ℝ, Euc5)) w ((a2LiftVF V_z hV).toFun w) =
      EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
  change a2ToZLin.symm (V_z (a2ToZ (a2GlobChart w))) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
  rw [h6]
  apply euc5_ext <;> simp [a2ToZLin]

/-- Lift an integral curve `γ_z : ℝ → Euc5` of `V_z` staying in `z 4 ∈ (-1/2, 11/2)` to an
exact integral curve of `a2LiftVF V_z hV` on `CappedInterior Set.univ`. -/
lemma a2LiftVF_isIntegralCurve_of_z {V_z : Euc5 → Euc5} (hV : ContDiff ℝ ∞ V_z)
    {γ_z : ℝ → Euc5} (hγ_bd : ∀ t : ℝ, γ_z t 4 ∈ Set.Ioo (-(1 / 2 : ℝ)) (11 / 2))
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ_z (V_z (γ_z t)) t) :
    (a2LiftVF V_z hV).IsIntegralCurve (fun t => a2GlobChart.symm (a2FromZ (γ_z t))) Set.univ := by
  have hmem_tgt : ∀ t : ℝ, a2FromZ (γ_z t) ∈ a2GlobChart.target := fun t => by
    rw [a2GlobChart_target]
    change (γ_z t 4 + 1 / 2) / 6 ∈ Set.Ioo (0 : ℝ) 1
    exact ⟨by linarith [(hγ_bd t).1], by linarith [(hγ_bd t).2]⟩
  have hγ_cont : Continuous γ_z := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
  refine ⟨?_, ?_⟩
  · exact (a2GlobChart.continuousOn_symm.comp (contDiff_a2FromZ.continuous.comp hγ_cont).continuousOn
      fun t _ => hmem_tgt t)
  · intro t _ e he hsrc
    have hglob_d : HasDerivAt (fun τ => a2FromZ (γ_z τ))
        (a2ToZLin.symm (V_z (γ_z t))) t := by
      have hlin : HasFDerivAt a2FromZ (a2ToZLin.symm : Euc5 →L[ℝ] Euc5) (γ_z t) := by
        have hfun : a2FromZ = fun z => a2ToZLin.symm z + mkEuc5 0 0 0 0 (1 / 12 : ℝ) := by
          ext z i; fin_cases i <;> simp [a2FromZ, a2ToZLin] <;> ring
        rw [hfun]
        simpa using a2ToZLin.symm.hasFDerivAt.add_const (mkEuc5 0 0 0 0 (1 / 12 : ℝ))
      exact hlin.comp_hasDerivAt t (hγ_deriv t)
    have hcd_eg : ContDiffAt ℝ ∞ (e ∘ a2GlobChart.symm) (a2FromZ (γ_z t)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ a2GlobChart.symm (a2FromZ (γ_z t)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas a2GlobChart_mem_maximalAtlas).contMDiffAt
          (a2GlobChart.open_target.mem_nhds (hmem_tgt t))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e (a2GlobChart.symm (a2FromZ (γ_z t))) :=
        (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hfd_eg : HasFDerivAt (e ∘ a2GlobChart.symm)
        (fderiv ℝ (e ∘ a2GlobChart.symm) (a2FromZ (γ_z t))) (a2FromZ (γ_z t)) :=
      (hcd_eg.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfd_eg.comp_hasDerivAt t hglob_d
    have hchg := SmoothVectorField.chartVec_change (a2LiftVF V_z hV).toFun
      a2GlobChart_mem_maximalAtlas he (hmem_tgt t) hsrc
    rw [a2LiftVF_chartVec_glob V_z hV (hmem_tgt t), a2ToZ_a2FromZ] at hchg
    rw [hchg]
    exact hcomp

/-- **Diagonal-Hessian Sylvester Index Lemma**: if `F_z : Euc5 → ℝ` is `C^∞`, has `fderiv F_z p_z = 0`,
and its Euclidean gradient `grad_z` has diagonal derivative `L v = mkEuc5 (d 0 * v 0) ... (d 4 * v 4)`
at `p_z` with `d i ≠ 0` and `k₀ = #{i | d i < 0}`, then every `C¹` Morse chart on `CappedInterior Set.univ`
putting `a2LiftFun F_z` into `morseQuad k' 5` has `k' = k₀`! -/
theorem a2_index_of_diag_hessian
    {F_z : Euc5 → ℝ} (hF : ContDiff ℝ ∞ F_z)
    {w : CappedInterior (Set.univ : Set Euc4)}
    {grad_z : Euc5 → Euc5} (hgrad_eq : ∀ z, HasFDerivAt F_z (innerSL ℝ (grad_z z)) z)
    (hcrit_z : grad_z (a2ToZ (a2GlobChart w)) = 0)
    {d : Fin 5 → ℝ} (hd_ne : ∀ i, d i ≠ 0)
    (hhess : HasFDerivAt grad_z
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Euc5 => mkEuc5 (d 0 * v 0) (d 1 * v 1) (d 2 * v 2) (d 3 * v 3) (d 4 * v 4)
           map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
           map_smul' := fun (r : ℝ) v => by apply euc5_ext <;> simp <;> ring } : Euc5 →ₗ[ℝ] Euc5))
      (a2ToZ (a2GlobChart w)))
    {k₀ : ℕ} (hk₀_le : k₀ ≤ 5)
    (σ : Equiv.Perm (Fin 5))
    (hσ_neg : ∀ j : Fin 5, j.1 < k₀ → d (σ j) < 0)
    (hσ_pos : ∀ j : Fin 5, k₀ ≤ j.1 → 0 < d (σ j)) :
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior (Set.univ : Set Euc4)) Euc5),
      w ∈ φ'.source → φ' w = 0 →
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, a2LiftFun F_z (φ'.symm y).1 = a2LiftFun F_z w.1 + morseQuad k' 5 y) →
      k' = k₀ := by
  intro k' hk'_le φ' hw_src hφ'0 hφ'_c1 hφ's_c1 hquad'
  let x₀ : Euc5 := a2ToZ (a2GlobChart w)
  have hcrit_F : fderiv ℝ F_z x₀ = 0 := by
    rw [(hgrad_eq x₀).fderiv, hcrit_z, map_zero]
  let f₀ : Euc5 → ℝ := fun z => F_z (x₀ + z) - F_z x₀
  have hf₀_c3 : ContDiffOn ℝ (((1 : ℕ) : WithTop ℕ∞) + 2) f₀ (Metric.ball (0 : Euc5) 1) := by
    have h3 : (((1 : ℕ) : WithTop ℕ∞) + 2) = 3 := by norm_num
    rw [h3]
    exact (((hF.of_le (by simp)).comp (contDiff_const.add contDiff_id)).sub contDiff_const).contDiffOn
  have hf₀_0 : f₀ 0 = 0 := by simp [f₀]
  have hf₀_crit : fderiv ℝ f₀ 0 = 0 := by
    have hcomp : HasFDerivAt f₀ ((fderiv ℝ F_z (x₀ + 0)).comp (ContinuousLinearMap.id ℝ Euc5)) 0 :=
      (((hF.differentiable (by simp) _).hasFDerivAt).comp (0 : Euc5)
        ((hasFDerivAt_id (0 : Euc5)).const_add x₀)).sub_const (F_z x₀)
    rw [hcomp.fderiv, add_zero, hcrit_F, ContinuousLinearMap.zero_comp]
  obtain ⟨H, hH_c1, _, hH_rep, _⟩ :=
    hadamard_quadratic_critical (k := 1) zero_lt_one hf₀_c3 hf₀_0 hf₀_crit
  let Q : Euc5 → ℝ := fun v => ∑ i : Fin 5, ∑ j : Fin 5, v i * H 0 i j * v j
  -- Step 1: Identify `Q v = (1/2) * ∑ i, d i * (v i)^2` via 1D second derivative along `t ↦ x₀ + t • v`.
  have hQ_diag : ∀ v : Euc5, Q v = (1 / 2 : ℝ) * ∑ i : Fin 5, d i * (v i) ^ 2 := by
    intro v
    let u : ℝ → ℝ := fun t => f₀ (t • v)
    have hu0 : u 0 = 0 := by simp [u, f₀]
    have hu_d : ∀ t : ℝ, HasDerivAt u (⟪grad_z (x₀ + t • v), v⟫) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => x₀ + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
      have h2 := ((hgrad_eq (x₀ + t • v)).comp_hasDerivAt t h1).sub_const (F_z x₀)
      simpa [u, f₀, innerSL_apply_apply] using h2
    have hu'_d : HasDerivAt (fun t : ℝ => ⟪grad_z (x₀ + t • v), v⟫) (∑ i : Fin 5, d i * (v i) ^ 2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x₀ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have hhess' := hhess
      have hx0_eq : a2ToZ (a2GlobChart w) = x₀ + (0 : ℝ) • v := by simp [x₀]
      rw [hx0_eq] at hhess'
      have h2 := hhess'.comp_hasDerivAt (0 : ℝ) h1
      have h3 := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      have hsymm : (⇑(innerSL ℝ v) ∘ grad_z ∘ fun s : ℝ => x₀ + s • v) =
          fun t : ℝ => ⟪grad_z (x₀ + t • v), v⟫ :=
        funext fun t => by simp [innerSL_apply_apply, real_inner_comm]
      rw [hsymm] at h3
      have hval : ⟪v, mkEuc5 (d 0 * v 0) (d 1 * v 1) (d 2 * v 2) (d 3 * v 3) (d 4 * v 4)⟫ =
          ∑ i : Fin 5, d i * (v i) ^ 2 := by
        rw [inner_euc5, Fin.sum_univ_five]
        simp [mkEuc5]
        ring
      simpa [innerSL_apply_apply, hval] using h3
    have hlim_diag : Tendsto (fun t : ℝ => u t / t ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin 5, d i * (v i) ^ 2)) := by
      set c := ∑ i : Fin 5, d i * (v i) ^ 2
      have hslope' : Tendsto (fun t : ℝ => (⟪grad_z (x₀ + t • v), v⟫) / t) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
        have hs := hasDerivAt_iff_tendsto_slope_zero.mp hu'_d
        refine hs.congr' (Filter.Eventually.of_forall fun t => ?_)
        simp only [zero_smul, zero_add, add_zero, smul_eq_mul, div_eq_inv_mul]
        rw [show grad_z x₀ = 0 from hcrit_z, inner_zero_left, sub_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope' (ε / 2) (half_pos hε)))
      refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ₁, hδ₁, ?_⟩)
      intro t ht_ball ht0
      have ht_abs : |t| < δ₁ := by simpa [Real.dist_eq] using ht_ball
      let g : ℝ → ℝ := fun s => u s - (1 / 2 : ℝ) * c * s ^ 2
      have hg0 : g 0 = 0 := by simp [g, hu0]
      have hg_d : ∀ s : ℝ, HasDerivAt g (⟪grad_z (x₀ + s • v), v⟫ - c * s) s := fun s => by
        have hsq : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * c * r ^ 2) (c * s) s := by
          have := ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * c))
          have hval : (1 / 2 : ℝ) * c * ((2 : ℕ) * s ^ (2 - 1)) = c * s := by simp; ring
          rwa [hval] at this
        exact (hu_d s).sub hsq
      have hdiff_bound : ∀ s : ℝ, s ≠ 0 → |s| < δ₁ → |⟪grad_z (x₀ + s • v), v⟫ - c * s| ≤ (ε / 2) * |s| := by
        intro s hs0 hs_lt
        have hdist := hball (by simpa [Real.dist_eq] using hs_lt) hs0
        rw [Real.dist_eq] at hdist
        have hEq : ⟪grad_z (x₀ + s • v), v⟫ - c * s = (⟪grad_z (x₀ + s • v), v⟫ / s - c) * s := by
          field_simp [hs0]
        rw [hEq, abs_mul]
        exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg s)
      have hgt : |g t| ≤ (ε / 2) * t ^ 2 := by
        rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with hneg | hpos
        · have hcont : ContinuousOn g (Set.Icc t 0) :=
            (continuous_iff_continuousAt.mpr fun s => (hg_d s).continuousAt).continuousOn
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
            (fun s => ⟪grad_z (x₀ + s • v), v⟫ - c * s) hneg hcont (fun s _ => hg_d s)
          have hξ0 : ξ ≠ 0 := hξ.2.ne
          have hξ_abs : |ξ| < |t| := by
            rw [abs_of_neg hneg, abs_of_neg hξ.2]; linarith [hξ.1]
          have hbd := hdiff_bound ξ hξ0 (hξ_abs.trans ht_abs)
          have hgt_eq : g t = (⟪grad_z (x₀ + ξ • v), v⟫ - c * ξ) * t := by
            rw [hg0, zero_sub, zero_sub] at hslope
            have := (div_eq_iff (neg_ne_zero.mpr ht0)).mp hslope.symm
            linarith
          rw [hgt_eq, abs_mul]
          calc |⟪grad_z (x₀ + ξ • v), v⟫ - c * ξ| * |t|
              ≤ ((ε / 2) * |ξ|) * |t| := mul_le_mul_of_nonneg_right hbd (abs_nonneg t)
            _ ≤ ((ε / 2) * |t|) * |t| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs.le (by positivity)) (abs_nonneg t)
            _ = (ε / 2) * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        · have hcont : ContinuousOn g (Set.Icc 0 t) :=
            (continuous_iff_continuousAt.mpr fun s => (hg_d s).continuousAt).continuousOn
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
            (fun s => ⟪grad_z (x₀ + s • v), v⟫ - c * s) hpos hcont (fun s _ => hg_d s)
          have hξ0 : ξ ≠ 0 := hξ.1.ne'
          have hξ_abs : |ξ| < |t| := by
            rw [abs_of_pos hpos, abs_of_pos hξ.1]; linarith [hξ.2]
          have hbd := hdiff_bound ξ hξ0 (hξ_abs.trans ht_abs)
          have hgt_eq : g t = (⟪grad_z (x₀ + ξ • v), v⟫ - c * ξ) * t := by
            rw [hg0, sub_zero, sub_zero] at hslope
            exact (div_eq_iff ht0).mp hslope.symm
          rw [hgt_eq, abs_mul]
          calc |⟪grad_z (x₀ + ξ • v), v⟫ - c * ξ| * |t|
              ≤ ((ε / 2) * |ξ|) * |t| := mul_le_mul_of_nonneg_right hbd (abs_nonneg t)
            _ ≤ ((ε / 2) * |t|) * |t| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_abs.le (by positivity)) (abs_nonneg t)
            _ = (ε / 2) * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      rw [Real.dist_eq]
      have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_ne_zero ht0
      have htne : t ≠ 0 := ht0
      have hsub : u t / t ^ 2 - (1 / 2 : ℝ) * c = g t / t ^ 2 := by
        simp only [g]; field_simp [htne]
      rw [hsub, abs_div, abs_of_pos ht2, div_lt_iff₀ ht2]
      nlinarith
    have hlim_Q : Tendsto (fun t : ℝ => u t / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (Q v)) := by
      have hw_lim : Tendsto (fun t : ℝ => t • v) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Euc5)) := by
        have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      have hH_lim : ∀ i j : Fin 5, Tendsto (fun t : ℝ => H (t • v) i j) (𝓝[≠] (0 : ℝ)) (𝓝 (H 0 i j)) :=
        fun i j => ((hH_c1 i j).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).tendsto.comp hw_lim
      have hsum : Tendsto (fun t : ℝ => ∑ i : Fin 5, ∑ j : Fin 5, v i * H (t • v) i j * v j)
          (𝓝[≠] (0 : ℝ)) (𝓝 (Q v)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (tendsto_const_nhds.mul (hH_lim i j)).mul tendsto_const_nhds
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hw_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht0 htb
      have hrep := hH_rep (t • v) htb
      change ∑ i : Fin 5, ∑ j : Fin 5, v i * H (t • v) i j * v j = f₀ (t • v) / t ^ 2
      rw [hrep]
      have htne : t ≠ 0 := ht0
      rw [eq_div_iff (pow_ne_zero 2 htne)]
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    exact tendsto_nhds_unique hlim_Q hlim_diag
  -- Step 2: Pull `φ'.symm` into `z`-coordinates and identify `morseQuad k' 5 v = Q (A₁ v)`.
  let ψ : Euc5 → Euc5 := fun y => a2ToZ (a2GlobChart (φ'.symm y))
  have hψ0 : ψ 0 = x₀ := by
    change a2ToZ (a2GlobChart (φ'.symm 0)) = a2ToZ (a2GlobChart w)
    rw [← hφ'0, φ'.left_inv hw_src]
  have hψ_c1 : ContDiffOn ℝ 1 ψ φ'.target := by
    have hcomp : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 (a2GlobChart ∘ φ'.symm) φ'.target :=
      ((contMDiffOn_of_mem_maximalAtlas a2GlobChart_mem_maximalAtlas).of_le (by simp)).comp hφ's_c1
        (fun _ _ => by simp [a2GlobChart_source])
    rw [contMDiffOn_iff_contDiffOn] at hcomp
    exact (contDiff_a2ToZ.of_le (by simp)).comp_contDiffOn hcomp
  have hψ_bij : Function.Bijective (fderiv ℝ ψ 0) := by
    let ψ_inv : Euc5 → Euc5 := fun z => φ' (a2GlobChart.symm (a2FromZ z))
    let Vz : Set Euc5 := {z : Euc5 | a2FromZ z ∈ a2GlobChart.target ∧ a2GlobChart.symm (a2FromZ z) ∈ φ'.source}
    have hVz_open : IsOpen Vz := by
      have h1 : IsOpen (a2FromZ ⁻¹' a2GlobChart.target) :=
        a2GlobChart.open_target.preimage contDiff_a2FromZ.continuous
      have h2 : ContinuousOn (fun z => a2GlobChart.symm (a2FromZ z)) (a2FromZ ⁻¹' a2GlobChart.target) :=
        a2GlobChart.continuousOn_symm.comp contDiff_a2FromZ.continuous.continuousOn fun _ hz => hz
      exact h2.isOpen_inter_preimage h1 φ'.open_source
    have hx₀_Vz : x₀ ∈ Vz := by
      have h1 : a2FromZ x₀ = a2GlobChart w := a2FromZ_a2ToZ _
      refine ⟨by rw [h1]; exact a2GlobChart.map_source (by simp [a2GlobChart_source]), ?_⟩
      rw [h1, a2GlobChart.left_inv (by simp [a2GlobChart_source])]; exact hw_src
    have hψ_inv_c1 : ContDiffAt ℝ 1 ψ_inv x₀ := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 a2GlobChart.symm (a2FromZ x₀) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas a2GlobChart_mem_maximalAtlas).of_le (by simp)).contMDiffAt
          (a2GlobChart.open_target.mem_nhds hx₀_Vz.1)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' (a2GlobChart.symm (a2FromZ x₀)) :=
        hφ'_c1.contMDiffAt (φ'.open_source.mem_nhds hx₀_Vz.2)
      have h3 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 (φ' ∘ a2GlobChart.symm) (a2FromZ x₀) := h2.comp _ h1
      exact (contMDiffAt_iff_contDiffAt.mp h3).comp x₀ (contDiff_a2FromZ.of_le (by simp)).contDiffAt
    have h0_tgt : (0 : Euc5) ∈ φ'.target := hφ'0 ▸ φ'.map_source hw_src
    have hψ_at : ContDiffAt ℝ 1 ψ 0 := hψ_c1.contDiffAt (φ'.open_target.mem_nhds h0_tgt)
    have hleft : ψ_inv ∘ ψ =ᶠ[𝓝 (0 : Euc5)] id := by
      filter_upwards [φ'.open_target.mem_nhds h0_tgt] with y hy
      simp only [Function.comp_apply, ψ_inv, ψ, a2FromZ_a2ToZ,
        a2GlobChart.left_inv (by simp [a2GlobChart_source] : φ'.symm y ∈ a2GlobChart.source),
        φ'.right_inv hy, id]
    have hright : ψ ∘ ψ_inv =ᶠ[𝓝 x₀] id := by
      filter_upwards [hVz_open.mem_nhds hx₀_Vz] with z hz
      simp only [Function.comp_apply, ψ, ψ_inv, φ'.left_inv hz.2, a2GlobChart.right_inv hz.1,
        a2ToZ_a2FromZ, id]
    have hψ_fd0 : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 :=
      (hψ_at.differentiableAt one_ne_zero).hasFDerivAt
    have hinv0 : ψ_inv x₀ = 0 := by
      simp [ψ_inv, x₀, a2FromZ_a2ToZ, a2GlobChart.left_inv (by simp [a2GlobChart_source]), hφ'0]
    have hL : (fderiv ℝ ψ_inv x₀).comp (fderiv ℝ ψ 0) = ContinuousLinearMap.id ℝ Euc5 := by
      have hψ_inv_fd0 : HasFDerivAt ψ_inv (fderiv ℝ ψ_inv x₀) (ψ 0) :=
        hψ0.symm ▸ (hψ_inv_c1.differentiableAt one_ne_zero).hasFDerivAt
      have h1 := hψ_inv_fd0.comp (0 : Euc5) hψ_fd0
      rw [← h1.fderiv, hleft.fderiv_eq, fderiv_id]
    have hR : (fderiv ℝ ψ 0).comp (fderiv ℝ ψ_inv x₀) = ContinuousLinearMap.id ℝ Euc5 := by
      have hψ_fd_inv : HasFDerivAt ψ (fderiv ℝ ψ 0) (ψ_inv x₀) :=
        hinv0.symm ▸ hψ_fd0
      have h1 := hψ_fd_inv.comp x₀ (hψ_inv_c1.differentiableAt one_ne_zero).hasFDerivAt
      rw [← h1.fderiv, hright.fderiv_eq, fderiv_id]
    constructor
    · intro u v huv
      have := congrArg (fun z => fderiv ℝ ψ_inv x₀ z) huv
      have hLu := congrArg (fun L : Euc5 →L[ℝ] Euc5 => L u) hL
      have hLv := congrArg (fun L : Euc5 →L[ℝ] Euc5 => L v) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hLu hLv
      exact hLu.symm.trans (this.trans hLv)
    · intro z
      refine ⟨fderiv ℝ ψ_inv x₀ z, ?_⟩
      simpa using congrArg (fun L : Euc5 →L[ℝ] Euc5 => L z) hR
  have hquad_ψ : ∀ y ∈ φ'.target, F_z (ψ y) = F_z x₀ + morseQuad k' 5 y := fun y hy => by
    have hy_g : a2GlobChart (φ'.symm y) ∈ a2GlobChart.target :=
      a2GlobChart.map_source (by simp [a2GlobChart_source])
    have hw_g : a2GlobChart w ∈ a2GlobChart.target :=
      a2GlobChart.map_source (by simp [a2GlobChart_source])
    have h1 := a2LiftFun_comp_globSymm F_z hy_g
    rw [a2GlobChart.left_inv (by simp [a2GlobChart_source])] at h1
    have h2 := a2LiftFun_comp_globSymm F_z hw_g
    rw [a2GlobChart.left_inv (by simp [a2GlobChart_source])] at h2
    simpa only [Function.comp_apply, ψ, x₀, ← h1, ← h2] using hquad' y hy
  -- Step 3: Express `morseQuad k₀ 5 v = Q (A₂ v)` via linear diagonal scaling `A₂`, then apply Sylvester.
  let A₂ : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 (fun i : Fin 5 => v (σ.symm i) / Real.sqrt (|d i| / 2))
        map_add' := fun u v => by ext i; simp [add_div]
        map_smul' := fun r v => by ext i; simp [mul_div_assoc] }
  have hA₂_bij : Function.Bijective A₂ := by
    let A₂_inv : Euc5 → Euc5 := fun u =>
      WithLp.toLp 2 (fun j : Fin 5 => u (σ j) * Real.sqrt (|d (σ j)| / 2))
    have hsq_pos : ∀ i : Fin 5, 0 < Real.sqrt (|d i| / 2) := fun i =>
      Real.sqrt_pos.mpr (half_pos (abs_pos.mpr (hd_ne i)))
    refine Function.bijective_iff_has_inverse.mpr ⟨A₂_inv, fun v => ?_, fun u => ?_⟩
    · ext j
      simp only [A₂, A₂_inv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
      exact div_mul_cancel₀ _ (hsq_pos (σ j)).ne'
    · ext i
      simp only [A₂, A₂_inv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Equiv.apply_symm_apply]
      exact mul_div_cancel_right₀ _ (hsq_pos i).ne'
  have hQ_A₂ : ∀ v : Euc5, morseQuad k₀ 5 v = Q (A₂ v) := fun v => by
    rw [hQ_diag]
    have hperm : ∑ i : Fin 5, d i * (A₂ v i) ^ 2 = ∑ j : Fin 5, d (σ j) * (A₂ v (σ j)) ^ 2 :=
      (Equiv.sum_comp σ (fun i => d i * (A₂ v i) ^ 2)).symm
    rw [hperm, Finset.mul_sum]
    unfold morseQuad
    have hsplit : ∑ j : Fin 5, (1 / 2 : ℝ) * (d (σ j) * (A₂ v (σ j)) ^ 2) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j.1 < k₀),
            (1 / 2 : ℝ) * (d (σ j) * (A₂ v (σ j)) ^ 2)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ j.1 < k₀),
            (1 / 2 : ℝ) * (d (σ j) * (A₂ v (σ j)) ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have hneg_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j.1 < k₀),
        (1 / 2 : ℝ) * (d (σ j) * (A₂ v (σ j)) ^ 2) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j.1 < k₀), v j ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : d (σ j) < 0 := hσ_neg j (Finset.mem_filter.mp hj).2
      have habs : |d (σ j)| = -d (σ j) := abs_of_neg hlt
      have hsq : Real.sqrt (|d (σ j)| / 2) ^ 2 = -d (σ j) / 2 := by
        rw [Real.sq_sqrt (by positivity), habs]
      simp only [A₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply, div_pow, hsq]
      have hne : d (σ j) ≠ 0 := hlt.ne
      field_simp [hne]
    have hpos_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ j.1 < k₀),
        (1 / 2 : ℝ) * (d (σ j) * (A₂ v (σ j)) ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => k₀ ≤ j.1), v j ^ 2 := by
      have hfilt : Finset.univ.filter (fun j : Fin 5 => ¬ j.1 < k₀) =
          Finset.univ.filter (fun j : Fin 5 => k₀ ≤ j.1) := by
        ext j; simp [not_lt]
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hgt : 0 < d (σ j) := hσ_pos j (Finset.mem_filter.mp hj).2
      have habs : |d (σ j)| = d (σ j) := abs_of_pos hgt
      have hsq : Real.sqrt (|d (σ j)| / 2) ^ 2 = d (σ j) / 2 := by
        rw [Real.sq_sqrt (by positivity), habs]
      simp only [A₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply, div_pow, hsq]
      have hne : d (σ j) ≠ 0 := hgt.ne'
      field_simp [hne]
    rw [hneg_sum, hpos_sum]
  have h0_tgt : (0 : Euc5) ∈ φ'.target := hφ'0 ▸ φ'.map_source hw_src
  have hQ_A₁ : ∀ v : Euc5, morseQuad k' 5 v = Q (fderiv ℝ ψ 0 v) := by
    intro v
    have hψ_at : ContDiffAt ℝ 1 ψ 0 := hψ_c1.contDiffAt (φ'.open_target.mem_nhds h0_tgt)
    have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hψ_at.differentiableAt one_ne_zero).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ => ψ (t • v)) (fderiv ℝ ψ 0 v) 0 := by
      have hsmul : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact (by simpa using hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • v)).comp_hasDerivAt 0 hsmul
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (ψ (t • v) - x₀)) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ ψ 0 v)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, hψ0] using hcurve
    have hcoord_lim : ∀ i : Fin 5,
        Tendsto (fun t : ℝ => t⁻¹ * (ψ (t • v) - x₀) i) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ ψ 0 v i)) := fun i => by
      have hfun : (fun t : ℝ => t⁻¹ * (ψ (t • v) - x₀) i) =
          (fun z : Euc5 => z i) ∘ (fun t : ℝ => t⁻¹ • (ψ (t • v) - x₀)) := by
        ext t; simp [PiLp.smul_apply, smul_eq_mul]
      rw [hfun]
      exact ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.tendsto _).comp hslope
    have hw_lim : Tendsto (fun t : ℝ => ψ (t • v) - x₀) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Euc5)) := by
      have hsmul_c : ContinuousAt (fun t : ℝ => t • v) (0 : ℝ) :=
        (continuous_id.smul continuous_const).continuousAt
      have hψ_at' : ContinuousAt ψ ((0 : ℝ) • v) := by simpa using hψ_at.continuousAt
      have hsub : ContinuousAt (fun t : ℝ => ψ (t • v) - x₀) (0 : ℝ) :=
        (hψ_at'.comp (x := (0 : ℝ)) hsmul_c).sub continuousAt_const
      simpa [hψ0] using hsub.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hH_lim : ∀ i j : Fin 5,
        Tendsto (fun t : ℝ => H (ψ (t • v) - x₀) i j) (𝓝[≠] (0 : ℝ)) (𝓝 (H 0 i j)) := fun i j =>
      ((hH_c1 i j).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).tendsto.comp hw_lim
    have hsum_lim : Tendsto
        (fun t : ℝ => ∑ i : Fin 5, ∑ j : Fin 5,
          (t⁻¹ * (ψ (t • v) - x₀) i) * H (ψ (t • v) - x₀) i j * (t⁻¹ * (ψ (t • v) - x₀) j))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Q (fderiv ℝ ψ 0 v))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((hcoord_lim i).mul (hH_lim i j)).mul (hcoord_lim j)
    have hev : (fun _ : ℝ => morseQuad k' 5 v) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => ∑ i : Fin 5, ∑ j : Fin 5,
          (t⁻¹ * (ψ (t • v) - x₀) i) * H (ψ (t • v) - x₀) i j * (t⁻¹ * (ψ (t • v) - x₀) j)) := by
      have htv_U : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t • v ∈ φ'.target := by
        have hcont : ContinuousAt (fun t : ℝ => t • v) 0 :=
          (continuous_id.smul continuous_const).continuousAt
        exact nhdsWithin_le_nhds (hcont.eventually (φ'.open_target.mem_nhds (by simpa using h0_tgt)))
      filter_upwards [self_mem_nhdsWithin, htv_U,
        hw_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht0 htU hwb
      have hmq_scale : morseQuad k' 5 (t • v) = t ^ 2 * morseQuad k' 5 v := by
        unfold morseQuad
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
      have hf0_eq : f₀ (ψ (t • v) - x₀) = morseQuad k' 5 (t • v) := by
        simp only [f₀, add_sub_cancel, hquad_ψ (t • v) htU, add_sub_cancel_left]
      have hrep := hH_rep (ψ (t • v) - x₀) hwb
      rw [hf0_eq, hmq_scale] at hrep
      calc morseQuad k' 5 v
          = t⁻¹ * t⁻¹ * (t ^ 2 * morseQuad k' 5 v) := by
              have htne : t ≠ 0 := ht0
              field_simp [htne]
        _ = t⁻¹ * t⁻¹ * (∑ i : Fin 5, ∑ j : Fin 5,
              (ψ (t • v) - x₀) i * H (ψ (t • v) - x₀) i j * (ψ (t • v) - x₀) j) := by rw [hrep]
        _ = ∑ i : Fin 5, ∑ j : Fin 5,
              (t⁻¹ * (ψ (t • v) - x₀) i) * H (ψ (t • v) - x₀) i j * (t⁻¹ * (ψ (t • v) - x₀) j) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact tendsto_nhds_unique tendsto_const_nhds (hsum_lim.congr' hev.symm)
  -- Sylvester inequality on `Q`
  have hle : ∀ {p q : ℕ} (hp : p ≤ 5) (hq : q ≤ 5)
      (B₁ B₂ : Euc5 →L[ℝ] Euc5), Function.Bijective B₁ → Function.Bijective B₂ →
      (∀ v, morseQuad p 5 v = Q (B₁ v)) → (∀ v, morseQuad q 5 v = Q (B₂ v)) → p ≤ q := by
    intro p q hp hq B₁ B₂ hB1 hB2 hQB1 hQB2
    let Vneg : Submodule ℝ Euc5 :=
      { carrier := {v : Euc5 | ∀ i : Fin 5, p ≤ i.1 → v i = 0}
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun _ _ hv i hi => by simp [hv i hi] }
    let Vpos : Submodule ℝ Euc5 :=
      { carrier := {v : Euc5 | ∀ i : Fin 5, i.1 < q → v i = 0}
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun _ _ hv i hi => by simp [hv i hi] }
    have hVneg_rank : Module.finrank ℝ Vneg = p := by
      let eNeg : (Fin p → ℝ) ≃ₗ[ℝ] Vneg :=
        { toFun := fun c => ⟨WithLp.toLp 2 (fun i : Fin 5 => if h : i.1 < p then c ⟨i.1, h⟩ else 0),
            fun i hi => by simp [not_lt.mpr hi]⟩
          invFun := fun v j => v.1 ⟨j.1, lt_of_lt_of_le j.2 hp⟩
          map_add' := fun a b => by ext i; by_cases h : i.1 < p <;> simp [h]
          map_smul' := fun r a => by ext i; by_cases h : i.1 < p <;> simp [h]
          left_inv := fun c => by ext j; simp [j.2]
          right_inv := fun v => by
            ext i; by_cases h : i.1 < p
            · simp [h]
            · simp [h, v.2 i (not_lt.mp h)] }
      rw [← eNeg.finrank_eq, Module.finrank_fin_fun]
    have hVpos_rank : Module.finrank ℝ Vpos = 5 - q := by
      let ePos : (Fin (5 - q) → ℝ) ≃ₗ[ℝ] Vpos :=
        { toFun := fun c => ⟨WithLp.toLp 2 (fun i : Fin 5 =>
              if h : q ≤ i.1 then c ⟨i.1 - q, by omega⟩ else 0),
            fun i hi => by simp [not_le.mpr hi]⟩
          invFun := fun v j => v.1 ⟨j.1 + q, by omega⟩
          map_add' := fun a b => by ext i; by_cases h : q ≤ i.1 <;> simp [h]
          map_smul' := fun r a => by ext i; by_cases h : q ≤ i.1 <;> simp [h]
          left_inv := fun c => by ext j; simp
          right_inv := fun v => by
            ext i; by_cases h : q ≤ i.1
            · simp [h, Nat.sub_add_cancel h]
            · simp [h, v.2 i (not_le.mp h)] }
      rw [← ePos.finrank_eq, Module.finrank_fin_fun]
    let Wneg : Submodule ℝ Euc5 := Vneg.map B₁.toLinearMap
    let Wpos : Submodule ℝ Euc5 := Vpos.map B₂.toLinearMap
    have hWneg_rank : Module.finrank ℝ Wneg = p := by
      rw [← (Submodule.equivMapOfInjective B₁.toLinearMap hB1.1 Vneg).finrank_eq, hVneg_rank]
    have hWpos_rank : Module.finrank ℝ Wpos = 5 - q := by
      rw [← (Submodule.equivMapOfInjective B₂.toLinearMap hB2.1 Vpos).finrank_eq, hVpos_rank]
    have hinf_bot : Wneg ⊓ Wpos = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rcases hz.1 with ⟨v₁, hv₁, rfl⟩
      rcases hz.2 with ⟨v₂, hv₂, hEq⟩
      have hv₁_neg : Q (B₁ v₁) ≤ 0 := by
        rw [← hQB1 v₁]; unfold morseQuad
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => p ≤ i.1), v₁ i ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hv₁ i (Finset.mem_filter.mp hi).2]; ring
        rw [hzero, add_zero]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hv₂_pos : 0 ≤ Q (B₂ v₂) := by
        rw [← hQB2 v₂]; unfold morseQuad
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < q), v₂ i ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hv₂ i (Finset.mem_filter.mp hi).2]; ring
        rw [hzero, neg_zero, zero_add]
        exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have hQ0 : Q (B₁ v₁) = 0 := le_antisymm hv₁_neg (hEq ▸ hv₂_pos)
      have hv₁_zero : v₁ = 0 := by
        have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < p), v₁ i ^ 2 = 0 := by
          rw [← hQB1 v₁] at hQ0; unfold morseQuad at hQ0
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => p ≤ i.1), v₁ i ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hv₁ i (Finset.mem_filter.mp hi).2]; ring
          linarith
        ext i
        by_cases hi : i.1 < p
        · have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hsq0 : v₁ i ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v₁ j)).mp hsum0 i hmem
          exact sq_eq_zero_iff.mp hsq0
        · exact hv₁ i (not_lt.mp hi)
      rw [hv₁_zero, map_zero]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Wneg Wpos
    rw [hWneg_rank, hWpos_rank, hinf_bot, finrank_bot, add_zero] at hdim
    let Wsup : Submodule ℝ Euc5 := Wneg ⊔ Wpos
    have hle5 : Module.finrank ℝ Wsup ≤ 5 := by
      have h1 := Submodule.finrank_le Wsup
      have h2 : Module.finrank ℝ Euc5 = 5 := by simp [Euc5, Euc]
      omega
    change Module.finrank ℝ Wsup = p + (5 - q) at hdim
    omega
  exact le_antisymm
    (hle hk'_le hk₀_le (fderiv ℝ ψ 0) A₂ hψ_bij hA₂_bij hQ_A₁ hQ_A₂)
    (hle hk₀_le hk'_le A₂ (fderiv ℝ ψ 0) hA₂_bij hψ_bij hQ_A₂ hQ_A₁)

end A2Euc4GlobalChartBridge

/-! ## Section 3: Local Smooth `(1, 2)` Birth Model in `ℝ⁵` (`z = y 4`, `u = y 0`, `w = (y 1, y 2, y 3)`) -/

section A2LocalBirth12

/-- Transverse radial squared norm `y₀² + y₁² + y₂² + y₃²` in `(x, z)` coordinates. -/
def a2Birth12RPerpSq (y : Euc5) : ℝ :=
  y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2

/-- Sheared vertical coordinate `y₄ + y₀² - (y₁² + y₂² + y₃²)`. -/
def a2Birth12XShift (y : Euc5) : ℝ :=
  y 4 + y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)

/-- Explicit `C^∞` local `(1, 2)` birth function in `(x, z)` coordinates. -/
def a2LocalBirth12Fun (ρ δ : ℝ) (y : Euc5) : ℝ :=
  y 4 + birthRadBump ρ (a2Birth12RPerpSq y) * (δ * birthDelta (a2Birth12XShift y / δ))

/-- Index-1 critical point `(0, 0, 0, 0, 3δ/4)` and index-2 critical point `(0, 0, 0, 0, -3δ/4)`. -/
def a2Birth12_p1 (δ : ℝ) : Euc5 := mkEuc5 0 0 0 0 (3 * δ / 4)
def a2Birth12_p2 (δ : ℝ) : Euc5 := mkEuc5 0 0 0 0 (-(3 * δ / 4))

lemma contDiff_a2LocalBirth12Fun (ρ δ : ℝ) : ContDiff ℝ ∞ (a2LocalBirth12Fun ρ δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ a2Birth12RPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hxs : ContDiff ℝ ∞ a2Birth12XShift :=
    ((hc 4).add ((hc 0).pow 2)).sub ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2))
  exact (hc 4).add (((contDiff_birthRadBump ρ).comp hrp).mul
    (contDiff_const.mul (contDiff_birthDelta.comp (hxs.div_const δ))))

lemma a2LocalBirth12Fun_eq_proj4_of_out {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ ^ 2 ≤ a2Birth12RPerpSq y ∨ ρ ^ 2 + 2 * δ ≤ |y 4|) :
    a2LocalBirth12Fun ρ δ y = y 4 := by
  unfold a2LocalBirth12Fun
  rcases hy with hr | h4
  · rw [birthRadBump_zero_of_ge hρ hr, zero_mul, add_zero]
  · by_cases hr : ρ ^ 2 ≤ a2Birth12RPerpSq y
    · rw [birthRadBump_zero_of_ge hρ hr, zero_mul, add_zero]
    · push Not at hr
      have h0 : y 0 ^ 2 < ρ ^ 2 := by
        unfold a2Birth12RPerpSq at hr; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
      have h123 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < ρ ^ 2 := by
        unfold a2Birth12RPerpSq at hr; nlinarith [sq_nonneg (y 0)]
      have hnn0 : 0 ≤ y 0 ^ 2 := sq_nonneg _
      have hnn123 : 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by positivity
      rcases le_or_gt 0 (y 4) with h4pos | h4neg
      · rw [abs_of_nonneg h4pos] at h4
        have hxs_ge : 2 * δ ≤ a2Birth12XShift y := by unfold a2Birth12XShift; linarith
        have hdiv : 2 ≤ a2Birth12XShift y / δ := (le_div_iff₀ hδ).mpr hxs_ge
        rw [birthDelta_zero_of_two_le hdiv, mul_zero, mul_zero, add_zero]
      · rw [abs_of_neg h4neg] at h4
        have hxs_le : a2Birth12XShift y ≤ -δ := by unfold a2Birth12XShift; linarith
        have hdiv : a2Birth12XShift y / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
        rw [birthDelta_zero_of_le_neg_one hdiv, mul_zero, mul_zero, add_zero]

/-- Explicit Euclidean gradient of `a2LocalBirth12Fun ρ δ`. -/
def a2GradLocalBirth12Fun (ρ δ : ℝ) (y : Euc5) : Euc5 :=
  let b := birthRadBump ρ (a2Birth12RPerpSq y)
  let b' := deriv (birthRadBump ρ) (a2Birth12RPerpSq y)
  let d := δ * birthDelta (a2Birth12XShift y / δ)
  let d' := birthDerivShift (a2Birth12XShift y / δ)
  mkEuc5
    (2 * (b' * d + b * d') * y 0)
    (2 * (b' * d - b * d') * y 1)
    (2 * (b' * d - b * d') * y 2)
    (2 * (b' * d - b * d') * y 3)
    (1 + b * d')

lemma contDiff_a2GradLocalBirth12Fun (ρ : ℝ) {δ : ℝ} (_ : 0 < δ) :
    ContDiff ℝ ∞ (a2GradLocalBirth12Fun ρ δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ a2Birth12RPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hxs : ContDiff ℝ ∞ a2Birth12XShift :=
    ((hc 4).add ((hc 0).pow 2)).sub ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2))
  have hb : ContDiff ℝ ∞ (fun y => birthRadBump ρ (a2Birth12RPerpSq y)) :=
    (contDiff_birthRadBump ρ).comp hrp
  have hb' : ContDiff ℝ ∞ (fun y => deriv (birthRadBump ρ) (a2Birth12RPerpSq y)) :=
    (contDiffOn_univ.mp ((contDiff_birthRadBump ρ).contDiffOn.deriv_of_isOpen isOpen_univ (by simp))).comp hrp
  have hd : ContDiff ℝ ∞ (fun y => δ * birthDelta (a2Birth12XShift y / δ)) :=
    contDiff_const.mul (contDiff_birthDelta.comp (hxs.div_const δ))
  have hd' : ContDiff ℝ ∞ (fun y => birthDerivShift (a2Birth12XShift y / δ)) :=
    contDiff_birthDerivShift.comp (hxs.div_const δ)
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul ((hb'.mul hd).add (hb.mul hd'))).mul (hc 0)
  · exact (contDiff_const.mul ((hb'.mul hd).sub (hb.mul hd'))).mul (hc 1)
  · exact (contDiff_const.mul ((hb'.mul hd).sub (hb.mul hd'))).mul (hc 2)
  · exact (contDiff_const.mul ((hb'.mul hd).sub (hb.mul hd'))).mul (hc 3)
  · exact contDiff_const.add (hb.mul hd')

lemma a2GradLocalBirth12Fun_eq_e4_of_out {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ ^ 2 < a2Birth12RPerpSq y ∨ ρ ^ 2 + 2 * δ < |y 4|) :
    a2GradLocalBirth12Fun ρ δ y = mkEuc5 0 0 0 0 1 := by
  have hopen : IsOpen {z : Euc5 | ρ ^ 2 < a2Birth12RPerpSq z ∨ ρ ^ 2 + 2 * δ < |z 4|} := by
    have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    have hrp : Continuous a2Birth12RPerpSq :=
      ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
    exact (isOpen_lt continuous_const hrp).union (isOpen_lt continuous_const (continuous_abs.comp (hc 4)))
  have hfd_eq : HasFDerivAt (a2LocalBirth12Fun ρ δ) (innerSL ℝ (a2GradLocalBirth12Fun ρ δ y)) y := by
    have hp : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) y :=
      fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
    have hsq : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i ^ 2)
        ((2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ)) y := fun i => by
      have h := (hp i).pow 2
      have hle : ((2 : ℕ) • y i ^ (2 - 1)) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) =
          (2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) := by simp [nsmul_eq_mul, pow_one]
      rwa [hle] at h
    have hrp : HasFDerivAt a2Birth12RPerpSq
        ((2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
         (2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ) +
         (2 * y 2) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
         (2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ)) y :=
      (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
    have hxs : HasFDerivAt a2Birth12XShift
        ((EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ) +
         (2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) -
         ((2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ) +
          (2 * y 2) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
          (2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ))) y :=
      ((hp 4).add (hsq 0)).sub (((hsq 1).add (hsq 2)).add (hsq 3))
    have hb_d : HasDerivAt (birthRadBump ρ) (deriv (birthRadBump ρ) (a2Birth12RPerpSq y)) (a2Birth12RPerpSq y) :=
      ((contDiff_birthRadBump ρ).differentiable (by simp) _).hasDerivAt
    have hd_d : HasDerivAt (fun s => δ * birthDelta (s / δ))
        (birthDerivShift (a2Birth12XShift y / δ)) (a2Birth12XShift y) := by
      have h1 : HasDerivAt (fun s : ℝ => s / δ) (1 / δ) (a2Birth12XShift y) := by
        simpa using (hasDerivAt_id' (a2Birth12XShift y)).div_const δ
      have h2 := ((hasDerivAt_birthDelta (a2Birth12XShift y / δ)).comp (a2Birth12XShift y) h1).const_mul δ
      have hval : δ * (birthDerivShift (a2Birth12XShift y / δ) * (1 / δ)) =
          birthDerivShift (a2Birth12XShift y / δ) := by field_simp [hδ.ne']
      rwa [hval] at h2
    refine ((hp 4).add ((hb_d.comp_hasFDerivAt y hrp).mul (hd_d.comp_hasFDerivAt y hxs))).congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, inner_euc5, a2GradLocalBirth12Fun, EuclideanSpace.proj]; ring
  have hev : a2LocalBirth12Fun ρ δ =ᶠ[𝓝 y] fun z => z 4 := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact a2LocalBirth12Fun_eq_proj4_of_out hρ hδ (hz.imp le_of_lt le_of_lt)
  have hfd_p4 : HasFDerivAt (a2LocalBirth12Fun ρ δ) (innerSL ℝ (mkEuc5 0 0 0 0 1)) y := by
    refine ((EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ).hasFDerivAt.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply, inner_euc5, EuclideanSpace.proj]
  have heq_sl : innerSL ℝ (a2GradLocalBirth12Fun ρ δ y) = innerSL ℝ (mkEuc5 0 0 0 0 1) :=
    hfd_eq.unique hfd_p4
  exact (InnerProductSpace.toDual ℝ Euc5).injective heq_sl

lemma hasFDerivAt_a2LocalBirth12Fun (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : Euc5) :
    HasFDerivAt (a2LocalBirth12Fun ρ δ) (innerSL ℝ (a2GradLocalBirth12Fun ρ δ y)) y := by
  have hp : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) y :=
    fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
  have hsq : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i ^ 2)
      ((2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ)) y := fun i => by
    have h := (hp i).pow 2
    have hle : ((2 : ℕ) • y i ^ (2 - 1)) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) =
        (2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) := by simp [nsmul_eq_mul, pow_one]
    rwa [hle] at h
  have hrp : HasFDerivAt a2Birth12RPerpSq
      ((2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
       (2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ) +
       (2 * y 2) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
       (2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ)) y :=
    (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
  have hxs : HasFDerivAt a2Birth12XShift
      ((EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ) +
       (2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) -
       ((2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ) +
        (2 * y 2) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
        (2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ))) y :=
    ((hp 4).add (hsq 0)).sub (((hsq 1).add (hsq 2)).add (hsq 3))
  have hb_d : HasDerivAt (birthRadBump ρ) (deriv (birthRadBump ρ) (a2Birth12RPerpSq y)) (a2Birth12RPerpSq y) :=
    ((contDiff_birthRadBump ρ).differentiable (by simp) _).hasDerivAt
  have hd_d : HasDerivAt (fun s => δ * birthDelta (s / δ))
      (birthDerivShift (a2Birth12XShift y / δ)) (a2Birth12XShift y) := by
    have h1 : HasDerivAt (fun s : ℝ => s / δ) (1 / δ) (a2Birth12XShift y) := by
      simpa using (hasDerivAt_id' (a2Birth12XShift y)).div_const δ
    have h2 := ((hasDerivAt_birthDelta (a2Birth12XShift y / δ)).comp (a2Birth12XShift y) h1).const_mul δ
    have hval : δ * (birthDerivShift (a2Birth12XShift y / δ) * (1 / δ)) =
        birthDerivShift (a2Birth12XShift y / δ) := by field_simp [hδ.ne']
    rwa [hval] at h2
  refine ((hp 4).add ((hb_d.comp_hasFDerivAt y hrp).mul (hd_d.comp_hasFDerivAt y hxs))).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, inner_euc5, a2GradLocalBirth12Fun, EuclideanSpace.proj]; ring

/-- Exact critical point characterization of `a2LocalBirth12Fun ρ δ` whenever `8 * M * δ < ρ ^ 2`. -/
theorem a2LocalBirth12Fun_critical_iff {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (y : Euc5) :
    fderiv ℝ (a2LocalBirth12Fun ρ δ) y = 0 ↔ y = a2Birth12_p1 δ ∨ y = a2Birth12_p2 δ := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [(hasFDerivAt_a2LocalBirth12Fun ρ hδ y).fderiv]
  have hiff : innerSL ℝ (a2GradLocalBirth12Fun ρ δ y) = 0 ↔ a2GradLocalBirth12Fun ρ δ y = 0 := by
    constructor
    · intro h
      have := congrArg (fun L => L (a2GradLocalBirth12Fun ρ δ y)) h
      simp only [innerSL_apply_apply, zero_apply, inner_self_eq_zero] at this
      exact this
    · intro h; rw [h, map_zero]
  rw [hiff]
  constructor
  · intro h0
    have hc : ∀ i : Fin 5, a2GradLocalBirth12Fun ρ δ y i = 0 := fun i => by rw [h0]; rfl
    have h4 : 1 + birthRadBump ρ (a2Birth12RPerpSq y) * birthDerivShift (a2Birth12XShift y / δ) = 0 := hc 4
    have hbd_eq : birthRadBump ρ (a2Birth12RPerpSq y) * birthDerivShift (a2Birth12XShift y / δ) = -1 := by linarith
    have hprod_lt : |deriv (birthRadBump ρ) (a2Birth12RPerpSq y) * (δ * birthDelta (a2Birth12XShift y / δ))| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      have h1 := abs_deriv_birthRadBump_le hρ hM (a2Birth12RPerpSq y)
      have h2' := abs_birthDelta_le_four (a2Birth12XShift y / δ)
      have hmul : |deriv (birthRadBump ρ) (a2Birth12RPerpSq y)| * (δ * |birthDelta (a2Birth12XShift y / δ)|) ≤
          (2 * M / ρ ^ 2) * (δ * 4) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2' hδ.le) (by positivity) (by positivity)
      have hlt : (2 * M / ρ ^ 2) * (δ * 4) < 1 := by
        rw [show (2 * M / ρ ^ 2) * (δ * 4) = (8 * M * δ) / ρ ^ 2 by ring, div_lt_one (by positivity)]
        exact hsmall
      linarith
    have hne_neg : deriv (birthRadBump ρ) (a2Birth12RPerpSq y) * (δ * birthDelta (a2Birth12XShift y / δ)) + (-1) ≠ 0 := by
      have := (abs_lt.mp hprod_lt).2; linarith
    have hne_pos : deriv (birthRadBump ρ) (a2Birth12RPerpSq y) * (δ * birthDelta (a2Birth12XShift y / δ)) - (-1) ≠ 0 := by
      have := (abs_lt.mp hprod_lt).1; linarith
    have hy0 : y 0 = 0 := by
      have h := hc 0; simp only [a2GradLocalBirth12Fun, mkEuc5_zero, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_neg (by linarith)
      · exact hy
    have hy1 : y 1 = 0 := by
      have h := hc 1; simp only [a2GradLocalBirth12Fun, mkEuc5_one, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_pos (by linarith)
      · exact hy
    have hy2 : y 2 = 0 := by
      have h := hc 2; simp only [a2GradLocalBirth12Fun, mkEuc5_two, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_pos (by linarith)
      · exact hy
    have hy3 : y 3 = 0 := by
      have h := hc 3; simp only [a2GradLocalBirth12Fun, mkEuc5_three, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_pos (by linarith)
      · exact hy
    have hrp0 : a2Birth12RPerpSq y = 0 := by simp [a2Birth12RPerpSq, hy0, hy1, hy2, hy3]
    have hxs0 : a2Birth12XShift y = y 4 := by simp [a2Birth12XShift, hy0, hy1, hy2, hy3]
    rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs0] at h4
    rcases (one_add_birthDerivShift_eq_zero_iff (y 4 / δ)).mp h4 with hneg | hpos
    · right
      have hy4 : y 4 = -(3 * δ / 4) := by have := (div_eq_iff hδ.ne').mp hneg; linarith
      exact euc5_ext hy0 hy1 hy2 hy3 hy4
    · left
      have hy4 : y 4 = 3 * δ / 4 := by have := (div_eq_iff hδ.ne').mp hpos; linarith
      exact euc5_ext hy0 hy1 hy2 hy3 hy4
  · rintro (rfl | rfl)
    · apply euc5_ext
      · simp [a2GradLocalBirth12Fun, a2Birth12_p1]
      · simp [a2GradLocalBirth12Fun, a2Birth12_p1]
      · simp [a2GradLocalBirth12Fun, a2Birth12_p1]
      · simp [a2GradLocalBirth12Fun, a2Birth12_p1]
      · simp only [a2GradLocalBirth12Fun, a2Birth12_p1, mkEuc5_four]
        have hrp0 : a2Birth12RPerpSq (mkEuc5 0 0 0 0 (3 * δ / 4)) = 0 := by simp [a2Birth12RPerpSq]
        have hxs : a2Birth12XShift (mkEuc5 0 0 0 0 (3 * δ / 4)) / δ = 3 / 4 := by
          simp only [a2Birth12XShift, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          field_simp [hδ.ne']; ring
        rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]
        exact (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
    · apply euc5_ext
      · simp [a2GradLocalBirth12Fun, a2Birth12_p2]
      · simp [a2GradLocalBirth12Fun, a2Birth12_p2]
      · simp [a2GradLocalBirth12Fun, a2Birth12_p2]
      · simp [a2GradLocalBirth12Fun, a2Birth12_p2]
      · simp only [a2GradLocalBirth12Fun, a2Birth12_p2, mkEuc5_four]
        have hrp0 : a2Birth12RPerpSq (mkEuc5 0 0 0 0 (-(3 * δ / 4))) = 0 := by simp [a2Birth12RPerpSq]
        have hxs : a2Birth12XShift (mkEuc5 0 0 0 0 (-(3 * δ / 4))) / δ = -(3 / 4) := by
          simp only [a2Birth12XShift, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          field_simp [hδ.ne']; ring
        rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]
        exact (one_add_birthDerivShift_eq_zero_iff (-(3 / 4))).mpr (Or.inl rfl)

/-- Exact diagonal Hessian derivative of `a2GradLocalBirth12Fun` at `p₁` (`diag(-2, 2, 2, 2, 8/δ)`)
and `p₂` (`diag(-2, 2, 2, 2, -8/δ)`). -/
lemma hasFDerivAt_a2GradLocalBirth12Fun_crit {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {s : ℝ} (hs : s = 3 / 4 ∨ s = -(3 / 4)) :
    let p : Euc5 := mkEuc5 0 0 0 0 (s * δ)
    let c4 : ℝ := if s = 3 / 4 then 8 / δ else -(8 / δ)
    let L : Euc5 →L[ℝ] Euc5 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => mkEuc5 (-2 * v 0) (2 * v 1) (2 * v 2) (2 * v 3) (c4 * v 4)
          map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
          map_smul' := fun r v => by apply euc5_ext <;> simp <;> ring }
    HasFDerivAt (a2GradLocalBirth12Fun ρ δ) L p := by
  intro p c4 L
  have hrp_p : a2Birth12RPerpSq p = 0 := by simp [a2Birth12RPerpSq, p]
  have hxs_p : a2Birth12XShift p / δ = s := by
    simp only [a2Birth12XShift, p, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    field_simp [hδ.ne']; ring
  have hopen : IsOpen {z : Euc5 | a2Birth12RPerpSq z < ρ ^ 2 / 2} :=
    isOpen_lt (by
      have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i =>
        (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
      exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)) continuous_const
  have hp_in : p ∈ {z : Euc5 | a2Birth12RPerpSq z < ρ ^ 2 / 2} := by
    change a2Birth12RPerpSq p < ρ ^ 2 / 2; rw [hrp_p]; positivity
  have hev : a2GradLocalBirth12Fun ρ δ =ᶠ[𝓝 p] fun z =>
      let d' := birthDerivShift (a2Birth12XShift z / δ)
      mkEuc5 (2 * d' * z 0) (-2 * d' * z 1) (-2 * d' * z 2) (-2 * d' * z 3) (1 + d') := by
    filter_upwards [hopen.mem_nhds hp_in] with z hz
    have hb1 : birthRadBump ρ (a2Birth12RPerpSq z) = 1 := birthRadBump_one_of_le hρ (le_of_lt hz)
    have hb'0 : deriv (birthRadBump ρ) (a2Birth12RPerpSq z) = 0 := by
      have hev_b : birthRadBump ρ =ᶠ[𝓝 (a2Birth12RPerpSq z)] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hz) fun t ht =>
          birthRadBump_one_of_le hρ (le_of_lt ht)
      rw [hev_b.deriv_eq, deriv_const]
    apply euc5_ext <;> simp [a2GradLocalBirth12Fun, hb1, hb'0] <;> ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hd'_p : birthDerivShift (a2Birth12XShift p / δ) = -1 := by
    rw [hxs_p]
    have h := (one_add_birthDerivShift_eq_zero_iff s).mpr (hs.symm)
    linarith
  have hd'_deriv : HasDerivAt birthDerivShift (c4 * δ) s := by
    rcases hs with rfl | rfl
    · simp only [c4, ↓reduceIte]
      rw [div_mul_cancel₀ 8 hδ.ne']; exact hasDerivAt_birthDerivShift_pos
    · have hne : (-(3 / 4 : ℝ)) ≠ 3 / 4 := by norm_num
      simp only [c4, hne, ↓reduceIte]
      have : (-(8 / δ)) * δ = -8 := by field_simp [hδ.ne']
      rw [this]; exact hasDerivAt_birthDerivShift_neg
  have hp_proj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
  have hxs_f : HasFDerivAt (fun z : Euc5 => a2Birth12XShift z / δ) ((1 / δ) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) p := by
    have hsq0 : ∀ i : Fin 5, i ≠ 4 → HasFDerivAt (fun z : Euc5 => z i ^ 2) 0 p := fun i hi => by
      have h := (hp_proj i).pow 2
      have hpi : p i = 0 := by fin_cases i <;> simp [p] at hi ⊢
      refine h.congr_fderiv ?_; ext v; simp [hpi]
    have h1 : HasFDerivAt a2Birth12XShift (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ) p := by
      have hraw := ((hp_proj 4).add (hsq0 0 (by decide))).sub
        (((hsq0 1 (by decide)).add (hsq0 2 (by decide))).add (hsq0 3 (by decide)))
      exact hraw.congr_fderiv (by simp)
    have hmul : HasFDerivAt (fun z : Euc5 => a2Birth12XShift z * δ⁻¹) (δ⁻¹ • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) p := by
      refine (h1.mul_const δ⁻¹).congr_fderiv ?_; ext v; simp
    have hfun : (fun z : Euc5 => a2Birth12XShift z / δ) = fun z => a2Birth12XShift z * δ⁻¹ := by
      ext z; rw [div_eq_mul_inv]
    rw [hfun]
    refine hmul.congr_fderiv ?_; ext v; simp [div_eq_inv_mul]
  have hd'_f : HasFDerivAt (fun z : Euc5 => birthDerivShift (a2Birth12XShift z / δ))
      (c4 • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) p := by
    have h1 : HasDerivAt birthDerivShift (c4 * δ) (a2Birth12XShift p / δ) := by rwa [hxs_p]
    refine (h1.comp_hasFDerivAt p hxs_f).congr_fderiv ?_
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hδ.ne']
  have hc0 : HasFDerivAt (fun z : Euc5 => 2 * birthDerivShift (a2Birth12XShift z / δ) * z 0)
      ((-2 : ℝ) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ)) p := by
    refine ((hd'_f.const_mul 2).mul (hp_proj 0)).congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc1 : HasFDerivAt (fun z : Euc5 => -2 * birthDerivShift (a2Birth12XShift z / δ) * z 1)
      ((2 : ℝ) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ)) p := by
    refine ((hd'_f.const_mul (-2)).mul (hp_proj 1)).congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc2 : HasFDerivAt (fun z : Euc5 => -2 * birthDerivShift (a2Birth12XShift z / δ) * z 2)
      ((2 : ℝ) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ)) p := by
    refine ((hd'_f.const_mul (-2)).mul (hp_proj 2)).congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc3 : HasFDerivAt (fun z : Euc5 => -2 * birthDerivShift (a2Birth12XShift z / δ) * z 3)
      ((2 : ℝ) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ)) p := by
    refine ((hd'_f.const_mul (-2)).mul (hp_proj 3)).congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc4 : HasFDerivAt (fun z : Euc5 => 1 + birthDerivShift (a2Birth12XShift z / δ))
      (c4 • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) p := by
    refine ((hasFDerivAt_const (1 : ℝ) p).add hd'_f).congr_fderiv ?_; simp
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  let Lpi : Euc5 →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi
      ![(-2 : ℝ) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ),
        c4 • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)]
  have hpi : HasFDerivAt (fun z : Euc5 =>
      ![2 * birthDerivShift (a2Birth12XShift z / δ) * z 0,
        -2 * birthDerivShift (a2Birth12XShift z / δ) * z 1,
        -2 * birthDerivShift (a2Birth12XShift z / δ) * z 2,
        -2 * birthDerivShift (a2Birth12XShift z / δ) * z 3,
        1 + birthDerivShift (a2Birth12XShift z / δ)]) Lpi p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hcomp := toEuc.hasFDerivAt.comp p hpi
  have hL_eq : (toEuc : (Fin 5 → ℝ) →L[ℝ] Euc5).comp Lpi = L := by
    ext v i; fin_cases i <;> simp [L, Lpi, toEuc, EuclideanSpace.proj]
  rwa [hL_eq] at hcomp

/-- Height gap `c₀(δ) = a2LocalBirth12Fun ρ δ p₂ - a2LocalBirth12Fun ρ δ p₁` lies in `[δ, (3/2) δ]`. -/
lemma a2LocalBirth12Fun_gap_bounds {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    δ ≤ a2LocalBirth12Fun ρ δ (a2Birth12_p2 δ) - a2LocalBirth12Fun ρ δ (a2Birth12_p1 δ) ∧
    a2LocalBirth12Fun ρ δ (a2Birth12_p2 δ) - a2LocalBirth12Fun ρ δ (a2Birth12_p1 δ) ≤ (3 / 2 : ℝ) * δ := by
  have hp1 : a2LocalBirth12Fun ρ δ (a2Birth12_p1 δ) = 3 * δ / 4 + δ * birthDelta (3 / 4) := by
    unfold a2LocalBirth12Fun a2Birth12_p1
    have hrp : a2Birth12RPerpSq (mkEuc5 0 0 0 0 (3 * δ / 4)) = 0 := by simp [a2Birth12RPerpSq]
    have hxs : a2Birth12XShift (mkEuc5 0 0 0 0 (3 * δ / 4)) / δ = 3 / 4 := by
      simp [a2Birth12XShift]; field_simp [hδ.ne']
    rw [hrp, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]; rfl
  have hp2 : a2LocalBirth12Fun ρ δ (a2Birth12_p2 δ) = -(3 * δ / 4) + δ * birthDelta (-(3 / 4)) := by
    unfold a2LocalBirth12Fun a2Birth12_p2
    have hrp : a2Birth12RPerpSq (mkEuc5 0 0 0 0 (-(3 * δ / 4))) = 0 := by simp [a2Birth12RPerpSq]
    have hxs : a2Birth12XShift (mkEuc5 0 0 0 0 (-(3 * δ / 4))) / δ = -(3 / 4) := by
      simp [a2Birth12XShift]; field_simp [hδ.ne']
    rw [hrp, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]; rfl
  rw [hp1, hp2]
  have hint : ∀ a b : ℝ, IntervalIntegrable birthDerivShift volume a b := fun a b =>
    contDiff_birthDerivShift.continuous.intervalIntegrable a b
  have hint_neg : ∀ a b : ℝ, IntervalIntegrable (fun t => -birthDerivShift t) volume a b := fun a b =>
    (contDiff_birthDerivShift.continuous.neg).intervalIntegrable a b
  have hdiff_int : birthDelta (-(3 / 4)) - birthDelta (3 / 4) =
      ∫ t in (-(3 / 4) : ℝ)..(3 / 4), (-birthDerivShift t) := by
    unfold birthDelta
    have hadd : (∫ t in (-1 : ℝ)..(-(3 / 4)), birthDerivShift t) +
        (∫ t in (-(3 / 4) : ℝ)..(3 / 4), birthDerivShift t) =
        ∫ t in (-1 : ℝ)..(3 / 4), birthDerivShift t :=
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
    rw [intervalIntegral.integral_neg]; linarith
  have hdiff_eq : (-(3 * δ / 4) + δ * birthDelta (-(3 / 4))) - (3 * δ / 4 + δ * birthDelta (3 / 4)) =
      δ * ((∫ t in (-(3 / 4) : ℝ)..(3 / 4), (-birthDerivShift t)) - 3 / 2) := by
    rw [← hdiff_int]; ring
  rw [hdiff_eq]
  have hbd_on : ∀ t ∈ Set.Icc (-(3 / 4) : ℝ) (3 / 4),
      1 ≤ -birthDerivShift t ∧ -birthDerivShift t ≤ 2 := fun t ht => by
    rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero]
    have hge_half : (1 / 2 : ℝ) ≤ birthBumpIn t := by
      rcases le_total t (-(1 / 2 : ℝ)) with hle | hge
      · rw [birthBumpIn_eq_left (by linarith)]
        have h1 : (1 / 2 : ℝ) ≤ 2 * (1 + t) := by linarith [ht.1]
        have h2 := Real.smoothTransition.monotone h1
        rwa [smoothTransition_half] at h2
      · rcases le_total t (1 / 2 : ℝ) with hmid | hhi
        · rw [birthBumpIn_one_of_mem_Icc ⟨hge, hmid⟩]; norm_num
        · rw [birthBumpIn_eq_right hge]
          have h1 : (1 / 2 : ℝ) ≤ 2 * (1 - t) := by linarith [ht.2]
          have h2 := Real.smoothTransition.monotone h1
          rwa [smoothTransition_half] at h2
    exact ⟨by linarith, by linarith [birthBumpIn_le_one t]⟩
  have hmid_val : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), (-birthDerivShift t) = 2 := by
    have heq : EqOn (fun t => -birthDerivShift t) (fun _ => (2 : ℝ)) (uIcc (-(1 / 2) : ℝ) (1 / 2)) := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      change -birthDerivShift t = 2
      rw [birthDerivShift, birthBumpOut_zero_of_le_one (by linarith [ht.2]), mul_zero, add_zero,
        birthBumpIn_one_of_mem_Icc ht]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  have hlo_int : (5 / 2 : ℝ) ≤ ∫ t in (-(3 / 4) : ℝ)..(3 / 4), (-birthDerivShift t) := by
    have h1 : (∫ t in (-(3 / 4) : ℝ)..(-(1 / 2)), (-birthDerivShift t)) +
        (∫ t in (-(1 / 2) : ℝ)..(1 / 2), (-birthDerivShift t)) +
        (∫ t in (1 / 2 : ℝ)..(3 / 4), (-birthDerivShift t)) =
        ∫ t in (-(3 / 4) : ℝ)..(3 / 4), (-birthDerivShift t) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hint_neg (-(3 / 4)) (-(1 / 2))) (hint_neg (-(1 / 2)) (1 / 2))
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (hint_neg (-(3 / 4)) (1 / 2)) (hint_neg (1 / 2) (3 / 4))
      linarith
    have hL : (1 / 4 : ℝ) ≤ ∫ t in (-(3 / 4) : ℝ)..(-(1 / 2)), (-birthDerivShift t) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-(3 / 4) : ℝ) ≤ -(1 / 2))
        ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) (hint_neg _ _)
        (fun t ht => (hbd_on t ⟨ht.1, by linarith [ht.2]⟩).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    have hR : (1 / 4 : ℝ) ≤ ∫ t in (1 / 2 : ℝ)..(3 / 4), (-birthDerivShift t) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) (hint_neg _ _)
        (fun t ht => (hbd_on t ⟨by linarith [ht.1], ht.2⟩).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    linarith
  have hhi_int : ∫ t in (-(3 / 4) : ℝ)..(3 / 4), (-birthDerivShift t) ≤ 3 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-(3 / 4) : ℝ) ≤ 3 / 4)
      (hint_neg _ _) ((continuous_const (y := (2 : ℝ))).intervalIntegrable _ _)
      (fun t ht => (hbd_on t ht).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact separated flow vector field `X_loc` inside the inner ball `a2Birth12RPerpSq y ≤ ρ² / 2`:
`(-2 y 0, 2 y 1, 2 y 2, 2 y 3, (1 + birthDerivShift (σ/δ)) + 4 * r_⊥²)`. -/
def a2Birth12LocVF (δ : ℝ) (y : Euc5) : Euc5 :=
  mkEuc5
    (-2 * y 0)
    (2 * y 1)
    (2 * y 2)
    (2 * y 3)
    ((1 + birthDerivShift (a2Birth12XShift y / δ)) + 4 * a2Birth12RPerpSq y)

lemma contDiff_a2Birth12LocVF (δ : ℝ) : ContDiff ℝ ∞ (a2Birth12LocVF δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ a2Birth12RPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hxs : ContDiff ℝ ∞ a2Birth12XShift :=
    ((hc 4).add ((hc 0).pow 2)).sub ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2))
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 1)
  · exact contDiff_const.mul (hc 2)
  · exact contDiff_const.mul (hc 3)
  · exact (contDiff_const.add (contDiff_birthDerivShift.comp (hxs.div_const δ))).add
      (contDiff_const.mul hrp)

/-- Exact Lyapunov identity on `a2Birth12RPerpSq y < ρ² / 2`:
`⟪grad F, X_loc⟫ = (1 + birthDerivShift (σ/δ))² + 4 * r_⊥² ≥ 0`. -/
lemma a2Birth12LocVF_inner_grad {ρ δ : ℝ} (hρ : 0 < ρ) {y : Euc5}
    (hy : a2Birth12RPerpSq y < ρ ^ 2 / 2) :
    ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12LocVF δ y⟫ =
      (1 + birthDerivShift (a2Birth12XShift y / δ)) ^ 2 + 4 * a2Birth12RPerpSq y := by
  have hb1 : birthRadBump ρ (a2Birth12RPerpSq y) = 1 := birthRadBump_one_of_le hρ hy.le
  have hb'0 : deriv (birthRadBump ρ) (a2Birth12RPerpSq y) = 0 := by
    have hev : birthRadBump ρ =ᶠ[𝓝 (a2Birth12RPerpSq y)] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hy) fun t ht =>
        birthRadBump_one_of_le hρ ht.le
    rw [hev.deriv_eq, deriv_const]
  unfold a2GradLocalBirth12Fun a2Birth12LocVF
  rw [hb1, hb'0, inner_euc5]
  simp only [a2Birth12RPerpSq, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
  ring

/-- Inner radial cutoff equal to `1` on `[0, ρ²/4]` and `0` on `[ρ²/2, ∞)`. -/
def a2Birth12InnerBump (ρ s : ℝ) : ℝ :=
  Real.smoothTransition ((ρ ^ 2 / 2 - s) / (ρ ^ 2 / 4))

lemma contDiff_a2Birth12InnerBump (ρ : ℝ) : ContDiff ℝ ∞ (a2Birth12InnerBump ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma a2Birth12InnerBump_mem_Icc (ρ s : ℝ) : a2Birth12InnerBump ρ s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma a2Birth12InnerBump_one_of_le {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ≤ ρ ^ 2 / 4) :
    a2Birth12InnerBump ρ s = 1 := by
  unfold a2Birth12InnerBump
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]; linarith

lemma a2Birth12InnerBump_zero_of_ge {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ^ 2 / 2 ≤ s) :
    a2Birth12InnerBump ρ s = 0 := by
  unfold a2Birth12InnerBump
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Simpler clean vertical bump equal to `1` on `|z| ≤ R` and `0` on `|z| ≥ 2 R`. -/
def a2VertBump (R z : ℝ) : ℝ :=
  Real.smoothTransition ((4 * R ^ 2 - z ^ 2) / (3 * R ^ 2))

lemma contDiff_a2VertBump (R : ℝ) : ContDiff ℝ ∞ (a2VertBump R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

lemma a2VertBump_mem_Icc (R z : ℝ) : a2VertBump R z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma a2VertBump_one_of_abs_le {R z : ℝ} (hR : 0 < R) (hz : |z| ≤ R) : a2VertBump R z = 1 := by
  unfold a2VertBump
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  have : z ^ 2 ≤ R ^ 2 := by have := abs_le.mp hz; nlinarith
  linarith

lemma a2VertBump_zero_of_abs_ge {R z : ℝ} (hR : 0 < R) (hz : 2 * R ≤ |z|) : a2VertBump R z = 0 := by
  unfold a2VertBump
  apply Real.smoothTransition.zero_of_nonpos
  have : 4 * R ^ 2 ≤ z ^ 2 := by have := le_abs.mp hz; rcases this with h | h <;> nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Clean blended smooth vector field for the local `(1, 2)` birth:
- equals `a2Birth12LocVF δ y` whenever `a2Birth12RPerpSq y ≤ ρ² / 4` and `|y 4| ≤ ρ² + 2 δ`,
- equals `mkEuc5 0 0 0 0 6` whenever `ρ² < a2Birth12RPerpSq y` or `2 * (ρ² + 2 δ) < |y 4|`,
- satisfies `⟪grad F, V⟫ ≥ 0`, with strict positivity everywhere away from `{p₁, p₂}`! -/
def a2Birth12BlendedVF (ρ δ : ℝ) (y : Euc5) : Euc5 :=
  let η : ℝ := a2Birth12InnerBump ρ (a2Birth12RPerpSq y) * a2VertBump (ρ ^ 2 + 2 * δ) (y 4)
  (1 - η) • ((6 : ℝ) • a2GradLocalBirth12Fun ρ δ y) + η • a2Birth12LocVF δ y

lemma contDiff_a2Birth12BlendedVF (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (a2Birth12BlendedVF ρ δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ a2Birth12RPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hη : ContDiff ℝ ∞ (fun y : Euc5 =>
      a2Birth12InnerBump ρ (a2Birth12RPerpSq y) * a2VertBump (ρ ^ 2 + 2 * δ) (y 4)) :=
    ((contDiff_a2Birth12InnerBump ρ).comp hrp).mul ((contDiff_a2VertBump _).comp (hc 4))
  have h1 : ContDiff ℝ ∞ (fun y : Euc5 => (1 - a2Birth12InnerBump ρ (a2Birth12RPerpSq y) *
      a2VertBump (ρ ^ 2 + 2 * δ) (y 4)) • ((6 : ℝ) • a2GradLocalBirth12Fun ρ δ y)) :=
    (contDiff_const.sub hη).smul ((contDiff_a2GradLocalBirth12Fun ρ hδ).const_smul (6 : ℝ))
  have h2 : ContDiff ℝ ∞ (fun y : Euc5 => (a2Birth12InnerBump ρ (a2Birth12RPerpSq y) *
      a2VertBump (ρ ^ 2 + 2 * δ) (y 4)) • a2Birth12LocVF δ y) :=
    hη.smul (contDiff_a2Birth12LocVF δ)
  exact h1.add h2

lemma a2Birth12BlendedVF_eq_loc {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hr : a2Birth12RPerpSq y ≤ ρ ^ 2 / 4) (hz : |y 4| ≤ ρ ^ 2 + 2 * δ) :
    a2Birth12BlendedVF ρ δ y = a2Birth12LocVF δ y := by
  unfold a2Birth12BlendedVF
  dsimp only
  rw [a2Birth12InnerBump_one_of_le hρ hr, a2VertBump_one_of_abs_le (by positivity) hz,
    mul_one, sub_self, zero_smul, one_smul, zero_add]

lemma a2Birth12BlendedVF_eq_six_e4_of_out {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ ^ 2 < a2Birth12RPerpSq y ∨ 2 * (ρ ^ 2 + 2 * δ) < |y 4|) :
    a2Birth12BlendedVF ρ δ y = mkEuc5 0 0 0 0 6 := by
  have hη0 : a2Birth12InnerBump ρ (a2Birth12RPerpSq y) * a2VertBump (ρ ^ 2 + 2 * δ) (y 4) = 0 := by
    rcases hy with hr | hz
    · rw [a2Birth12InnerBump_zero_of_ge hρ (by nlinarith [sq_pos_of_pos hρ]), zero_mul]
    · rw [a2VertBump_zero_of_abs_ge (by positivity) hz.le, mul_zero]
  have hg : a2GradLocalBirth12Fun ρ δ y = mkEuc5 0 0 0 0 1 := by
    apply a2GradLocalBirth12Fun_eq_e4_of_out hρ hδ
    rcases hy with hr | hz
    · exact Or.inl hr
    · exact Or.inr (by linarith [show 0 < ρ ^ 2 + 2 * δ by positivity])
  unfold a2Birth12BlendedVF
  dsimp only
  rw [hη0, sub_zero, one_smul, zero_smul, add_zero, hg]
  apply euc5_ext <;> simp

lemma a2Birth12BlendedVF_inner_nonneg {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M) (hsmall : 8 * M * δ < ρ ^ 2) (y : Euc5) :
    0 ≤ ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12BlendedVF ρ δ y⟫ ∧
    (0 < ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12BlendedVF ρ δ y⟫ ↔
      y ≠ a2Birth12_p1 δ ∧ y ≠ a2Birth12_p2 δ) := by
  set η : ℝ := a2Birth12InnerBump ρ (a2Birth12RPerpSq y) * a2VertBump (ρ ^ 2 + 2 * δ) (y 4)
  have hη0 : 0 ≤ η := mul_nonneg (a2Birth12InnerBump_mem_Icc _ _).1 (a2VertBump_mem_Icc _ _).1
  have hη1 : η ≤ 1 := by
    have h1 := a2Birth12InnerBump_mem_Icc ρ (a2Birth12RPerpSq y)
    have h2 := a2VertBump_mem_Icc (ρ ^ 2 + 2 * δ) (y 4)
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hexp : ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12BlendedVF ρ δ y⟫ =
      (1 - η) * (6 * ‖a2GradLocalBirth12Fun ρ δ y‖ ^ 2) +
      η * ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12LocVF δ y⟫ := by
    unfold a2Birth12BlendedVF
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hloc_nn : η = 0 ∨ a2Birth12RPerpSq y < ρ ^ 2 / 2 := by
    by_cases hr : a2Birth12RPerpSq y < ρ ^ 2 / 2
    · exact Or.inr hr
    · left; push Not at hr; simp [η, a2Birth12InnerBump_zero_of_ge hρ hr]
  have hterm2_nn : 0 ≤ η * ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12LocVF δ y⟫ := by
    rcases hloc_nn with h0 | hr
    · rw [h0, zero_mul]
    · rw [a2Birth12LocVF_inner_grad hρ hr]
      have hrp_nn : 0 ≤ a2Birth12RPerpSq y := by unfold a2Birth12RPerpSq; positivity
      exact mul_nonneg hη0 (by positivity)
  have hnn : 0 ≤ ⟪a2GradLocalBirth12Fun ρ δ y, a2Birth12BlendedVF ρ δ y⟫ := by
    rw [hexp]
    exact add_nonneg (mul_nonneg (by linarith) (by positivity)) hterm2_nn
  refine ⟨hnn, ⟨fun hpos => ?_, fun hne => ?_⟩⟩
  · constructor <;> intro heq <;> subst heq
    · have h0 : fderiv ℝ (a2LocalBirth12Fun ρ δ) (a2Birth12_p1 δ) = 0 :=
        (a2LocalBirth12Fun_critical_iff hρ hδ hM hsmall _).mpr (Or.inl rfl)
      rw [(hasFDerivAt_a2LocalBirth12Fun ρ hδ _).fderiv] at h0
      have hg0 : a2GradLocalBirth12Fun ρ δ (a2Birth12_p1 δ) = 0 :=
        (InnerProductSpace.toDual ℝ Euc5).injective (by rw [map_zero]; exact h0)
      rw [hg0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
    · have h0 : fderiv ℝ (a2LocalBirth12Fun ρ δ) (a2Birth12_p2 δ) = 0 :=
        (a2LocalBirth12Fun_critical_iff hρ hδ hM hsmall _).mpr (Or.inr rfl)
      rw [(hasFDerivAt_a2LocalBirth12Fun ρ hδ _).fderiv] at h0
      have hg0 : a2GradLocalBirth12Fun ρ δ (a2Birth12_p2 δ) = 0 :=
        (InnerProductSpace.toDual ℝ Euc5).injective (by rw [map_zero]; exact h0)
      rw [hg0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  · have hg_ne : a2GradLocalBirth12Fun ρ δ y ≠ 0 := by
      intro hg0
      have hfd0 : fderiv ℝ (a2LocalBirth12Fun ρ δ) y = 0 := by
        rw [(hasFDerivAt_a2LocalBirth12Fun ρ hδ y).fderiv, hg0, map_zero]
      rcases (a2LocalBirth12Fun_critical_iff hρ hδ hM hsmall y).mp hfd0 with h1 | h2
      · exact hne.1 h1
      · exact hne.2 h2
    rw [hexp]
    rcases lt_or_eq_of_le hη1 with hη_lt | hη_eq
    · have h1 : 0 < (1 - η) * (6 * ‖a2GradLocalBirth12Fun ρ δ y‖ ^ 2) :=
        mul_pos (by linarith) (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hg_ne)))
      linarith
    · rcases hloc_nn with h0 | hr
      · linarith
      · rw [hη_eq, sub_self, zero_mul, zero_add, one_mul, a2Birth12LocVF_inner_grad hρ hr]
        by_contra hle
        push Not at hle
        have hrp_nn : 0 ≤ a2Birth12RPerpSq y := by unfold a2Birth12RPerpSq; positivity
        have hsq0 : (1 + birthDerivShift (a2Birth12XShift y / δ)) ^ 2 = 0 := by nlinarith
        have hrp0 : a2Birth12RPerpSq y = 0 := by nlinarith
        have hy0 : y 0 = 0 := by unfold a2Birth12RPerpSq at hrp0; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
        have hy1 : y 1 = 0 := by unfold a2Birth12RPerpSq at hrp0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 2), sq_nonneg (y 3)]
        have hy2 : y 2 = 0 := by unfold a2Birth12RPerpSq at hrp0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3)]
        have hy3 : y 3 = 0 := by unfold a2Birth12RPerpSq at hrp0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
        have hxs0 : a2Birth12XShift y = y 4 := by simp [a2Birth12XShift, hy0, hy1, hy2, hy3]
        have hd0 : 1 + birthDerivShift (y 4 / δ) = 0 := by rw [← hxs0]; exact sq_eq_zero_iff.mp hsq0
        rcases (one_add_birthDerivShift_eq_zero_iff (y 4 / δ)).mp hd0 with hneg | hpos
        · exact hne.2 (euc5_ext hy0 hy1 hy2 hy3 (by
            simp only [a2Birth12_p2, mkEuc5_four]; have := (div_eq_iff hδ.ne').mp hneg; linarith))
        · exact hne.1 (euc5_ext hy0 hy1 hy2 hy3 (by
            simp only [a2Birth12_p1, mkEuc5_four]; have := (div_eq_iff hδ.ne').mp hpos; linarith))

end A2LocalBirth12

/-! ## Section 4: Explicit Strictly Increasing Height Reparametrization `a2HeightReparam` -/

section A2HeightReparam

/-- Smooth bump supported in `(a, b)`, `≥ 0`, and equal to `1` on `[a + (b-a)/3, b - (b-a)/3]`. -/
def a2IntervalBump (a b s : ℝ) : ℝ :=
  Real.smoothTransition (3 * (s - a) / (b - a)) * Real.smoothTransition (3 * (b - s) / (b - a))

lemma contDiff_a2IntervalBump (a b : ℝ) : ContDiff ℝ ∞ (a2IntervalBump a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _))

lemma a2IntervalBump_nonneg (a b s : ℝ) : 0 ≤ a2IntervalBump a b s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma a2IntervalBump_zero_of_le {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : a2IntervalBump a b s = 0 := by
  unfold a2IntervalBump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

lemma a2IntervalBump_zero_of_ge {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : a2IntervalBump a b s = 0 := by
  unfold a2IntervalBump
  rw [Real.smoothTransition.zero_of_nonpos (x := 3 * (b - s) / (b - a))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma a2IntervalBump_integral_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ s in a..b, a2IntervalBump a b s := by
  have hint : ∀ u v, IntervalIntegrable (a2IntervalBump a b) volume u v := fun u v =>
    (contDiff_a2IntervalBump a b).continuous.intervalIntegrable u v
  let m1 := a + (b - a) / 3
  let m2 := b - (b - a) / 3
  have hsplit : ∫ s in a..b, a2IntervalBump a b s =
      (∫ s in a..m1, a2IntervalBump a b s) +
      (∫ s in m1..m2, a2IntervalBump a b s) +
      (∫ s in m2..b, a2IntervalBump a b s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint a m1) (hint m1 m2),
      intervalIntegral.integral_add_adjacent_intervals (hint a m2) (hint m2 b)]
  have h1 : 0 ≤ ∫ s in a..m1, a2IntervalBump a b s :=
    intervalIntegral.integral_nonneg (by dsimp [m1]; linarith) fun s _ => a2IntervalBump_nonneg a b s
  have h3 : 0 ≤ ∫ s in m2..b, a2IntervalBump a b s :=
    intervalIntegral.integral_nonneg (by dsimp [m2]; linarith) fun s _ => a2IntervalBump_nonneg a b s
  have hmid : ∫ s in m1..m2, a2IntervalBump a b s = (b - a) / 3 := by
    have heq : EqOn (a2IntervalBump a b) (fun _ => (1 : ℝ)) (uIcc m1 m2) := fun s hs => by
      rw [Set.uIcc_of_le (by dsimp [m1, m2]; linarith)] at hs
      unfold a2IntervalBump
      rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; dsimp [m1] at hs; linarith [hs.1]),
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; dsimp [m2] at hs; linarith [hs.2]),
        mul_one]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [m1, m2]; ring
  linarith

/-- Smooth base positive derivative profile `w_base ε s` for `0 < ε ≤ 1 / 400`, with:
- `w_base ε s = 1` for `s ≤ 0` and `s ≥ 5`,
- `w_base ε s = 1 / (5 * ε)` for `s ∈ [1 - (4/5)*ε, 1]`,
- `w_base ε s = 1` for `s ∈ [1 + 3*ε, 1 + 5*ε]`,
- `1 / 2 ≤ w_base ε s` everywhere. -/
private def a2ReparamBase (ε s : ℝ) : ℝ :=
  let M := 1 / (5 * ε)
  let t0 := Real.smoothTransition (10 * (1 / 10 - s)) -- 1 on s ≤ 0, 0 on s ≥ 0.1
  let tM := Real.smoothTransition ((s - (1 - 9 * ε / 10)) / (ε / 10)) *
            Real.smoothTransition ((1 + ε / 10 - s) / (ε / 10)) -- 1 on [1 - 0.8ε, 1], 0 outside (1 - 0.9ε, 1 + 0.1ε)
  let t2 := Real.smoothTransition ((s - (1 + 2 * ε)) / ε) *
            Real.smoothTransition ((1 + 6 * ε - s) / ε) -- 1 on [1 + 3ε, 1 + 5ε], 0 outside (1 + 2ε, 1 + 6ε)
  let t5 := Real.smoothTransition (10 * (s - 49 / 10)) -- 0 on s ≤ 4.9, 1 on s ≥ 5
  1 / 2 + (1 / 2) * t0 + (M - 1 / 2) * tM + (1 / 2) * t2 + (1 / 2) * t5

private lemma contDiff_a2ReparamBase (ε : ℝ) : ContDiff ℝ ∞ (a2ReparamBase ε) := by
  unfold a2ReparamBase
  have ht0 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (10 * (1 / 10 - s))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have htM : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.smoothTransition ((s - (1 - 9 * ε / 10)) / (ε / 10)) *
      Real.smoothTransition ((1 + ε / 10 - s) / (ε / 10))) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have ht2 : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.smoothTransition ((s - (1 + 2 * ε)) / ε) *
      Real.smoothTransition ((1 + 6 * ε - s) / ε)) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have ht5 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (10 * (s - 49 / 10))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (((contDiff_const.add (contDiff_const.mul ht0)).add (contDiff_const.mul htM)).add
    (contDiff_const.mul ht2)).add (contDiff_const.mul ht5)

private lemma a2ReparamBase_ge_half {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 400) (s : ℝ) :
    (1 / 2 : ℝ) ≤ a2ReparamBase ε s := by
  unfold a2ReparamBase
  have hM_ge : (1 / 2 : ℝ) ≤ 1 / (5 * ε) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h0 := Real.smoothTransition.nonneg (10 * (1 / 10 - s))
  have hM := mul_nonneg (Real.smoothTransition.nonneg ((s - (1 - 9 * ε / 10)) / (ε / 10)))
    (Real.smoothTransition.nonneg ((1 + ε / 10 - s) / (ε / 10)))
  have h2 := mul_nonneg (Real.smoothTransition.nonneg ((s - (1 + 2 * ε)) / ε))
    (Real.smoothTransition.nonneg ((1 + 6 * ε - s) / ε))
  have h5 := Real.smoothTransition.nonneg (10 * (s - 49 / 10))
  nlinarith

/-- Explicit `C^∞` derivative `w(s) ≥ 1/2` obtained by adding three positive adjuster bumps to
`a2ReparamBase (c₀ / 4)` so that `∫_0^s w` hits exact target heights at `1 - 0.8ε`, `1`, `1 + 3ε`,
`1 + 5ε`, and `5`. -/
def a2HeightReparamDeriv (c₀ s : ℝ) : ℝ :=
  let ε := c₀ / 4
  let I1 := ∫ t in (0 : ℝ)..(1 - 4 * ε / 5), a2ReparamBase ε t
  let I2 := ∫ t in (1 : ℝ)..(1 + 3 * ε), a2ReparamBase ε t
  let I3 := ∫ t in (1 + 5 * ε)..(5 : ℝ), a2ReparamBase ε t
  let J1 := ∫ t in (1 / 5 : ℝ)..(7 / 10), a2IntervalBump (1 / 5) (7 / 10) t
  let J2 := ∫ t in (1 + ε / 2)..(1 + 3 * ε / 2), a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) t
  let J3 := ∫ t in (2 : ℝ)..4, a2IntervalBump 2 4 t
  a2ReparamBase ε s +
    ((21 / 25 - I1) / J1) * a2IntervalBump (1 / 5) (7 / 10) s +
    ((1 - I2) / J2) * a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) s +
    (((3 - 2 * ε) - I3) / J3) * a2IntervalBump 2 4 s

/-- Explicit `C^∞` strictly increasing height reparametrization `φ(s) = ∫_0^s w(t) dt`. -/
def a2HeightReparam (c₀ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, a2HeightReparamDeriv c₀ t

lemma contDiff_a2HeightReparamDeriv (c₀ : ℝ) : ContDiff ℝ ∞ (a2HeightReparamDeriv c₀) := by
  unfold a2HeightReparamDeriv
  exact (((contDiff_a2ReparamBase _).add (contDiff_const.mul (contDiff_a2IntervalBump _ _))).add
    (contDiff_const.mul (contDiff_a2IntervalBump _ _))).add
    (contDiff_const.mul (contDiff_a2IntervalBump _ _))

lemma hasDerivAt_a2HeightReparam (c₀ s : ℝ) :
    HasDerivAt (a2HeightReparam c₀) (a2HeightReparamDeriv c₀ s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_a2HeightReparamDeriv c₀).continuous.intervalIntegrable _ _)
    (contDiff_a2HeightReparamDeriv c₀).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (contDiff_a2HeightReparamDeriv c₀).continuous.continuousAt

lemma contDiff_a2HeightReparam (c₀ : ℝ) : ContDiff ℝ ∞ (a2HeightReparam c₀) :=
  contDiff_infty_of_hasDerivAt (hasDerivAt_a2HeightReparam c₀) (contDiff_a2HeightReparamDeriv c₀)

private lemma a2ReparamBase_integral_bounds {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 400) :
    (∫ t in (0 : ℝ)..(1 - 4 * ε / 5), a2ReparamBase ε t) < 21 / 25 ∧
    (∫ t in (1 : ℝ)..(1 + 3 * ε), a2ReparamBase ε t) < 1 ∧
    (∫ t in (1 + 5 * ε)..(5 : ℝ), a2ReparamBase ε t) < 3 - 2 * ε := by
  have hint : ∀ a b, IntervalIntegrable (a2ReparamBase ε) volume a b := fun a b =>
    (contDiff_a2ReparamBase ε).continuous.intervalIntegrable a b
  have hM_ge : (1 / 2 : ℝ) ≤ 1 / (5 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have ht0_le : ∀ s, Real.smoothTransition (10 * (1 / 10 - s)) ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have ht0_z : ∀ s, 1 / 10 ≤ s → Real.smoothTransition (10 * (1 / 10 - s)) = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have htM_le : ∀ s, Real.smoothTransition ((s - (1 - 9 * ε / 10)) / (ε / 10)) *
      Real.smoothTransition ((1 + ε / 10 - s) / (ε / 10)) ≤ 1 := fun s => by
    have h1 := Real.smoothTransition.le_one ((s - (1 - 9 * ε / 10)) / (ε / 10))
    have h2 := Real.smoothTransition.le_one ((1 + ε / 10 - s) / (ε / 10))
    have h2' := Real.smoothTransition.nonneg ((1 + ε / 10 - s) / (ε / 10))
    nlinarith
  have htM_zl : ∀ s, s ≤ 1 - 9 * ε / 10 →
      Real.smoothTransition ((s - (1 - 9 * ε / 10)) / (ε / 10)) *
      Real.smoothTransition ((1 + ε / 10 - s) / (ε / 10)) = 0 := fun s hs => by
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
  have htM_zr : ∀ s, 1 + ε / 10 ≤ s →
      Real.smoothTransition ((s - (1 - 9 * ε / 10)) / (ε / 10)) *
      Real.smoothTransition ((1 + ε / 10 - s) / (ε / 10)) = 0 := fun s hs => by
    rw [Real.smoothTransition.zero_of_nonpos (x := (1 + ε / 10 - s) / (ε / 10))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]
  have ht2_le : ∀ s, Real.smoothTransition ((s - (1 + 2 * ε)) / ε) *
      Real.smoothTransition ((1 + 6 * ε - s) / ε) ≤ 1 := fun s => by
    have h1 := Real.smoothTransition.le_one ((s - (1 + 2 * ε)) / ε)
    have h2 := Real.smoothTransition.le_one ((1 + 6 * ε - s) / ε)
    have h2' := Real.smoothTransition.nonneg ((1 + 6 * ε - s) / ε)
    nlinarith
  have ht2_zl : ∀ s, s ≤ 1 + 2 * ε →
      Real.smoothTransition ((s - (1 + 2 * ε)) / ε) *
      Real.smoothTransition ((1 + 6 * ε - s) / ε) = 0 := fun s hs => by
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
  have ht2_zr : ∀ s, 1 + 6 * ε ≤ s →
      Real.smoothTransition ((s - (1 + 2 * ε)) / ε) *
      Real.smoothTransition ((1 + 6 * ε - s) / ε) = 0 := fun s hs => by
    rw [Real.smoothTransition.zero_of_nonpos (x := (1 + 6 * ε - s) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]
  have ht5_le : ∀ s, Real.smoothTransition (10 * (s - 49 / 10)) ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have ht5_z : ∀ s, s ≤ 49 / 10 → Real.smoothTransition (10 * (s - 49 / 10)) = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hle_const : ∀ {a b C : ℝ}, a ≤ b → (∀ s ∈ Set.Icc a b, a2ReparamBase ε s ≤ C) →
      ∫ t in a..b, a2ReparamBase ε t ≤ C * (b - a) := fun {a b C} hab hbd => by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab (hint a b)
      ((continuous_const (y := C)).intervalIntegrable a b) hbd
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsp : ∫ t in (0 : ℝ)..(1 - 4 * ε / 5), a2ReparamBase ε t =
        (∫ t in (0 : ℝ)..(1 / 10), a2ReparamBase ε t) +
        (∫ t in (1 / 10 : ℝ)..(1 - 9 * ε / 10), a2ReparamBase ε t) +
        (∫ t in (1 - 9 * ε / 10)..(1 - 4 * ε / 5), a2ReparamBase ε t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hA : ∫ t in (0 : ℝ)..(1 / 10), a2ReparamBase ε t ≤ 1 * (1 / 10 - 0) :=
      hle_const (by norm_num) fun s hs => by
        unfold a2ReparamBase
        rw [htM_zl s (by linarith [hs.2]), ht2_zl s (by linarith [hs.2]), ht5_z s (by linarith [hs.2])]
        linarith [ht0_le s]
    have hB : ∫ t in (1 / 10 : ℝ)..(1 - 9 * ε / 10), a2ReparamBase ε t ≤
        (1 / 2) * ((1 - 9 * ε / 10) - 1 / 10) :=
      hle_const (by linarith) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s hs.1, htM_zl s hs.2, ht2_zl s (by linarith [hs.2]), ht5_z s (by linarith [hs.2])]
        norm_num
    have hC : ∫ t in (1 - 9 * ε / 10)..(1 - 4 * ε / 5), a2ReparamBase ε t ≤
        (1 / (5 * ε)) * ((1 - 4 * ε / 5) - (1 - 9 * ε / 10)) :=
      hle_const (by linarith) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s (by linarith [hs.1]), ht2_zl s (by linarith [hs.2]), ht5_z s (by linarith [hs.2])]
        nlinarith [htM_le s]
    have hCval : (1 / (5 * ε)) * ((1 - 4 * ε / 5) - (1 - 9 * ε / 10)) = 1 / 50 := by
      field_simp [hε.ne']; ring
    linarith
  · have hsp : ∫ t in (1 : ℝ)..(1 + 3 * ε), a2ReparamBase ε t =
        (∫ t in (1 : ℝ)..(1 + ε / 10), a2ReparamBase ε t) +
        (∫ t in (1 + ε / 10)..(1 + 3 * ε), a2ReparamBase ε t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have hA : ∫ t in (1 : ℝ)..(1 + ε / 10), a2ReparamBase ε t ≤
        (1 / (5 * ε)) * ((1 + ε / 10) - 1) :=
      hle_const (by linarith) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s (by linarith [hs.1]), ht2_zl s (by linarith [hs.2]), ht5_z s (by linarith [hs.2])]
        nlinarith [htM_le s]
    have hAval : (1 / (5 * ε)) * ((1 + ε / 10) - 1) = 1 / 50 := by field_simp [hε.ne']; ring
    have hB : ∫ t in (1 + ε / 10)..(1 + 3 * ε), a2ReparamBase ε t ≤
        1 * ((1 + 3 * ε) - (1 + ε / 10)) :=
      hle_const (by linarith) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s (by linarith [hs.1]), htM_zr s hs.1, ht5_z s (by linarith [hs.2])]
        linarith [ht2_le s]
    linarith
  · have hsp : ∫ t in (1 + 5 * ε)..(5 : ℝ), a2ReparamBase ε t =
        (∫ t in (1 + 5 * ε)..(1 + 6 * ε), a2ReparamBase ε t) +
        (∫ t in (1 + 6 * ε)..(49 / 10 : ℝ), a2ReparamBase ε t) +
        (∫ t in (49 / 10 : ℝ)..5, a2ReparamBase ε t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hA : ∫ t in (1 + 5 * ε)..(1 + 6 * ε), a2ReparamBase ε t ≤
        1 * ((1 + 6 * ε) - (1 + 5 * ε)) :=
      hle_const (by linarith) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s (by linarith [hs.1]), htM_zr s (by linarith [hs.1]), ht5_z s (by linarith [hs.2])]
        linarith [ht2_le s]
    have hB : ∫ t in (1 + 6 * ε)..(49 / 10 : ℝ), a2ReparamBase ε t ≤
        (1 / 2) * (49 / 10 - (1 + 6 * ε)) :=
      hle_const (by linarith) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s (by linarith [hs.1]), htM_zr s (by linarith [hs.1]), ht2_zr s hs.1, ht5_z s hs.2]
        norm_num
    have hC : ∫ t in (49 / 10 : ℝ)..5, a2ReparamBase ε t ≤ 1 * (5 - 49 / 10) :=
      hle_const (by norm_num) fun s hs => by
        unfold a2ReparamBase
        rw [ht0_z s (by linarith [hs.1]), htM_zr s (by linarith [hs.1]), ht2_zr s (by linarith [hs.1])]
        linarith [ht5_le s]
    linarith

lemma a2HeightReparamDeriv_ge_half {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) (s : ℝ) :
    (1 / 2 : ℝ) ≤ a2HeightReparamDeriv c₀ s := by
  have hε : 0 < c₀ / 4 := by linarith
  have hε_le : c₀ / 4 ≤ 1 / 400 := by linarith
  have hI := a2ReparamBase_integral_bounds hε hε_le
  have hJ1 : 0 < ∫ t in (1 / 5 : ℝ)..(7 / 10), a2IntervalBump (1 / 5) (7 / 10) t :=
    a2IntervalBump_integral_pos (by norm_num)
  have hJ2 : 0 < ∫ t in (1 + (c₀ / 4) / 2)..(1 + 3 * (c₀ / 4) / 2),
      a2IntervalBump (1 + (c₀ / 4) / 2) (1 + 3 * (c₀ / 4) / 2) t :=
    a2IntervalBump_integral_pos (by linarith)
  have hJ3 : 0 < ∫ t in (2 : ℝ)..4, a2IntervalBump 2 4 t :=
    a2IntervalBump_integral_pos (by norm_num)
  unfold a2HeightReparamDeriv
  dsimp only
  have hb := a2ReparamBase_ge_half hε hε_le s
  have h1 : 0 ≤ (21 / 25 - ∫ t in (0 : ℝ)..(1 - 4 * (c₀ / 4) / 5), a2ReparamBase (c₀ / 4) t) /
      (∫ t in (1 / 5 : ℝ)..(7 / 10), a2IntervalBump (1 / 5) (7 / 10) t) *
      a2IntervalBump (1 / 5) (7 / 10) s :=
    mul_nonneg (div_nonneg (by linarith [hI.1]) hJ1.le) (a2IntervalBump_nonneg _ _ _)
  have h2 : 0 ≤ (1 - ∫ t in (1 : ℝ)..(1 + 3 * (c₀ / 4)), a2ReparamBase (c₀ / 4) t) /
      (∫ t in (1 + (c₀ / 4) / 2)..(1 + 3 * (c₀ / 4) / 2),
        a2IntervalBump (1 + (c₀ / 4) / 2) (1 + 3 * (c₀ / 4) / 2) t) *
      a2IntervalBump (1 + (c₀ / 4) / 2) (1 + 3 * (c₀ / 4) / 2) s :=
    mul_nonneg (div_nonneg (by linarith [hI.2.1]) hJ2.le) (a2IntervalBump_nonneg _ _ _)
  have h3 : 0 ≤ (3 - 2 * (c₀ / 4) - ∫ t in (1 + 5 * (c₀ / 4))..(5 : ℝ), a2ReparamBase (c₀ / 4) t) /
      (∫ t in (2 : ℝ)..4, a2IntervalBump 2 4 t) * a2IntervalBump 2 4 s :=
    mul_nonneg (div_nonneg (by linarith [hI.2.2]) hJ3.le) (a2IntervalBump_nonneg _ _ _)
  linarith

lemma a2HeightReparam_strictMono {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) :
    StrictMono (a2HeightReparam c₀) := by
  refine strictMono_of_deriv_pos fun s => ?_
  rw [(hasDerivAt_a2HeightReparam c₀ s).deriv]
  linarith [a2HeightReparamDeriv_ge_half hc₀ hc₀_le s]

/-- Exact values and affine plateaus of `a2HeightReparam c₀` (with `ε := c₀ / 4`):
1. `φ(s) = s` for `s ≤ 0` and for `s ≥ 5`,
2. `φ(s) = 1 + (1 / (5 * ε)) * (s - 1)` for `s ∈ [1 - 4ε/5, 1]`,
3. `φ(s) = 2 + (s - (1 + 3ε))` for `s ∈ [1 + 3ε, 1 + 5ε]`. -/
theorem a2HeightReparam_properties {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) :
    let ε := c₀ / 4
    (∀ s ≤ 0, a2HeightReparam c₀ s = s) ∧
    (∀ s ∈ Set.Icc (1 - 4 * ε / 5) 1, a2HeightReparam c₀ s = 1 + (1 / (5 * ε)) * (s - 1)) ∧
    (∀ s ∈ Set.Icc (1 + 3 * ε) (1 + 5 * ε), a2HeightReparam c₀ s = 2 + (s - (1 + 3 * ε))) ∧
    (∀ s ≥ 5, a2HeightReparam c₀ s = s) := by
  intro ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε_le : ε ≤ 1 / 400 := by dsimp [ε]; linarith
  have hint_w : ∀ a b, IntervalIntegrable (a2HeightReparamDeriv c₀) volume a b := fun a b =>
    (contDiff_a2HeightReparamDeriv c₀).continuous.intervalIntegrable a b
  have hint_b : ∀ a b, IntervalIntegrable (a2ReparamBase ε) volume a b := fun a b =>
    (contDiff_a2ReparamBase ε).continuous.intervalIntegrable a b
  have hint_j : ∀ u v a b, IntervalIntegrable (a2IntervalBump u v) volume a b := fun u v a b =>
    (contDiff_a2IntervalBump u v).continuous.intervalIntegrable a b
  -- Helper: evaluate `a2ReparamBase ε` on constant plateaus
  have hbase_le0 : ∀ t ≤ 0, a2ReparamBase ε t = 1 := fun t ht => by
    unfold a2ReparamBase
    rw [Real.smoothTransition.one_of_one_le (x := 10 * (1 / 10 - t)) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := (t - (1 - 9 * ε / 10)) / (ε / 10))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      Real.smoothTransition.zero_of_nonpos (x := (t - (1 + 2 * ε)) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      Real.smoothTransition.zero_of_nonpos (x := 10 * (t - 49 / 10)) (by linarith)]
    ring
  have hbase_ge5 : ∀ t ≥ 5, a2ReparamBase ε t = 1 := fun t ht => by
    unfold a2ReparamBase
    rw [Real.smoothTransition.zero_of_nonpos (x := 10 * (1 / 10 - t)) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := (1 + ε / 10 - t) / (ε / 10))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      Real.smoothTransition.zero_of_nonpos (x := (1 + 6 * ε - t) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      Real.smoothTransition.one_of_one_le (x := 10 * (t - 49 / 10)) (by linarith)]
    ring
  have hbase_M : ∀ t ∈ Set.Icc (1 - 4 * ε / 5) 1, a2ReparamBase ε t = 1 / (5 * ε) := fun t ht => by
    unfold a2ReparamBase
    rw [Real.smoothTransition.zero_of_nonpos (x := 10 * (1 / 10 - t)) (by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (x := (t - (1 - 9 * ε / 10)) / (ε / 10))
        (by rw [le_div_iff₀ (by positivity)]; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (x := (1 + ε / 10 - t) / (ε / 10))
        (by rw [le_div_iff₀ (by positivity)]; linarith [ht.2]),
      Real.smoothTransition.zero_of_nonpos (x := (t - (1 + 2 * ε)) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hε.le),
      Real.smoothTransition.zero_of_nonpos (x := 10 * (t - 49 / 10)) (by linarith [ht.2])]
    ring
  have hbase_2 : ∀ t ∈ Set.Icc (1 + 3 * ε) (1 + 5 * ε), a2ReparamBase ε t = 1 := fun t ht => by
    unfold a2ReparamBase
    rw [Real.smoothTransition.zero_of_nonpos (x := 10 * (1 / 10 - t)) (by linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (x := (1 + ε / 10 - t) / (ε / 10))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (by positivity)),
      Real.smoothTransition.one_of_one_le (x := (t - (1 + 2 * ε)) / ε)
        (by rw [le_div_iff₀ hε]; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (x := (1 + 6 * ε - t) / ε)
        (by rw [le_div_iff₀ hε]; linarith [ht.2]),
      Real.smoothTransition.zero_of_nonpos (x := 10 * (t - 49 / 10)) (by linarith [ht.2])]
    ring
  -- Helper: integral of `a2IntervalBump u v` over `[a, b]` containing `[u, v]` equals `∫_u^v`,
  -- and over `[a, b]` disjoint from `(u, v)` equals `0`.
  have hbump_sub : ∀ {a b u v : ℝ}, a ≤ u → u < v → v ≤ b →
      ∫ t in a..b, a2IntervalBump u v t = ∫ t in u..v, a2IntervalBump u v t := fun {a b u v} hau huv hvb => by
    have hsp : ∫ t in a..b, a2IntervalBump u v t =
        (∫ t in a..u, a2IntervalBump u v t) +
        (∫ t in u..v, a2IntervalBump u v t) +
        (∫ t in v..b, a2IntervalBump u v t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_j u v a u) (hint_j u v u v),
        intervalIntegral.integral_add_adjacent_intervals (hint_j u v a v) (hint_j u v v b)]
    have hL : ∫ t in a..u, a2IntervalBump u v t = 0 := by
      have heq : EqOn (a2IntervalBump u v) (fun _ => (0 : ℝ)) (uIcc a u) := fun t ht => by
        rw [Set.uIcc_of_le hau] at ht; exact a2IntervalBump_zero_of_le huv ht.2
      rw [intervalIntegral.integral_congr heq]; simp
    have hR : ∫ t in v..b, a2IntervalBump u v t = 0 := by
      have heq : EqOn (a2IntervalBump u v) (fun _ => (0 : ℝ)) (uIcc v b) := fun t ht => by
        rw [Set.uIcc_of_le hvb] at ht; exact a2IntervalBump_zero_of_ge huv ht.1
      rw [intervalIntegral.integral_congr heq]; simp
    linarith
  have hbump_zero : ∀ {a b u v : ℝ}, a ≤ b → u < v → (b ≤ u ∨ v ≤ a) →
      ∫ t in a..b, a2IntervalBump u v t = 0 := fun {a b u v} hab huv hdisj => by
    have heq : EqOn (a2IntervalBump u v) (fun _ => (0 : ℝ)) (uIcc a b) := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      rcases hdisj with hbu | hva
      · exact a2IntervalBump_zero_of_le huv (ht.2.trans hbu)
      · exact a2IntervalBump_zero_of_ge huv (hva.trans ht.1)
    rw [intervalIntegral.integral_congr heq]; simp
  -- Exact milestone values
  have hJ1_ne : (∫ t in (1 / 5 : ℝ)..(7 / 10), a2IntervalBump (1 / 5) (7 / 10) t) ≠ 0 :=
    (a2IntervalBump_integral_pos (by norm_num)).ne'
  have hJ2_ne : (∫ t in (1 + ε / 2)..(1 + 3 * ε / 2), a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) t) ≠ 0 :=
    (a2IntervalBump_integral_pos (by linarith)).ne'
  have hJ3_ne : (∫ t in (2 : ℝ)..4, a2IntervalBump 2 4 t) ≠ 0 :=
    (a2IntervalBump_integral_pos (by norm_num)).ne'
  have hval_1 : a2HeightReparam c₀ (1 - 4 * ε / 5) = 21 / 25 := by
    unfold a2HeightReparam a2HeightReparamDeriv
    rw [intervalIntegral.integral_add ((hint_b _ _).add ((hint_j _ _ _ _).const_mul _) |>.add ((hint_j _ _ _ _).const_mul _)) ((hint_j _ _ _ _).const_mul _),
      intervalIntegral.integral_add ((hint_b _ _).add ((hint_j _ _ _ _).const_mul _)) ((hint_j _ _ _ _).const_mul _),
      intervalIntegral.integral_add (hint_b _ _) ((hint_j _ _ _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hbump_sub (a := 0) (b := 1 - 4 * ε / 5) (u := 1 / 5) (v := 7 / 10) (by norm_num) (by norm_num) (by linarith),
      hbump_zero (a := 0) (b := 1 - 4 * ε / 5) (u := 1 + ε / 2) (v := 1 + 3 * ε / 2) (by linarith) (by linarith) (Or.inl (by linarith)),
      hbump_zero (a := 0) (b := 1 - 4 * ε / 5) (u := 2) (v := 4) (by linarith) (by norm_num) (Or.inl (by linarith))]
    rw [div_mul_cancel₀ _ hJ1_ne]; ring
  have hw_M : ∀ t ∈ Set.Icc (1 - 4 * ε / 5) 1, a2HeightReparamDeriv c₀ t = 1 / (5 * ε) := fun t ht => by
    unfold a2HeightReparamDeriv
    change a2ReparamBase ε t + _ * a2IntervalBump (1 / 5) (7 / 10) t +
      _ * a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) t + _ * a2IntervalBump 2 4 t = _
    rw [hbase_M t ht,
      a2IntervalBump_zero_of_ge (by norm_num) (by linarith [ht.1]),
      a2IntervalBump_zero_of_le (by linarith) (by linarith [ht.2]),
      a2IntervalBump_zero_of_le (by norm_num) (by linarith [ht.2])]
    ring
  have hpart2 : ∀ s ∈ Set.Icc (1 - 4 * ε / 5) 1,
      a2HeightReparam c₀ s = 1 + (1 / (5 * ε)) * (s - 1) := fun s hs => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_w 0 (1 - 4 * ε / 5)) (hint_w (1 - 4 * ε / 5) s)
    change a2HeightReparam c₀ (1 - 4 * ε / 5) + ∫ t in (1 - 4 * ε / 5)..s, a2HeightReparamDeriv c₀ t =
      a2HeightReparam c₀ s at hadd
    have hseg : ∫ t in (1 - 4 * ε / 5)..s, a2HeightReparamDeriv c₀ t =
        (1 / (5 * ε)) * (s - (1 - 4 * ε / 5)) := by
      have heq : EqOn (a2HeightReparamDeriv c₀) (fun _ => 1 / (5 * ε)) (uIcc (1 - 4 * ε / 5) s) := fun t ht => by
        rw [Set.uIcc_of_le hs.1] at ht; exact hw_M t ⟨ht.1, ht.2.trans hs.2⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hadd, hval_1, hseg]
    field_simp [hε.ne']; ring
  have hval_one : a2HeightReparam c₀ 1 = 1 := by
    have h := hpart2 1 ⟨by linarith, le_rfl⟩; linarith
  have hval_2 : a2HeightReparam c₀ (1 + 3 * ε) = 2 := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_w 0 1) (hint_w 1 (1 + 3 * ε))
    change a2HeightReparam c₀ 1 + ∫ t in (1 : ℝ)..(1 + 3 * ε), a2HeightReparamDeriv c₀ t =
      a2HeightReparam c₀ (1 + 3 * ε) at hadd
    have hseg : ∫ t in (1 : ℝ)..(1 + 3 * ε), a2HeightReparamDeriv c₀ t = 1 := by
      unfold a2HeightReparamDeriv
      rw [intervalIntegral.integral_add ((hint_b _ _).add ((hint_j _ _ _ _).const_mul _) |>.add ((hint_j _ _ _ _).const_mul _)) ((hint_j _ _ _ _).const_mul _),
        intervalIntegral.integral_add ((hint_b _ _).add ((hint_j _ _ _ _).const_mul _)) ((hint_j _ _ _ _).const_mul _),
        intervalIntegral.integral_add (hint_b _ _) ((hint_j _ _ _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hbump_zero (a := 1) (b := 1 + 3 * ε) (u := 1 / 5) (v := 7 / 10) (by linarith) (by norm_num) (Or.inr (by norm_num)),
        hbump_sub (a := 1) (b := 1 + 3 * ε) (u := 1 + ε / 2) (v := 1 + 3 * ε / 2) (by linarith) (by linarith) (by linarith),
        hbump_zero (a := 1) (b := 1 + 3 * ε) (u := 2) (v := 4) (by linarith) (by norm_num) (Or.inl (by linarith))]
      rw [div_mul_cancel₀ _ hJ2_ne]; ring
    linarith
  have hw_2 : ∀ t ∈ Set.Icc (1 + 3 * ε) (1 + 5 * ε), a2HeightReparamDeriv c₀ t = 1 := fun t ht => by
    unfold a2HeightReparamDeriv
    change a2ReparamBase ε t + _ * a2IntervalBump (1 / 5) (7 / 10) t +
      _ * a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) t + _ * a2IntervalBump 2 4 t = _
    rw [hbase_2 t ht,
      a2IntervalBump_zero_of_ge (by norm_num) (by linarith [ht.1]),
      a2IntervalBump_zero_of_ge (by linarith) (by linarith [ht.1]),
      a2IntervalBump_zero_of_le (by norm_num) (by linarith [ht.2])]
    ring
  have hpart3 : ∀ s ∈ Set.Icc (1 + 3 * ε) (1 + 5 * ε),
      a2HeightReparam c₀ s = 2 + (s - (1 + 3 * ε)) := fun s hs => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_w 0 (1 + 3 * ε)) (hint_w (1 + 3 * ε) s)
    change a2HeightReparam c₀ (1 + 3 * ε) + ∫ t in (1 + 3 * ε)..s, a2HeightReparamDeriv c₀ t =
      a2HeightReparam c₀ s at hadd
    have hseg : ∫ t in (1 + 3 * ε)..s, a2HeightReparamDeriv c₀ t = s - (1 + 3 * ε) := by
      have heq : EqOn (a2HeightReparamDeriv c₀) (fun _ => (1 : ℝ)) (uIcc (1 + 3 * ε) s) := fun t ht => by
        rw [Set.uIcc_of_le hs.1] at ht; exact hw_2 t ⟨ht.1, ht.2.trans hs.2⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have hval_5 : a2HeightReparam c₀ 5 = 5 := by
    have h15 := hpart3 (1 + 5 * ε) ⟨by linarith, le_rfl⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_w 0 (1 + 5 * ε)) (hint_w (1 + 5 * ε) 5)
    change a2HeightReparam c₀ (1 + 5 * ε) + ∫ t in (1 + 5 * ε)..(5 : ℝ), a2HeightReparamDeriv c₀ t =
      a2HeightReparam c₀ 5 at hadd
    have hseg : ∫ t in (1 + 5 * ε)..(5 : ℝ), a2HeightReparamDeriv c₀ t = 3 - 2 * ε := by
      unfold a2HeightReparamDeriv
      rw [intervalIntegral.integral_add ((hint_b _ _).add ((hint_j _ _ _ _).const_mul _) |>.add ((hint_j _ _ _ _).const_mul _)) ((hint_j _ _ _ _).const_mul _),
        intervalIntegral.integral_add ((hint_b _ _).add ((hint_j _ _ _ _).const_mul _)) ((hint_j _ _ _ _).const_mul _),
        intervalIntegral.integral_add (hint_b _ _) ((hint_j _ _ _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hbump_zero (a := 1 + 5 * ε) (b := 5) (u := 1 / 5) (v := 7 / 10) (by linarith) (by norm_num) (Or.inr (by linarith)),
        hbump_zero (a := 1 + 5 * ε) (b := 5) (u := 1 + ε / 2) (v := 1 + 3 * ε / 2) (by linarith) (by linarith) (Or.inr (by linarith)),
        hbump_sub (a := 1 + 5 * ε) (b := 5) (u := 2) (v := 4) (by linarith) (by norm_num) (by norm_num)]
      rw [div_mul_cancel₀ _ hJ3_ne]; ring
    linarith
  refine ⟨?_, hpart2, hpart3, ?_⟩
  · intro s hs
    unfold a2HeightReparam
    rw [intervalIntegral.integral_symm]
    have heq : EqOn (a2HeightReparamDeriv c₀) (fun _ => (1 : ℝ)) (uIcc s 0) := fun t ht => by
      rw [Set.uIcc_of_le hs] at ht
      unfold a2HeightReparamDeriv
      change a2ReparamBase ε t + _ * a2IntervalBump (1 / 5) (7 / 10) t +
        _ * a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) t + _ * a2IntervalBump 2 4 t = _
      rw [hbase_le0 t ht.2,
        a2IntervalBump_zero_of_le (by norm_num) (by linarith [ht.2]),
        a2IntervalBump_zero_of_le (by linarith) (by linarith [ht.2]),
        a2IntervalBump_zero_of_le (by norm_num) (by linarith [ht.2])]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · intro s hs
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_w 0 5) (hint_w 5 s)
    change a2HeightReparam c₀ 5 + ∫ t in (5 : ℝ)..s, a2HeightReparamDeriv c₀ t = a2HeightReparam c₀ s at hadd
    have heq : EqOn (a2HeightReparamDeriv c₀) (fun _ => (1 : ℝ)) (uIcc 5 s) := fun t ht => by
      rw [Set.uIcc_of_le hs] at ht
      unfold a2HeightReparamDeriv
      change a2ReparamBase ε t + _ * a2IntervalBump (1 / 5) (7 / 10) t +
        _ * a2IntervalBump (1 + ε / 2) (1 + 3 * ε / 2) t + _ * a2IntervalBump 2 4 t = _
      rw [hbase_ge5 t ht.1,
        a2IntervalBump_zero_of_ge (by norm_num) (by linarith [ht.1]),
        a2IntervalBump_zero_of_ge (by linarith) (by linarith [ht.1]),
        a2IntervalBump_zero_of_ge (by norm_num) (by linarith [ht.1])]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hadd
    linarith

end A2HeightReparam

#print axioms a2Euc4Wctrl
#print axioms a2_index_of_diag_hessian
#print axioms a2LocalBirth12Fun_critical_iff
#print axioms a2Birth12BlendedVF_inner_nonneg
#print axioms a2HeightReparam_properties

end Poincare4DModern.Outer
