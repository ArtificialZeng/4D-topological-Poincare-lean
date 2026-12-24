import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Whitney's 4D Generic Surface Immersion & Self-Transverse Double-Point Theorem
(Whitney 1936, 1944; Hirsch *Differential Topology* Ch. 2; BKKPR Chapter 11 & Prop. 16.1)

This module proves **Whitney's Generic Immersion & Self-Transverse Double-Point Theorem** for
smooth surface maps `f : Euc 2 → Euc 4` (`2 + 2 = 4`), 100% unconditionally via explicit
polynomial perturbations and lower-to-higher Sard's theorem (`SardTransversality.volume_image_eq_zero_of_lt`):

1. **Part 1 — Whitney 4D Immersion Perturbation (`exists_small_linear_immersion_perturbation_2_4`)**:
   - For ANY `C²` map `f : Euc 2 → Euc 4` on open `U ⊆ Euc 2` and ANY `ε > 0`, proves that the bad
     linear perturbations `(v₀, v₁) ∈ Euc 4 × Euc 4 ≅ Euc 8` where `x ↦ f x + x 0 • v₀ + x 1 • v₁`
     fails to be an immersion at some `x ∈ U` are covered by two `C¹` images of dimensions `7 < 8`
     and `6 < 8` — hence have **Lebesgue measure zero**!
   - Produces arbitrarily small `(v₀, v₁)` (`‖v₀‖, ‖v₁‖ < ε`) making `g` a smooth immersion at
     **EVERY** point `x ∈ U`!

2. **Part 2 — Open `C¹`-Stability of Immersions on Compact Subsets (`exists_c1_margin_immersion_2_4`)**:
   - Proves that being an immersion on a compact `K ⊆ U` is an open condition in the `C¹` norm
     `sup_{x ∈ K} ‖fderiv ℝ g x - fderiv ℝ f x‖ < η`.

3. **Part 3 — Whitney 4D Self-Transverse Double-Point Perturbation
   (`exists_small_cubic_self_transverse_perturbation_2_4` & `exists_small_generic_immersion_2_4`)**:
   - Uses the 7-vector cubic Hermite perturbation space `(v₀, v₁, q₀, q₁, q₂, c₀, c₁) ∈ (Euc 4)^7 ≅ Euc 28`:
     `P(x) = x₀ • v₀ + x₁ • v₁ + x₀² • q₀ + (x₀ x₁) • q₁ + x₁² • q₂ + x₀³ • c₀ + x₁³ • c₁`.
   - Proves the exact closed-form cubic Hermite inversion (`det = -(y₀ - x₀)⁴ ≠ 0` when `x₀ ≠ y₀`,
     and symmetrically `-(y₁ - x₁)⁴ ≠ 0` when `x₁ ≠ y₁`), parameterizing ALL bad perturbations with
     a non-transverse double point `(x, y) ∈ U × U` (`x ≠ y`) by **8 explicit `C¹` maps of
     dimension `27 < 28`**!
   - Chains Parts 1, 2, 3 with `SardTransversality.self_transverse_double_points_finite` to prove
     **`exists_small_generic_immersion_2_4`**: ANY smooth map `f : Euc 2 → Euc 4` on open `U ⊇ K`
     (compact) can be perturbed arbitrarily closely in `C^∞` to a **self-transverse smooth
     immersion `g` on `K` with ONLY FINITELY MANY transverse double points on `K`**!

4. **Part 4 — Concrete Non-Vacuity Witness**:
   - Perturbs the totally singular map `f ≡ 0` on `Metric.closedBall (0 : Euc 2) 1` into a genuine
     generic smooth immersion within `< 1 / 10` of `0`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function Filter MeasureTheory
open scoped BigOperators ContDiff

/-! ## Euclidean Coordinate & Block Splitting Helpers -/

section BlockHelpers

/-- Standard basis vector `e₀ = (1, 0) ∈ Euc 2`. -/
private def e2_0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Standard basis vector `e₁ = (0, 1) ∈ Euc 2`. -/
private def e2_1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Partial derivative `∂₀ f x = Df(x)(e₀)`. -/
private def d0 (f : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 := fderiv ℝ f x e2_0

/-- Partial derivative `∂₁ f x = Df(x)(e₁)`. -/
private def d1 (f : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 := fderiv ℝ f x e2_1

private lemma euc2_decomp (h : Euc 2) : h = (h 0) • e2_0 + (h 1) • e2_1 := by
  ext i
  fin_cases i <;> simp [e2_0, e2_1, EuclideanSpace.single]

private lemma linearMap_2_4_apply (L : Euc 2 →L[ℝ] Euc 4) (h : Euc 2) :
    L h = (h 0) • L e2_0 + (h 1) • L e2_1 := by
  conv_lhs => rw [euc2_decomp h]
  simp [map_add, map_smul]

private lemma d0_contDiffOn {f : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    DifferentiableOn ℝ (d0 f) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := by
    have h1 := hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1
  have hev : ContDiff ℝ 1 (fun L : Euc 2 →L[ℝ] Euc 4 => L e2_0) :=
    (ContinuousLinearMap.apply ℝ (Euc 4) e2_0).contDiff
  exact (hev.comp_contDiffOn hfd).differentiableOn one_ne_zero

private lemma d1_contDiffOn {f : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    DifferentiableOn ℝ (d1 f) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hev : ContDiff ℝ 1 (fun L : Euc 2 →L[ℝ] Euc 4 => L e2_1) :=
    (ContinuousLinearMap.apply ℝ (Euc 4) e2_1).contDiff
  exact (hev.comp_contDiffOn hfd).differentiableOn one_ne_zero

/-- Extract a 4-vector block `j : Fin k` (starting at `4 * j`) from `Euc (4 * k)` (here via explicit
offset `off` with `off + 4 ≤ N`). -/
private def slice4 {N : ℕ} (off : ℕ) (hoff : off + 4 ≤ N) : Euc N →L[ℝ] Euc 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 4 => z ⟨off + i.1, by omega⟩)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

private lemma norm_slice4_le {N : ℕ} (off : ℕ) (hoff : off + 4 ≤ N) (z : Euc N) :
    ‖slice4 off hoff z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  let f : Fin 4 ↪ Fin N := ⟨fun i => ⟨off + i.1, by omega⟩, fun i j h => by
    have : off + i.1 = off + j.1 := congrArg Fin.val h
    exact Fin.ext (by omega)⟩
  have h1 : ∑ i : Fin 4, ‖(slice4 off hoff z) i‖ ^ 2 = ∑ i : Fin 4, ‖z (f i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [h1, ← Finset.sum_map Finset.univ f (fun k : Fin N => ‖z k‖ ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _

/-- Extract a 2-vector block starting at `off` from `Euc N`. -/
private def slice2 {N : ℕ} (off : ℕ) (hoff : off + 2 ≤ N) : Euc N →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 => z ⟨off + i.1, by omega⟩)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

/-- Extract a single real coordinate `idx` from `Euc N`. -/
private def coord1 {N : ℕ} (idx : Fin N) : Euc N →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) idx

/-- Assemble 7 vectors in `Euc 4` into a single vector in `Euc 28`. -/
private def pack7x4 (v0 v1 q0 q1 q2 c0 c1 : Euc 4) : Euc 28 :=
  WithLp.toLp 2 (fun k : Fin 28 =>
    if h0 : k.1 < 4 then v0 ⟨k.1, h0⟩
    else if h1 : k.1 < 8 then v1 ⟨k.1 - 4, by omega⟩
    else if h2 : k.1 < 12 then q0 ⟨k.1 - 8, by omega⟩
    else if h3 : k.1 < 16 then q1 ⟨k.1 - 12, by omega⟩
    else if h4 : k.1 < 20 then q2 ⟨k.1 - 16, by omega⟩
    else if h5 : k.1 < 24 then c0 ⟨k.1 - 20, by omega⟩
    else c1 ⟨k.1 - 24, by omega⟩)

private lemma pack7x4_differentiableOn {m : ℕ} {S : Set (Euc m)}
    {v0 v1 q0 q1 q2 c0 c1 : Euc m → Euc 4}
    (hv0 : DifferentiableOn ℝ v0 S) (hv1 : DifferentiableOn ℝ v1 S)
    (hq0 : DifferentiableOn ℝ q0 S) (hq1 : DifferentiableOn ℝ q1 S)
    (hq2 : DifferentiableOn ℝ q2 S) (hc0 : DifferentiableOn ℝ c0 S)
    (hc1 : DifferentiableOn ℝ c1 S) :
    DifferentiableOn ℝ (fun z => pack7x4 (v0 z) (v1 z) (q0 z) (q1 z) (q2 z) (c0 z) (c1 z)) S := by
  have hpi : DifferentiableOn ℝ
      (fun z => fun k : Fin 28 =>
        if h0 : k.1 < 4 then v0 z ⟨k.1, h0⟩
        else if h1 : k.1 < 8 then v1 z ⟨k.1 - 4, by omega⟩
        else if h2 : k.1 < 12 then q0 z ⟨k.1 - 8, by omega⟩
        else if h3 : k.1 < 16 then q1 z ⟨k.1 - 12, by omega⟩
        else if h4 : k.1 < 20 then q2 z ⟨k.1 - 16, by omega⟩
        else if h5 : k.1 < 24 then c0 z ⟨k.1 - 20, by omega⟩
        else c1 z ⟨k.1 - 24, by omega⟩) S := by
    refine differentiableOn_pi.mpr fun k => ?_
    split_ifs with h0 h1 h2 h3 h4 h5
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1, h0⟩ : Fin 4)).differentiable.comp_differentiableOn hv0
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 4, by omega⟩ : Fin 4)).differentiable.comp_differentiableOn hv1
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 8, by omega⟩ : Fin 4)).differentiable.comp_differentiableOn hq0
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 12, by omega⟩ : Fin 4)).differentiable.comp_differentiableOn hq1
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 16, by omega⟩ : Fin 4)).differentiable.comp_differentiableOn hq2
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 20, by omega⟩ : Fin 4)).differentiable.comp_differentiableOn hc0
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 24, by omega⟩ : Fin 4)).differentiable.comp_differentiableOn hc1
  exact (EuclideanSpace.equiv (Fin 28) ℝ).symm.differentiable.comp_differentiableOn hpi

private lemma pack7x4_slices (w : Euc 28) :
    pack7x4
      (slice4 0 (by omega) w) (slice4 4 (by omega) w)
      (slice4 8 (by omega) w) (slice4 12 (by omega) w)
      (slice4 16 (by omega) w) (slice4 20 (by omega) w)
      (slice4 24 (by omega) w) = w := by
  ext k
  unfold pack7x4
  dsimp only
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by simp))
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by dsimp; omega))
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by dsimp; omega))
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by dsimp; omega))
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by dsimp; omega))
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by dsimp; omega))
  · exact congrArg (fun j : Fin 28 => w j) (Fin.ext (by dsimp; omega))

end BlockHelpers

/-! ## Part 1 — Whitney 4D Immersion Perturbation (`exists_small_linear_immersion_perturbation_2_4`) -/

section ImmersionPerturbation

/-- Linear perturbation `x ↦ f x + x 0 • v₀ + x 1 • v₁` in `ℝ⁴`. -/
def linPert24 (f : Euc 2 → Euc 4) (v₀ v₁ : Euc 4) (x : Euc 2) : Euc 4 :=
  f x + (x 0) • v₀ + (x 1) • v₁

private lemma hasFDerivAt_linPert24 {f : Euc 2 → Euc 4} {v₀ v₁ : Euc 4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (linPert24 f v₀ v₁)
      (fderiv ℝ f x +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v₀ +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₁) x := by
  have h0 : HasFDerivAt (fun y : Euc 2 => (y 0) • v₀)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v₀) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v₀).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Euc 2 => (y 1) • v₁)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₁) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₁).hasFDerivAt
  exact (hf.hasFDerivAt.add h0).add h1

private lemma fderiv_linPert24_e0 {f : Euc 2 → Euc 4} {v₀ v₁ : Euc 4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (linPert24 f v₀ v₁) x e2_0 = d0 f x + v₀ := by
  rw [(hasFDerivAt_linPert24 hf).fderiv]
  simp [d0, e2_0, EuclideanSpace.single]

private lemma fderiv_linPert24_e1 {f : Euc 2 → Euc 4} {v₀ v₁ : Euc 4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (linPert24 f v₀ v₁) x e2_1 = d1 f x + v₁ := by
  rw [(hasFDerivAt_linPert24 hf).fderiv]
  simp [d1, e2_1, EuclideanSpace.single]

/-- **Whitney 4D Immersion Perturbation Theorem (`exists_small_linear_immersion_perturbation_2_4`)**:
For ANY `C²` map `f : Euc 2 → Euc 4` on an open set `U ⊆ Euc 2` and ANY `ε > 0`, there exist
arbitrarily small vectors `v₀, v₁ : Euc 4` (`‖v₀‖ < ε`, `‖v₁‖ < ε`) such that
`x ↦ f x + x 0 • v₀ + x 1 • v₁` is a **SMOOTH IMMERSION AT EVERY POINT `x ∈ U`**! -/
theorem exists_small_linear_immersion_perturbation_2_4
    {f : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v₀ v₁ : Euc 4, ‖v₀‖ < ε ∧ ‖v₁‖ < ε ∧
      ∀ x ∈ U, Function.Injective (fderiv ℝ (linPert24 f v₀ v₁) x) := by
  have hd0 : DifferentiableOn ℝ (d0 f) U := d0_contDiffOn hU hf
  have hd1 : DifferentiableOn ℝ (d1 f) U := d1_contDiffOn hU hf
  let e8 : (Euc 4 × Euc 4) ≃L[ℝ] Euc 8 := prodEucEquiv (rfl : 4 + 4 = 8)
  -- Chart 1 (`7 < 8`): `z = (x, t, w) ∈ U × ℝ × Euc 4 ↦ (w - ∂₀ f x, t • w - ∂₁ f x)`
  let S₁ : Set (Euc 7) := {z | slice2 0 (by omega) z ∈ U}
  let Φ₁ : Euc 7 → Euc 8 := fun z =>
    let x := slice2 0 (by omega) z
    let t := coord1 ⟨2, by omega⟩ z
    let w := slice4 3 (by omega) z
    e8 (w - d0 f x, t • w - d1 f x)
  have hΦ₁_diff : DifferentiableOn ℝ Φ₁ S₁ := by
    have hx : DifferentiableOn ℝ (fun z : Euc 7 => slice2 0 (by omega) z) S₁ :=
      (slice2 0 (by omega)).differentiable.differentiableOn
    have ht : DifferentiableOn ℝ (fun z : Euc 7 => coord1 ⟨2, by omega⟩ z) S₁ :=
      (coord1 ⟨2, by omega⟩).differentiable.differentiableOn
    have hw : DifferentiableOn ℝ (fun z : Euc 7 => slice4 3 (by omega) z) S₁ :=
      (slice4 3 (by omega)).differentiable.differentiableOn
    have hd0c : DifferentiableOn ℝ (fun z : Euc 7 => d0 f (slice2 0 (by omega) z)) S₁ :=
      hd0.comp hx (fun _ hz => hz)
    have hd1c : DifferentiableOn ℝ (fun z : Euc 7 => d1 f (slice2 0 (by omega) z)) S₁ :=
      hd1.comp hx (fun _ hz => hz)
    exact e8.toContinuousLinearMap.differentiable.comp_differentiableOn
      ((hw.sub hd0c).prodMk ((ht.smul hw).sub hd1c))
  -- Chart 2 (`6 < 8`): `z = (x, w) ∈ U × Euc 4 ↦ (-∂₀ f x, w)`
  let S₂ : Set (Euc 6) := {z | slice2 0 (by omega) z ∈ U}
  let Φ₂ : Euc 6 → Euc 8 := fun z =>
    let x := slice2 0 (by omega) z
    let w := slice4 2 (by omega) z
    e8 (-d0 f x, w)
  have hΦ₂_diff : DifferentiableOn ℝ Φ₂ S₂ := by
    have hx : DifferentiableOn ℝ (fun z : Euc 6 => slice2 0 (by omega) z) S₂ :=
      (slice2 0 (by omega)).differentiable.differentiableOn
    have hw : DifferentiableOn ℝ (fun z : Euc 6 => slice4 2 (by omega) z) S₂ :=
      (slice4 2 (by omega)).differentiable.differentiableOn
    have hd0c : DifferentiableOn ℝ (fun z : Euc 6 => d0 f (slice2 0 (by omega) z)) S₂ :=
      hd0.comp hx (fun _ hz => hz)
    exact e8.toContinuousLinearMap.differentiable.comp_differentiableOn
      (hd0c.neg.prodMk hw)
  have hzero : volume (Φ₁ '' S₁ ∪ Φ₂ '' S₂) = 0 :=
    measure_union_null
      (volume_image_eq_zero_of_lt (by norm_num : 7 < 8) hΦ₁_diff)
      (volume_image_eq_zero_of_lt (by norm_num : 6 < 8) hΦ₂_diff)
  have hball_ne : volume (Metric.ball (0 : Euc 8) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc 8) ε ⊆ Φ₁ '' S₁ ∪ Φ₂ '' S₂ := fun hsub =>
    hball_ne (measure_mono_null hsub hzero)
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot_sub
  let v₀ : Euc 4 := projLeft (rfl : 4 + 4 = 8) y
  let v₁ : Euc 4 := projRight (rfl : 4 + 4 = 8) y
  have hy_norm : ‖y‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
  have hv₀_eq_s : v₀ = slice4 0 (by omega) y := by
    ext i; exact congrArg (fun j : Fin 8 => y j) (Fin.ext (by simp))
  have hv₁_eq_s : v₁ = slice4 4 (by omega) y := by
    ext i; exact congrArg (fun j : Fin 8 => y j) (Fin.ext (by simp [add_comm]))
  have hy_eq : e8 (v₀, v₁) = y := prodEucEquiv_projLeft_projRight (rfl : 4 + 4 = 8) y
  refine ⟨v₀, v₁, lt_of_le_of_lt (hv₀_eq_s ▸ norm_slice4_le 0 (by omega) y) hy_norm,
    lt_of_le_of_lt (hv₁_eq_s ▸ norm_slice4_le 4 (by omega) y) hy_norm, ?_⟩
  intro x hxU
  have hfx : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  rw [injective_iff_map_eq_zero]
  intro h hh0
  by_contra hne
  have hcomb : (h 0) • (d0 f x + v₀) + (h 1) • (d1 f x + v₁) = 0 := by
    rw [← fderiv_linPert24_e0 hfx, ← fderiv_linPert24_e1 hfx, ← linearMap_2_4_apply, hh0]
  apply hy_not
  by_cases hb : h 1 = 0
  · -- Case 2: `h 1 = 0` so `h 0 ≠ 0`, hence `d0 f x + v₀ = 0`, so `v₀ = -d0 f x`!
    have ha : h 0 ≠ 0 := fun ha0 => hne (by ext i; fin_cases i <;> assumption)
    rw [hb, zero_smul, add_zero] at hcomb
    have hv0_eq : v₀ = -d0 f x := eq_neg_of_add_eq_zero_right (smul_eq_zero.mp hcomb |>.resolve_left ha)
    refine Or.inr ⟨WithLp.toLp 2 (fun k : Fin 6 =>
      if hk : k.1 < 2 then x ⟨k.1, hk⟩ else v₁ ⟨k.1 - 2, by omega⟩), ?_, ?_⟩
    · have hxEq : slice2 0 (by omega) (WithLp.toLp 2 (fun k : Fin 6 =>
          if hk : k.1 < 2 then x ⟨k.1, hk⟩ else v₁ ⟨k.1 - 2, by omega⟩)) = x := by
        ext i; fin_cases i <;> rfl
      change slice2 0 (by omega) _ ∈ U
      rwa [hxEq]
    · have hxEq : slice2 0 (by omega) (WithLp.toLp 2 (fun k : Fin 6 =>
          if hk : k.1 < 2 then x ⟨k.1, hk⟩ else v₁ ⟨k.1 - 2, by omega⟩)) = x := by
        ext i; fin_cases i <;> rfl
      have hwEq : slice4 2 (by omega) (WithLp.toLp 2 (fun k : Fin 6 =>
          if hk : k.1 < 2 then x ⟨k.1, hk⟩ else v₁ ⟨k.1 - 2, by omega⟩)) = v₁ := by
        ext i; fin_cases i <;> rfl
      dsimp only [Φ₂]
      rw [hxEq, hwEq, ← hv0_eq, hy_eq]
  · -- Case 1: `h 1 ≠ 0`, set `t = -(h 0) / (h 1)` and `w = d0 f x + v₀`!
    let t : ℝ := -(h 0) / (h 1)
    let w : Euc 4 := d0 f x + v₀
    have hv0_eq : w - d0 f x = v₀ := add_sub_cancel_left (d0 f x) v₀
    have hv1_eq : t • w - d1 f x = v₁ := by
      have h1 : (h 1) • (d1 f x + v₁) = -(h 0) • w := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hcomb
      have h2 : d1 f x + v₁ = t • w := by
        dsimp only [t]
        rw [div_eq_inv_mul, mul_smul, ← h1, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hb, one_smul]
      rw [← h2, add_sub_cancel_left]
    let z : Euc 7 := WithLp.toLp 2 (fun k : Fin 7 =>
      if h0 : k.1 < 2 then x ⟨k.1, h0⟩
      else if h2 : k.1 = 2 then t
      else w ⟨k.1 - 3, by omega⟩)
    have hxEq : slice2 0 (by omega) z = x := by ext i; fin_cases i <;> rfl
    have htEq : coord1 ⟨2, by omega⟩ z = t := rfl
    have hwEq : slice4 3 (by omega) z = w := by ext i; fin_cases i <;> rfl
    refine Or.inl ⟨z, ?_, ?_⟩
    · change slice2 0 (by omega) z ∈ U
      rwa [hxEq]
    · dsimp only [Φ₁]
      rw [hxEq, htEq, hwEq, hv0_eq, hv1_eq, hy_eq]

end ImmersionPerturbation

/-! ## Part 2 — Open `C¹`-Stability of Immersions on Compact Subsets -/

section ImmersionStability

/-- **Open `C¹`-Stability of Immersions on Compact Subsets**:
If `f : Euc 2 → Euc 4` is a `C¹` immersion on an open `U ⊇ K` (compact), then there exists
`η > 0` such that ANY map `g : Euc 2 → Euc 4` with `∀ x ∈ K, ‖fderiv ℝ g x - fderiv ℝ f x‖ < η`
is STILL an immersion at EVERY point `x ∈ K`! -/
theorem exists_c1_margin_immersion_2_4
    {f : Euc 2 → Euc 4} {U K : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ f x))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : Euc 2 → Euc 4,
      (∀ x ∈ K, ‖fderiv ℝ g x - fderiv ℝ f x‖ < η) →
      ∀ x ∈ K, Function.Injective (fderiv ℝ g x) := by
  by_cases hKne : K.Nonempty
  · let S : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1
    have hS_cpt : IsCompact S := isCompact_sphere (0 : Euc 2) 1
    have hS_ne : S.Nonempty := ⟨e2_0, by simp [S, e2_0, PiLp.norm_single]⟩
    have hKS_cpt : IsCompact (K ×ˢ S) := hK.prod hS_cpt
    have hfd_cont : ContinuousOn (fderiv ℝ f) K :=
      (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
    let φ : Euc 2 × Euc 2 → ℝ := fun p => ‖fderiv ℝ f p.1 p.2‖
    have hφ_cont : ContinuousOn φ (K ×ˢ S) :=
      continuous_norm.comp_continuousOn
        ((hfd_cont.comp continuous_fst.continuousOn (fun _ hp => (by exact hp.1))).clm_apply
          continuous_snd.continuousOn)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hKS_cpt.exists_isMinOn (hKne.prod hS_ne) hφ_cont
    have hm_pos : 0 < φ p₀ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hp0_zero : p₀.2 = 0 := (injective_iff_map_eq_zero _).mp (himm p₀.1 (hKU hp₀.1)) p₀.2 h0
      have h1 : ‖p₀.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp₀.2
      rw [hp0_zero, norm_zero] at h1
      norm_num at h1
    refine ⟨φ p₀, hm_pos, fun g hg x hxK => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro h hh0
    by_contra hne
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    let u : Euc 2 := ‖h‖⁻¹ • h
    have hu_S : u ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    have hgu0 : fderiv ℝ g x u = 0 := by
      dsimp only [u]; rw [map_smul, hh0, smul_zero]
    have hge : φ p₀ ≤ φ (x, u) := hp₀_min ⟨hxK, hu_S⟩
    change φ p₀ ≤ ‖fderiv ℝ f x u‖ at hge
    have hle : ‖fderiv ℝ f x u‖ ≤ ‖fderiv ℝ g x - fderiv ℝ f x‖ * ‖u‖ := by
      have h1 : fderiv ℝ f x u = -((fderiv ℝ g x - fderiv ℝ f x) u) := by
        rw [sub_apply, hgu0, zero_sub, neg_neg]
      rw [h1, norm_neg]
      exact ContinuousLinearMap.le_opNorm _ u
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_S
    rw [hu1, mul_one] at hle
    linarith [hg x hxK]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun _ _ x hx => False.elim (by rw [hKne] at hx; exact hx)⟩

end ImmersionStability

/-! ## Part 3 — Whitney 4D Generic Self-Transverse Double-Point Theorem (`27 < 28` Sard!) -/

section GenericSelfTransverse4D

/-- The 7-vector cubic Hermite perturbation polynomial `P(w, x)` for `w ∈ Euc 28`:
`x₀ • v₀ + x₁ • v₁ + x₀² • q₀ + (x₀ x₁) • q₁ + x₁² • q₂ + x₀³ • c₀ + x₁³ • c₁`. -/
def cubicPert24 (w : Euc 28) (x : Euc 2) : Euc 4 :=
  (x 0) • slice4 0 (by omega) w +
  (x 1) • slice4 4 (by omega) w +
  (x 0 ^ 2) • slice4 8 (by omega) w +
  (x 0 * x 1) • slice4 12 (by omega) w +
  (x 1 ^ 2) • slice4 16 (by omega) w +
  (x 0 ^ 3) • slice4 20 (by omega) w +
  (x 1 ^ 3) • slice4 24 (by omega) w

private lemma contDiff_cubicPert24 (w : Euc 28) : ContDiff ℝ ∞ (cubicPert24 w) := by
  have hx0 : ContDiff ℝ ∞ (fun x : Euc 2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : Euc 2 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((((((hx0.smul contDiff_const).add (hx1.smul contDiff_const)).add
    ((hx0.pow 2).smul contDiff_const)).add
    ((hx0.mul hx1).smul contDiff_const)).add
    ((hx1.pow 2).smul contDiff_const)).add
    ((hx0.pow 3).smul contDiff_const)).add
    ((hx1.pow 3).smul contDiff_const)

private lemma hasFDerivAt_cubicPert24 (w : Euc 28) (x : Euc 2) :
    HasFDerivAt (cubicPert24 w)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (slice4 0 (by omega) w + (2 * x 0) • slice4 8 (by omega) w +
            (x 1) • slice4 12 (by omega) w + (3 * x 0 ^ 2) • slice4 20 (by omega) w) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (slice4 4 (by omega) w + (x 0) • slice4 12 (by omega) w +
            (2 * x 1) • slice4 16 (by omega) w + (3 * x 1 ^ 2) • slice4 24 (by omega) w)) x := by
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : Euc 2 => y 0) p0 x := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : Euc 2 => y 1) p1 x := p1.hasFDerivAt
  have hv0 := h0.smul_const (slice4 0 (by omega) w)
  have hv1 := h1.smul_const (slice4 4 (by omega) w)
  have hq0 : HasFDerivAt (fun y : Euc 2 => (y 0 ^ 2) • slice4 8 (by omega) w)
      (((2 * x 0) • p0).smulRight (slice4 8 (by omega) w)) x := by
    have hsq : HasFDerivAt (fun y : Euc 2 => y 0 ^ 2) ((2 * x 0) • p0) x := by
      have hm : HasFDerivAt (fun y : Euc 2 => y 0 ^ 2) ((x 0) • p0 + (x 0) • p0) x :=
        (h0.mul h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (y 0))
      refine hm.congr_fderiv ?_
      ext u; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    exact hsq.smul_const (slice4 8 (by omega) w)
  have hq1 : HasFDerivAt (fun y : Euc 2 => (y 0 * y 1) • slice4 12 (by omega) w)
      (((x 0) • p1 + (x 1) • p0).smulRight (slice4 12 (by omega) w)) x :=
    (h0.mul h1).smul_const (slice4 12 (by omega) w)
  have hq2 : HasFDerivAt (fun y : Euc 2 => (y 1 ^ 2) • slice4 16 (by omega) w)
      (((2 * x 1) • p1).smulRight (slice4 16 (by omega) w)) x := by
    have hsq : HasFDerivAt (fun y : Euc 2 => y 1 ^ 2) ((2 * x 1) • p1) x := by
      have hm : HasFDerivAt (fun y : Euc 2 => y 1 ^ 2) ((x 1) • p1 + (x 1) • p1) x :=
        (h1.mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (y 1))
      refine hm.congr_fderiv ?_
      ext u; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    exact hsq.smul_const (slice4 16 (by omega) w)
  have hc0 : HasFDerivAt (fun y : Euc 2 => (y 0 ^ 3) • slice4 20 (by omega) w)
      (((3 * x 0 ^ 2) • p0).smulRight (slice4 20 (by omega) w)) x := by
    have hcb : HasFDerivAt (fun y : Euc 2 => y 0 ^ 3) ((3 * x 0 ^ 2) • p0) x := by
      have hm : HasFDerivAt (fun y : Euc 2 => y 0 ^ 3)
          ((x 0 * x 0) • p0 + (x 0) • ((x 0) • p0 + (x 0) • p0)) x :=
        ((h0.mul h0).mul h0).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by change y 0 ^ 3 = (y 0 * y 0) * y 0; ring)
      refine hm.congr_fderiv ?_
      ext u; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    exact hcb.smul_const (slice4 20 (by omega) w)
  have hc1 : HasFDerivAt (fun y : Euc 2 => (y 1 ^ 3) • slice4 24 (by omega) w)
      (((3 * x 1 ^ 2) • p1).smulRight (slice4 24 (by omega) w)) x := by
    have hcb : HasFDerivAt (fun y : Euc 2 => y 1 ^ 3) ((3 * x 1 ^ 2) • p1) x := by
      have hm : HasFDerivAt (fun y : Euc 2 => y 1 ^ 3)
          ((x 1 * x 1) • p1 + (x 1) • ((x 1) • p1 + (x 1) • p1)) x :=
        ((h1.mul h1).mul h1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by change y 1 ^ 3 = (y 1 * y 1) * y 1; ring)
      refine hm.congr_fderiv ?_
      ext u; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    exact hcb.smul_const (slice4 24 (by omega) w)
  have hsum := (((((hv0.add hv1).add hq0).add hq1).add hq2).add hc0).add hc1
  refine hsum.congr_fderiv ?_
  ext u i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, p0, p1]
  ring

private lemma fderiv_cubicPert24_e0 (w : Euc 28) (x : Euc 2) :
    fderiv ℝ (cubicPert24 w) x e2_0 =
      slice4 0 (by omega) w + (2 * x 0) • slice4 8 (by omega) w +
      (x 1) • slice4 12 (by omega) w + (3 * x 0 ^ 2) • slice4 20 (by omega) w := by
  rw [(hasFDerivAt_cubicPert24 w x).fderiv]
  simp [e2_0, EuclideanSpace.single]

private lemma fderiv_cubicPert24_e1 (w : Euc 28) (x : Euc 2) :
    fderiv ℝ (cubicPert24 w) x e2_1 =
      slice4 4 (by omega) w + (x 0) • slice4 12 (by omega) w +
      (2 * x 1) • slice4 16 (by omega) w + (3 * x 1 ^ 2) • slice4 24 (by omega) w := by
  rw [(hasFDerivAt_cubicPert24 w x).fderiv]
  simp [e2_1, EuclideanSpace.single]

/-- **Exact Closed-Form Cubic Hermite Inversion Along Coordinate `0` (`x 0 ≠ y 0`)**:
Given `x, y : Euc 2` with `h := y 0 - x 0 ≠ 0`, free parameters `q2, c1 : Euc 4`, and prescribed
target values `(Δ, A0, A1, B0, B1)` for `(P(y) - P(x), ∂₀P(x), ∂₁P(x), ∂₀P(y), ∂₁P(y))`, returns
the UNIQUE `w ∈ Euc 28` realizing them! -/
private def hermiteSolve0 (x y : Euc 2) (q2 c1 Δ A0 A1 B0 B1 : Euc 4) : Euc 28 :=
  let h : ℝ := y 0 - x 0
  let q1 : Euc 4 := h⁻¹ • (B1 - A1 - (2 * (y 1 - x 1)) • q2 - (3 * (y 1 ^ 2 - x 1 ^ 2)) • c1)
  let v1 : Euc 4 := A1 - (x 0) • q1 - (2 * x 1) • q2 - (3 * x 1 ^ 2) • c1
  let R1 : Euc 4 := A0 - (x 1) • q1
  let R2 : Euc 4 := B0 - (y 1) • q1
  let R3 : Euc 4 := Δ - (y 1 - x 1) • v1 - (y 0 * y 1 - x 0 * x 1) • q1 -
    (y 1 ^ 2 - x 1 ^ 2) • q2 - (y 1 ^ 3 - x 1 ^ 3) • c1
  let c0 : Euc 4 := (h ^ 2)⁻¹ • (R1 + R2 - (2 * h⁻¹) • R3)
  let q0 : Euc 4 := (2 : ℝ)⁻¹ • (h⁻¹ • (R2 - R1) - (3 * (x 0 + y 0)) • c0)
  let v0 : Euc 4 := R1 - (2 * x 0) • q0 - (3 * x 0 ^ 2) • c0
  pack7x4 v0 v1 q0 q1 q2 c0 c1

/-- Exact uniqueness identity: whenever `y 0 ≠ x 0`, `hermiteSolve0` recovers `w` IDENTICALLY from
`(P(y) - P(x), ∂₀P(x), ∂₁P(x), ∂₀P(y), ∂₁P(y))` and `(q2, c1)`! -/
private lemma hermiteSolve0_recover (w : Euc 28) (x y : Euc 2) (hne : y 0 ≠ x 0) :
    hermiteSolve0 x y (slice4 16 (by omega) w) (slice4 24 (by omega) w)
      (cubicPert24 w y - cubicPert24 w x)
      (fderiv ℝ (cubicPert24 w) x e2_0) (fderiv ℝ (cubicPert24 w) x e2_1)
      (fderiv ℝ (cubicPert24 w) y e2_0) (fderiv ℝ (cubicPert24 w) y e2_1) = w := by
  have hh : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hne
  have hh2 : (y 0 - x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hh
  let v0 := slice4 0 (by omega) w
  let v1 := slice4 4 (by omega) w
  let q0 := slice4 8 (by omega) w
  let q1 := slice4 12 (by omega) w
  let q2 := slice4 16 (by omega) w
  let c0 := slice4 20 (by omega) w
  let c1 := slice4 24 (by omega) w
  have hA0 : fderiv ℝ (cubicPert24 w) x e2_0 = v0 + (2 * x 0) • q0 + (x 1) • q1 + (3 * x 0 ^ 2) • c0 :=
    fderiv_cubicPert24_e0 w x
  have hA1 : fderiv ℝ (cubicPert24 w) x e2_1 = v1 + (x 0) • q1 + (2 * x 1) • q2 + (3 * x 1 ^ 2) • c1 :=
    fderiv_cubicPert24_e1 w x
  have hB0 : fderiv ℝ (cubicPert24 w) y e2_0 = v0 + (2 * y 0) • q0 + (y 1) • q1 + (3 * y 0 ^ 2) • c0 :=
    fderiv_cubicPert24_e0 w y
  have hB1 : fderiv ℝ (cubicPert24 w) y e2_1 = v1 + (y 0) • q1 + (2 * y 1) • q2 + (3 * y 1 ^ 2) • c1 :=
    fderiv_cubicPert24_e1 w y
  have hq1_eq : (y 0 - x 0)⁻¹ • (fderiv ℝ (cubicPert24 w) y e2_1 - fderiv ℝ (cubicPert24 w) x e2_1 -
      (2 * (y 1 - x 1)) • q2 - (3 * (y 1 ^ 2 - x 1 ^ 2)) • c1) = q1 := by
    rw [hB1, hA1]
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hh]; ring
  have hv1_eq : fderiv ℝ (cubicPert24 w) x e2_1 - (x 0) • q1 - (2 * x 1) • q2 - (3 * x 1 ^ 2) • c1 = v1 := by
    rw [hA1]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hR1 : fderiv ℝ (cubicPert24 w) x e2_0 - (x 1) • q1 = v0 + (2 * x 0) • q0 + (3 * x 0 ^ 2) • c0 := by
    rw [hA0]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hR2 : fderiv ℝ (cubicPert24 w) y e2_0 - (y 1) • q1 = v0 + (2 * y 0) • q0 + (3 * y 0 ^ 2) • c0 := by
    rw [hB0]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hR3 : (cubicPert24 w y - cubicPert24 w x) - (y 1 - x 1) • v1 -
      (y 0 * y 1 - x 0 * x 1) • q1 - (y 1 ^ 2 - x 1 ^ 2) • q2 - (y 1 ^ 3 - x 1 ^ 3) • c1 =
      (y 0 - x 0) • v0 + (y 0 ^ 2 - x 0 ^ 2) • q0 + (y 0 ^ 3 - x 0 ^ 3) • c0 := by
    unfold cubicPert24
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      v0, v1, q0, q1, q2, c0, c1]; ring
  have hc0_eq : ((y 0 - x 0) ^ 2)⁻¹ • ((v0 + (2 * x 0) • q0 + (3 * x 0 ^ 2) • c0) +
      (v0 + (2 * y 0) • q0 + (3 * y 0 ^ 2) • c0) -
      (2 * (y 0 - x 0)⁻¹) • ((y 0 - x 0) • v0 + (y 0 ^ 2 - x 0 ^ 2) • q0 + (y 0 ^ 3 - x 0 ^ 3) • c0)) = c0 := by
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hh, hh2]; ring
  have hq0_eq : (2 : ℝ)⁻¹ • ((y 0 - x 0)⁻¹ • ((v0 + (2 * y 0) • q0 + (3 * y 0 ^ 2) • c0) -
      (v0 + (2 * x 0) • q0 + (3 * x 0 ^ 2) • c0)) - (3 * (x 0 + y 0)) • c0) = q0 := by
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hh]; ring
  have hv0_eq : (v0 + (2 * x 0) • q0 + (3 * x 0 ^ 2) • c0) - (2 * x 0) • q0 - (3 * x 0 ^ 2) • c0 = v0 := by
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  dsimp only [hermiteSolve0]
  rw [hq1_eq, hv1_eq, hR1, hR2, hR3, hc0_eq, hq0_eq, hv0_eq]
  exact pack7x4_slices w

/-- Symmetric exact cubic Hermite inversion along coordinate `1` (`y 1 ≠ x 1`)! -/
private def hermiteSolve1 (x y : Euc 2) (q0 c0 Δ A0 A1 B0 B1 : Euc 4) : Euc 28 :=
  let h : ℝ := y 1 - x 1
  let q1 : Euc 4 := h⁻¹ • (B0 - A0 - (2 * (y 0 - x 0)) • q0 - (3 * (y 0 ^ 2 - x 0 ^ 2)) • c0)
  let v0 : Euc 4 := A0 - (x 1) • q1 - (2 * x 0) • q0 - (3 * x 0 ^ 2) • c0
  let R1 : Euc 4 := A1 - (x 0) • q1
  let R2 : Euc 4 := B1 - (y 0) • q1
  let R3 : Euc 4 := Δ - (y 0 - x 0) • v0 - (y 0 * y 1 - x 0 * x 1) • q1 -
    (y 0 ^ 2 - x 0 ^ 2) • q0 - (y 0 ^ 3 - x 0 ^ 3) • c0
  let c1 : Euc 4 := (h ^ 2)⁻¹ • (R1 + R2 - (2 * h⁻¹) • R3)
  let q2 : Euc 4 := (2 : ℝ)⁻¹ • (h⁻¹ • (R2 - R1) - (3 * (x 1 + y 1)) • c1)
  let v1 : Euc 4 := R1 - (2 * x 1) • q2 - (3 * x 1 ^ 2) • c1
  pack7x4 v0 v1 q0 q1 q2 c0 c1

private lemma hermiteSolve1_recover (w : Euc 28) (x y : Euc 2) (hne : y 1 ≠ x 1) :
    hermiteSolve1 x y (slice4 8 (by omega) w) (slice4 20 (by omega) w)
      (cubicPert24 w y - cubicPert24 w x)
      (fderiv ℝ (cubicPert24 w) x e2_0) (fderiv ℝ (cubicPert24 w) x e2_1)
      (fderiv ℝ (cubicPert24 w) y e2_0) (fderiv ℝ (cubicPert24 w) y e2_1) = w := by
  have hh : y 1 - x 1 ≠ 0 := sub_ne_zero.mpr hne
  have hh2 : (y 1 - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hh
  let v0 := slice4 0 (by omega) w
  let v1 := slice4 4 (by omega) w
  let q0 := slice4 8 (by omega) w
  let q1 := slice4 12 (by omega) w
  let q2 := slice4 16 (by omega) w
  let c0 := slice4 20 (by omega) w
  let c1 := slice4 24 (by omega) w
  have hA0 : fderiv ℝ (cubicPert24 w) x e2_0 = v0 + (2 * x 0) • q0 + (x 1) • q1 + (3 * x 0 ^ 2) • c0 :=
    fderiv_cubicPert24_e0 w x
  have hA1 : fderiv ℝ (cubicPert24 w) x e2_1 = v1 + (x 0) • q1 + (2 * x 1) • q2 + (3 * x 1 ^ 2) • c1 :=
    fderiv_cubicPert24_e1 w x
  have hB0 : fderiv ℝ (cubicPert24 w) y e2_0 = v0 + (2 * y 0) • q0 + (y 1) • q1 + (3 * y 0 ^ 2) • c0 :=
    fderiv_cubicPert24_e0 w y
  have hB1 : fderiv ℝ (cubicPert24 w) y e2_1 = v1 + (y 0) • q1 + (2 * y 1) • q2 + (3 * y 1 ^ 2) • c1 :=
    fderiv_cubicPert24_e1 w y
  have hq1_eq : (y 1 - x 1)⁻¹ • (fderiv ℝ (cubicPert24 w) y e2_0 - fderiv ℝ (cubicPert24 w) x e2_0 -
      (2 * (y 0 - x 0)) • q0 - (3 * (y 0 ^ 2 - x 0 ^ 2)) • c0) = q1 := by
    rw [hB0, hA0]
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hh]; ring
  have hv0_eq : fderiv ℝ (cubicPert24 w) x e2_0 - (x 1) • q1 - (2 * x 0) • q0 - (3 * x 0 ^ 2) • c0 = v0 := by
    rw [hA0]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hR1 : fderiv ℝ (cubicPert24 w) x e2_1 - (x 0) • q1 = v1 + (2 * x 1) • q2 + (3 * x 1 ^ 2) • c1 := by
    rw [hA1]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hR2 : fderiv ℝ (cubicPert24 w) y e2_1 - (y 0) • q1 = v1 + (2 * y 1) • q2 + (3 * y 1 ^ 2) • c1 := by
    rw [hB1]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hR3 : (cubicPert24 w y - cubicPert24 w x) - (y 0 - x 0) • v0 -
      (y 0 * y 1 - x 0 * x 1) • q1 - (y 0 ^ 2 - x 0 ^ 2) • q0 - (y 0 ^ 3 - x 0 ^ 3) • c0 =
      (y 1 - x 1) • v1 + (y 1 ^ 2 - x 1 ^ 2) • q2 + (y 1 ^ 3 - x 1 ^ 3) • c1 := by
    unfold cubicPert24
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      v0, v1, q0, q1, q2, c0, c1]; ring
  have hc1_eq : ((y 1 - x 1) ^ 2)⁻¹ • ((v1 + (2 * x 1) • q2 + (3 * x 1 ^ 2) • c1) +
      (v1 + (2 * y 1) • q2 + (3 * y 1 ^ 2) • c1) -
      (2 * (y 1 - x 1)⁻¹) • ((y 1 - x 1) • v1 + (y 1 ^ 2 - x 1 ^ 2) • q2 + (y 1 ^ 3 - x 1 ^ 3) • c1)) = c1 := by
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hh, hh2]; ring
  have hq2_eq : (2 : ℝ)⁻¹ • ((y 1 - x 1)⁻¹ • ((v1 + (2 * y 1) • q2 + (3 * y 1 ^ 2) • c1) -
      (v1 + (2 * x 1) • q2 + (3 * x 1 ^ 2) • c1)) - (3 * (x 1 + y 1)) • c1) = q2 := by
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hh]; ring
  have hv1_eq : (v1 + (2 * x 1) • q2 + (3 * x 1 ^ 2) • c1) - (2 * x 1) • q2 - (3 * x 1 ^ 2) • c1 = v1 := by
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  dsimp only [hermiteSolve1]
  rw [hq1_eq, hv0_eq, hR1, hR2, hR3, hc1_eq, hq2_eq, hv1_eq]
  exact pack7x4_slices w

/-- Linear algebra lemma: if four vectors `u₀, u₁, u₂, u₃ ∈ Euc 4` fail to span `⊤`, then one of
them is a linear combination of the other three! -/
private lemma exists_linComb_of_span_ne_top_4 (u : Fin 4 → Euc 4)
    (h : Submodule.span ℝ (Set.range u) ≠ ⊤) :
    ∃ (k : Fin 4) (t : Fin 3 → ℝ),
      match k with
      | ⟨0, _⟩ => u 0 = t 0 • u 1 + t 1 • u 2 + t 2 • u 3
      | ⟨1, _⟩ => u 1 = t 0 • u 0 + t 1 • u 2 + t 2 • u 3
      | ⟨2, _⟩ => u 2 = t 0 • u 0 + t 1 • u 1 + t 2 • u 3
      | ⟨3, _⟩ => u 3 = t 0 • u 0 + t 1 • u 1 + t 2 • u 2 := by
  have hnot_li : ¬ LinearIndependent ℝ u := by
    intro hli
    have hcard : Module.finrank ℝ (Euc 4) = Fintype.card (Fin 4) := by simp
    exact h (hli.span_eq_top_of_card_eq_finrank hcard.symm)
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hsum, ⟨k, hk⟩⟩ := hnot_li
  have hsum4 : c 0 • u 0 + c 1 • u 1 + c 2 • u 2 + c 3 • u 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  fin_cases k
  · change c 0 ≠ 0 at hk
    refine ⟨⟨0, by omega⟩, ![-c 1 / c 0, -c 2 / c 0, -c 3 / c 0], ?_⟩
    have h0 : c 0 • u 0 = -(c 1 • u 1 + c 2 • u 2 + c 3 • u 3) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ← add_assoc]; exact hsum4)
    have h1 : u 0 = (c 0)⁻¹ • (-(c 1 • u 1 + c 2 • u 2 + c 3 • u 3)) := by
      rw [← inv_smul_smul₀ hk (u 0), h0]
    rw [h1]; ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hk]; ring
  · change c 1 ≠ 0 at hk
    refine ⟨⟨1, by omega⟩, ![-c 0 / c 1, -c 2 / c 1, -c 3 / c 1], ?_⟩
    have h0 : c 1 • u 1 = -(c 0 • u 0 + c 2 • u 2 + c 3 • u 3) :=
      eq_neg_of_add_eq_zero_left (by
        have : c 1 • u 1 + (c 0 • u 0 + c 2 • u 2 + c 3 • u 3) =
            c 0 • u 0 + c 1 • u 1 + c 2 • u 2 + c 3 • u 3 := by abel
        rw [this]; exact hsum4)
    have h1 : u 1 = (c 1)⁻¹ • (-(c 0 • u 0 + c 2 • u 2 + c 3 • u 3)) := by
      rw [← inv_smul_smul₀ hk (u 1), h0]
    rw [h1]; ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hk]; ring
  · change c 2 ≠ 0 at hk
    refine ⟨⟨2, by omega⟩, ![-c 0 / c 2, -c 1 / c 2, -c 3 / c 2], ?_⟩
    have h0 : c 2 • u 2 = -(c 0 • u 0 + c 1 • u 1 + c 3 • u 3) :=
      eq_neg_of_add_eq_zero_left (by
        have : c 2 • u 2 + (c 0 • u 0 + c 1 • u 1 + c 3 • u 3) =
            c 0 • u 0 + c 1 • u 1 + c 2 • u 2 + c 3 • u 3 := by abel
        rw [this]; exact hsum4)
    have h1 : u 2 = (c 2)⁻¹ • (-(c 0 • u 0 + c 1 • u 1 + c 3 • u 3)) := by
      rw [← inv_smul_smul₀ hk (u 2), h0]
    rw [h1]; ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hk]; ring
  · change c 3 ≠ 0 at hk
    refine ⟨⟨3, by omega⟩, ![-c 0 / c 3, -c 1 / c 3, -c 2 / c 3], ?_⟩
    have h0 : c 3 • u 3 = -(c 0 • u 0 + c 1 • u 1 + c 2 • u 2) :=
      eq_neg_of_add_eq_zero_left (by
        have : c 3 • u 3 + (c 0 • u 0 + c 1 • u 1 + c 2 • u 2) =
            c 0 • u 0 + c 1 • u 1 + c 2 • u 2 + c 3 • u 3 := by abel
        rw [this]; exact hsum4)
    have h1 : u 3 = (c 3)⁻¹ • (-(c 0 • u 0 + c 1 • u 1 + c 2 • u 2)) := by
      rw [← inv_smul_smul₀ hk (u 3), h0]
    rw [h1]; ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hk]; ring

private lemma span_four_eq_range_sup (L₁ L₂ : Euc 2 →L[ℝ] Euc 4) :
    Submodule.span ℝ (Set.range ![L₁ e2_0, L₁ e2_1, L₂ e2_0, L₂ e2_1]) =
      LinearMap.range L₁.toLinearMap ⊔ LinearMap.range L₂.toLinearMap := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.mem_sup_left ⟨e2_0, rfl⟩
    · exact Submodule.mem_sup_left ⟨e2_1, rfl⟩
    · exact Submodule.mem_sup_right ⟨e2_0, rfl⟩
    · exact Submodule.mem_sup_right ⟨e2_1, rfl⟩
  · refine sup_le ?_ ?_
    · rintro v ⟨h, rfl⟩
      change L₁ h ∈ _
      rw [linearMap_2_4_apply L₁ h]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩))
    · rintro v ⟨h, rfl⟩
      change L₂ h ∈ _
      rw [linearMap_2_4_apply L₂ h]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨3, by omega⟩, rfl⟩))

private lemma differentiableOn_sq {m : ℕ} {S : Set (Euc m)} {f : Euc m → ℝ}
    (hf : DifferentiableOn ℝ f S) : DifferentiableOn ℝ (fun z => f z ^ 2) S :=
  (hf.mul hf).congr fun z _ => sq (f z)

private lemma differentiableOn_cube {m : ℕ} {S : Set (Euc m)} {f : Euc m → ℝ}
    (hf : DifferentiableOn ℝ f S) : DifferentiableOn ℝ (fun z => f z ^ 3) S :=
  ((hf.mul hf).mul hf).congr fun z _ => by change f z ^ 3 = (f z * f z) * f z; ring

/-- Differentiability of `hermiteSolve0` on any set where `y 0 ≠ x 0`. -/
private lemma hermiteSolve0_differentiableOn {m : ℕ} {S : Set (Euc m)}
    {x y : Euc m → Euc 2} {q2 c1 Δ A0 A1 B0 B1 : Euc m → Euc 4}
    (hx : DifferentiableOn ℝ x S) (hy : DifferentiableOn ℝ y S)
    (hne : ∀ z ∈ S, y z 0 ≠ x z 0)
    (hq2 : DifferentiableOn ℝ q2 S) (hc1 : DifferentiableOn ℝ c1 S)
    (hΔ : DifferentiableOn ℝ Δ S)
    (hA0 : DifferentiableOn ℝ A0 S) (hA1 : DifferentiableOn ℝ A1 S)
    (hB0 : DifferentiableOn ℝ B0 S) (hB1 : DifferentiableOn ℝ B1 S) :
    DifferentiableOn ℝ
      (fun z => hermiteSolve0 (x z) (y z) (q2 z) (c1 z) (Δ z) (A0 z) (A1 z) (B0 z) (B1 z)) S := by
  have hx0 : DifferentiableOn ℝ (fun z => x z 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.comp_differentiableOn hx
  have hx1 : DifferentiableOn ℝ (fun z => x z 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable.comp_differentiableOn hx
  have hy0 : DifferentiableOn ℝ (fun z => y z 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.comp_differentiableOn hy
  have hy1 : DifferentiableOn ℝ (fun z => y z 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable.comp_differentiableOn hy
  have hh : DifferentiableOn ℝ (fun z => y z 0 - x z 0) S := hy0.sub hx0
  have hh_ne : ∀ z ∈ S, y z 0 - x z 0 ≠ 0 := fun z hz => sub_ne_zero.mpr (hne z hz)
  have hh_inv : DifferentiableOn ℝ (fun z => (y z 0 - x z 0)⁻¹) S := hh.inv hh_ne
  have hh2_inv : DifferentiableOn ℝ (fun z => ((y z 0 - x z 0) ^ 2)⁻¹) S :=
    (differentiableOn_sq hh).inv fun z hz => pow_ne_zero 2 (hh_ne z hz)
  have hq1 : DifferentiableOn ℝ (fun z => (y z 0 - x z 0)⁻¹ •
      (B1 z - A1 z - (2 * (y z 1 - x z 1)) • q2 z - (3 * (y z 1 ^ 2 - x z 1 ^ 2)) • c1 z)) S :=
    hh_inv.smul (((hB1.sub hA1).sub (((differentiableOn_const (2 : ℝ)).mul (hy1.sub hx1)).smul hq2)).sub
      (((differentiableOn_const (3 : ℝ)).mul ((differentiableOn_sq hy1).sub (differentiableOn_sq hx1))).smul hc1))
  have hv1 : DifferentiableOn ℝ (fun z => A1 z - (x z 0) •
      ((y z 0 - x z 0)⁻¹ •
        (B1 z - A1 z - (2 * (y z 1 - x z 1)) • q2 z - (3 * (y z 1 ^ 2 - x z 1 ^ 2)) • c1 z)) -
      (2 * x z 1) • q2 z - (3 * x z 1 ^ 2) • c1 z) S :=
    ((hA1.sub (hx0.smul hq1)).sub (((differentiableOn_const (2 : ℝ)).mul hx1).smul hq2)).sub
      (((differentiableOn_const (3 : ℝ)).mul (differentiableOn_sq hx1)).smul hc1)
  have hR1 : DifferentiableOn ℝ (fun z => A0 z - (x z 1) •
      ((y z 0 - x z 0)⁻¹ •
        (B1 z - A1 z - (2 * (y z 1 - x z 1)) • q2 z - (3 * (y z 1 ^ 2 - x z 1 ^ 2)) • c1 z))) S :=
    hA0.sub (hx1.smul hq1)
  have hR2 : DifferentiableOn ℝ (fun z => B0 z - (y z 1) •
      ((y z 0 - x z 0)⁻¹ •
        (B1 z - A1 z - (2 * (y z 1 - x z 1)) • q2 z - (3 * (y z 1 ^ 2 - x z 1 ^ 2)) • c1 z))) S :=
    hB0.sub (hy1.smul hq1)
  have hR3 : DifferentiableOn ℝ (fun z => Δ z - (y z 1 - x z 1) •
      (A1 z - (x z 0) •
        ((y z 0 - x z 0)⁻¹ •
          (B1 z - A1 z - (2 * (y z 1 - x z 1)) • q2 z - (3 * (y z 1 ^ 2 - x z 1 ^ 2)) • c1 z)) -
        (2 * x z 1) • q2 z - (3 * x z 1 ^ 2) • c1 z) -
      (y z 0 * y z 1 - x z 0 * x z 1) •
        ((y z 0 - x z 0)⁻¹ •
          (B1 z - A1 z - (2 * (y z 1 - x z 1)) • q2 z - (3 * (y z 1 ^ 2 - x z 1 ^ 2)) • c1 z)) -
      (y z 1 ^ 2 - x z 1 ^ 2) • q2 z - (y z 1 ^ 3 - x z 1 ^ 3) • c1 z) S :=
    (((hΔ.sub ((hy1.sub hx1).smul hv1)).sub (((hy0.mul hy1).sub (hx0.mul hx1)).smul hq1)).sub
      (((differentiableOn_sq hy1).sub (differentiableOn_sq hx1)).smul hq2)).sub
      (((differentiableOn_cube hy1).sub (differentiableOn_cube hx1)).smul hc1)
  have hc0 := hh2_inv.smul ((hR1.add hR2).sub (((differentiableOn_const (2 : ℝ)).mul hh_inv).smul hR3))
  have hq0 := (differentiableOn_const ((2 : ℝ)⁻¹)).smul
    ((hh_inv.smul (hR2.sub hR1)).sub (((differentiableOn_const (3 : ℝ)).mul (hx0.add hy0)).smul hc0))
  have hv0 := (hR1.sub (((differentiableOn_const (2 : ℝ)).mul hx0).smul hq0)).sub
    (((differentiableOn_const (3 : ℝ)).mul (differentiableOn_sq hx0)).smul hc0)
  exact pack7x4_differentiableOn hv0 hv1 hq0 hq1 hq2 hc0 hc1

/-- Differentiability of `hermiteSolve1` on any set where `y 1 ≠ x 1`. -/
private lemma hermiteSolve1_differentiableOn {m : ℕ} {S : Set (Euc m)}
    {x y : Euc m → Euc 2} {q0 c0 Δ A0 A1 B0 B1 : Euc m → Euc 4}
    (hx : DifferentiableOn ℝ x S) (hy : DifferentiableOn ℝ y S)
    (hne : ∀ z ∈ S, y z 1 ≠ x z 1)
    (hq0 : DifferentiableOn ℝ q0 S) (hc0 : DifferentiableOn ℝ c0 S)
    (hΔ : DifferentiableOn ℝ Δ S)
    (hA0 : DifferentiableOn ℝ A0 S) (hA1 : DifferentiableOn ℝ A1 S)
    (hB0 : DifferentiableOn ℝ B0 S) (hB1 : DifferentiableOn ℝ B1 S) :
    DifferentiableOn ℝ
      (fun z => hermiteSolve1 (x z) (y z) (q0 z) (c0 z) (Δ z) (A0 z) (A1 z) (B0 z) (B1 z)) S := by
  have hx0 : DifferentiableOn ℝ (fun z => x z 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.comp_differentiableOn hx
  have hx1 : DifferentiableOn ℝ (fun z => x z 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable.comp_differentiableOn hx
  have hy0 : DifferentiableOn ℝ (fun z => y z 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.comp_differentiableOn hy
  have hy1 : DifferentiableOn ℝ (fun z => y z 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable.comp_differentiableOn hy
  have hh : DifferentiableOn ℝ (fun z => y z 1 - x z 1) S := hy1.sub hx1
  have hh_ne : ∀ z ∈ S, y z 1 - x z 1 ≠ 0 := fun z hz => sub_ne_zero.mpr (hne z hz)
  have hh_inv : DifferentiableOn ℝ (fun z => (y z 1 - x z 1)⁻¹) S := hh.inv hh_ne
  have hh2_inv : DifferentiableOn ℝ (fun z => ((y z 1 - x z 1) ^ 2)⁻¹) S :=
    (differentiableOn_sq hh).inv fun z hz => pow_ne_zero 2 (hh_ne z hz)
  have hq1 := hh_inv.smul (((hB0.sub hA0).sub (((differentiableOn_const (2 : ℝ)).mul (hy0.sub hx0)).smul hq0)).sub
    (((differentiableOn_const (3 : ℝ)).mul ((differentiableOn_sq hy0).sub (differentiableOn_sq hx0))).smul hc0))
  have hv0 := ((hA0.sub (hx1.smul hq1)).sub (((differentiableOn_const (2 : ℝ)).mul hx0).smul hq0)).sub
    (((differentiableOn_const (3 : ℝ)).mul (differentiableOn_sq hx0)).smul hc0)
  have hR1 := hA1.sub (hx0.smul hq1)
  have hR2 := hB1.sub (hy0.smul hq1)
  have hR3 := (((hΔ.sub ((hy0.sub hx0).smul hv0)).sub (((hy0.mul hy1).sub (hx0.mul hx1)).smul hq1)).sub
    (((differentiableOn_sq hy0).sub (differentiableOn_sq hx0)).smul hq0)).sub
    (((differentiableOn_cube hy0).sub (differentiableOn_cube hx0)).smul hc0)
  have hc1 := hh2_inv.smul ((hR1.add hR2).sub (((differentiableOn_const (2 : ℝ)).mul hh_inv).smul hR3))
  have hq2 := (differentiableOn_const ((2 : ℝ)⁻¹)).smul
    ((hh_inv.smul (hR2.sub hR1)).sub (((differentiableOn_const (3 : ℝ)).mul (hx1.add hy1)).smul hc1))
  have hv1 := (hR1.sub (((differentiableOn_const (2 : ℝ)).mul hx1).smul hq2)).sub
    (((differentiableOn_const (3 : ℝ)).mul (differentiableOn_sq hx1)).smul hc1)
  exact pack7x4_differentiableOn hv0 hv1 hq0 hq1 hq2 hc0 hc1

/-- **Whitney 4D Self-Transverse Double-Point Perturbation (`27 < 28` Sard!)**:
For ANY `C²` map `f : Euc 2 → Euc 4` on an open `U ⊆ Euc 2` and ANY `ε > 0`, there exists
`w : Euc 28` with `‖w‖ < ε` such that `g := fun x => f x + cubicPert24 w x` is **SELF-TRANSVERSE
AT EVERY PAIR `(x, y) ∈ U × U` WITH `x ≠ y`** (`IsTransverseAt g g x y`)! -/
theorem exists_small_cubic_self_transverse_perturbation_2_4
    {f : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Euc 28, ‖w‖ < ε ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
        IsTransverseAt (fun z => f z + cubicPert24 w z) (fun z => f z + cubicPert24 w z) x y := by
  have hf_diff : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  have hd0 : DifferentiableOn ℝ (d0 f) U := d0_contDiffOn hU hf
  have hd1 : DifferentiableOn ℝ (d1 f) U := d1_contDiffOn hU hf
  -- Domain `Euc 27`: `x` (0..1), `y` (2..3), `p1` (4..7), `p2` (8..11), `t0,t1,t2` (12..14),
  -- `W0` (15..18), `W1` (19..22), `W2` (23..26).
  let gx : Euc 27 →L[ℝ] Euc 2 := slice2 0 (by omega)
  let gy : Euc 27 →L[ℝ] Euc 2 := slice2 2 (by omega)
  let gp1 : Euc 27 →L[ℝ] Euc 4 := slice4 4 (by omega)
  let gp2 : Euc 27 →L[ℝ] Euc 4 := slice4 8 (by omega)
  let gt0 : Euc 27 →L[ℝ] ℝ := coord1 ⟨12, by omega⟩
  let gt1 : Euc 27 →L[ℝ] ℝ := coord1 ⟨13, by omega⟩
  let gt2 : Euc 27 →L[ℝ] ℝ := coord1 ⟨14, by omega⟩
  let gW0 : Euc 27 →L[ℝ] Euc 4 := slice4 15 (by omega)
  let gW1 : Euc 27 →L[ℝ] Euc 4 := slice4 19 (by omega)
  let gW2 : Euc 27 →L[ℝ] Euc 4 := slice4 23 (by omega)
  let linComb : Euc 27 → Euc 4 := fun z => gt0 z • gW0 z + gt1 z • gW1 z + gt2 z • gW2 z
  -- For `k : Fin 4`, build the 4 dependent tangent tuples `(U0, U1, U2, U3)` where `Uk = linComb`.
  let U0 : Fin 4 → Euc 27 → Euc 4 := fun k z =>
    match k with | ⟨0, _⟩ => linComb z | _ => gW0 z
  let U1 : Fin 4 → Euc 27 → Euc 4 := fun k z =>
    match k with | ⟨0, _⟩ => gW0 z | ⟨1, _⟩ => linComb z | _ => gW1 z
  let U2 : Fin 4 → Euc 27 → Euc 4 := fun k z =>
    match k with | ⟨0, _⟩ => gW1 z | ⟨1, _⟩ => gW1 z | ⟨2, _⟩ => linComb z | ⟨3, _⟩ => gW2 z
  let U3 : Fin 4 → Euc 27 → Euc 4 := fun k z =>
    match k with | ⟨3, _⟩ => linComb z | _ => gW2 z
  let S0 : Set (Euc 27) := {z | gx z ∈ U ∧ gy z ∈ U ∧ gy z 0 ≠ gx z 0}
  let S1 : Set (Euc 27) := {z | gx z ∈ U ∧ gy z ∈ U ∧ gy z 1 ≠ gx z 1}
  let Φ0 : Fin 4 → Euc 27 → Euc 28 := fun k z =>
    hermiteSolve0 (gx z) (gy z) (gp1 z) (gp2 z)
      (f (gx z) - f (gy z))
      (U0 k z - d0 f (gx z)) (U1 k z - d1 f (gx z))
      (U2 k z - d0 f (gy z)) (U3 k z - d1 f (gy z))
  let Φ1 : Fin 4 → Euc 27 → Euc 28 := fun k z =>
    hermiteSolve1 (gx z) (gy z) (gp1 z) (gp2 z)
      (f (gx z) - f (gy z))
      (U0 k z - d0 f (gx z)) (U1 k z - d1 f (gx z))
      (U2 k z - d0 f (gy z)) (U3 k z - d1 f (gy z))
  have hlin_diff : ∀ S : Set (Euc 27), DifferentiableOn ℝ linComb S := fun S =>
    ((gt0.differentiable.differentiableOn.smul gW0.differentiable.differentiableOn).add
      (gt1.differentiable.differentiableOn.smul gW1.differentiable.differentiableOn)).add
      (gt2.differentiable.differentiableOn.smul gW2.differentiable.differentiableOn)
  have hU_diff : ∀ (S : Set (Euc 27)) (k : Fin 4),
      DifferentiableOn ℝ (U0 k) S ∧ DifferentiableOn ℝ (U1 k) S ∧
      DifferentiableOn ℝ (U2 k) S ∧ DifferentiableOn ℝ (U3 k) S := by
    intro S k
    fin_cases k <;> exact ⟨
      by first | exact hlin_diff S | exact gW0.differentiable.differentiableOn,
      by first | exact hlin_diff S | exact gW0.differentiable.differentiableOn | exact gW1.differentiable.differentiableOn,
      by first | exact hlin_diff S | exact gW1.differentiable.differentiableOn | exact gW2.differentiable.differentiableOn,
      by first | exact hlin_diff S | exact gW2.differentiable.differentiableOn⟩
  have hzero0 : ∀ k : Fin 4, volume (Φ0 k '' S0) = 0 := fun k => by
    refine volume_image_eq_zero_of_lt (by norm_num : 27 < 28) ?_
    have hUk := hU_diff S0 k
    exact hermiteSolve0_differentiableOn gx.differentiable.differentiableOn
      gy.differentiable.differentiableOn (fun _ hz => hz.2.2)
      gp1.differentiable.differentiableOn gp2.differentiable.differentiableOn
      ((hf_diff.comp gx.differentiable.differentiableOn (fun _ hz => (by exact hz.1))).sub
        (hf_diff.comp gy.differentiable.differentiableOn (fun _ hz => hz.2.1)))
      (hUk.1.sub (hd0.comp gx.differentiable.differentiableOn (fun _ hz => hz.1)))
      (hUk.2.1.sub (hd1.comp gx.differentiable.differentiableOn (fun _ hz => hz.1)))
      (hUk.2.2.1.sub (hd0.comp gy.differentiable.differentiableOn (fun _ hz => hz.2.1)))
      (hUk.2.2.2.sub (hd1.comp gy.differentiable.differentiableOn (fun _ hz => hz.2.1)))
  have hzero1 : ∀ k : Fin 4, volume (Φ1 k '' S1) = 0 := fun k => by
    refine volume_image_eq_zero_of_lt (by norm_num : 27 < 28) ?_
    have hUk := hU_diff S1 k
    exact hermiteSolve1_differentiableOn gx.differentiable.differentiableOn
      gy.differentiable.differentiableOn (fun _ hz => hz.2.2)
      gp1.differentiable.differentiableOn gp2.differentiable.differentiableOn
      ((hf_diff.comp gx.differentiable.differentiableOn (fun _ hz => (by exact hz.1))).sub
        (hf_diff.comp gy.differentiable.differentiableOn (fun _ hz => hz.2.1)))
      (hUk.1.sub (hd0.comp gx.differentiable.differentiableOn (fun _ hz => hz.1)))
      (hUk.2.1.sub (hd1.comp gx.differentiable.differentiableOn (fun _ hz => hz.1)))
      (hUk.2.2.1.sub (hd0.comp gy.differentiable.differentiableOn (fun _ hz => hz.2.1)))
      (hUk.2.2.2.sub (hd1.comp gy.differentiable.differentiableOn (fun _ hz => hz.2.1)))
  let bad : Set (Euc 28) := (⋃ k : Fin 4, Φ0 k '' S0) ∪ (⋃ k : Fin 4, Φ1 k '' S1)
  have hbad_zero : volume bad = 0 :=
    measure_union_null
      (measure_iUnion_null hzero0)
      (measure_iUnion_null hzero1)
  have hball_ne : volume (Metric.ball (0 : Euc 28) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc 28) ε ⊆ bad := fun hsub =>
    hball_ne (measure_mono_null hsub hbad_zero)
  obtain ⟨w, hw_ball, hw_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hw_ball, ?_⟩
  intro x hxU y hyU hxy hEq
  let g : Euc 2 → Euc 4 := fun z => f z + cubicPert24 w z
  by_contra hnotTop
  have hfx : DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  have hfy : DifferentiableAt ℝ f y := (hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)
  have hpx : DifferentiableAt ℝ (cubicPert24 w) x := (hasFDerivAt_cubicPert24 w x).differentiableAt
  have hpy : DifferentiableAt ℝ (cubicPert24 w) y := (hasFDerivAt_cubicPert24 w y).differentiableAt
  have hdgx : fderiv ℝ g x = fderiv ℝ f x + fderiv ℝ (cubicPert24 w) x := fderiv_add hfx hpx
  have hdgy : fderiv ℝ g y = fderiv ℝ f y + fderiv ℝ (cubicPert24 w) y := fderiv_add hfy hpy
  let u : Fin 4 → Euc 4 := ![fderiv ℝ g x e2_0, fderiv ℝ g x e2_1, fderiv ℝ g y e2_0, fderiv ℝ g y e2_1]
  have hspan_ne : Submodule.span ℝ (Set.range u) ≠ ⊤ := by
    rw [span_four_eq_range_sup]; exact hnotTop
  obtain ⟨k, t, hdep⟩ := exists_linComb_of_span_ne_top_4 u hspan_ne
  -- Pack `(x, y, p1, p2, t0, t1, t2, W0, W1, W2) ∈ Euc 27`!
  let pack27 : Euc 4 → Euc 4 → Euc 4 → Euc 4 → Euc 4 → Euc 27 := fun p1 p2 W0 W1 W2 =>
    WithLp.toLp 2 (fun j : Fin 27 =>
      if h0 : j.1 < 2 then x ⟨j.1, h0⟩
      else if h1 : j.1 < 4 then y ⟨j.1 - 2, by omega⟩
      else if h2 : j.1 < 8 then p1 ⟨j.1 - 4, by omega⟩
      else if h3 : j.1 < 12 then p2 ⟨j.1 - 8, by omega⟩
      else if h4 : j.1 = 12 then t 0
      else if h5 : j.1 = 13 then t 1
      else if h6 : j.1 = 14 then t 2
      else if h7 : j.1 < 19 then W0 ⟨j.1 - 15, by omega⟩
      else if h8 : j.1 < 23 then W1 ⟨j.1 - 19, by omega⟩
      else W2 ⟨j.1 - 23, by omega⟩)
  have hpack : ∀ p1 p2 W0 W1 W2,
      gx (pack27 p1 p2 W0 W1 W2) = x ∧ gy (pack27 p1 p2 W0 W1 W2) = y ∧
      gp1 (pack27 p1 p2 W0 W1 W2) = p1 ∧ gp2 (pack27 p1 p2 W0 W1 W2) = p2 ∧
      gt0 (pack27 p1 p2 W0 W1 W2) = t 0 ∧ gt1 (pack27 p1 p2 W0 W1 W2) = t 1 ∧
      gt2 (pack27 p1 p2 W0 W1 W2) = t 2 ∧
      gW0 (pack27 p1 p2 W0 W1 W2) = W0 ∧ gW1 (pack27 p1 p2 W0 W1 W2) = W1 ∧
      gW2 (pack27 p1 p2 W0 W1 W2) = W2 := fun p1 p2 W0 W1 W2 => by
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  let W0 : Euc 4 := match k with | ⟨0, _⟩ => u 1 | _ => u 0
  let W1 : Euc 4 := match k with | ⟨0, _⟩ => u 2 | ⟨1, _⟩ => u 2 | _ => u 1
  let W2 : Euc 4 := match k with | ⟨3, _⟩ => u 2 | _ => u 3
  have hU_match : ∀ p1 p2,
      let z := pack27 p1 p2 W0 W1 W2
      U0 k z = u 0 ∧ U1 k z = u 1 ∧ U2 k z = u 2 ∧ U3 k z = u 3 := fun p1 p2 => by
    rcases hpack p1 p2 W0 W1 W2 with ⟨_, _, _, _, ht0, ht1, ht2, hW0, hW1, hW2⟩
    fin_cases k
    · dsimp only [U0, U1, U2, U3, linComb, W0, W1, W2] at hdep ⊢
      rw [ht0, ht1, ht2, hW0, hW1, hW2]
      exact ⟨hdep.symm, rfl, rfl, rfl⟩
    · dsimp only [U0, U1, U2, U3, linComb, W0, W1, W2] at hdep ⊢
      rw [ht0, ht1, ht2, hW0, hW1, hW2]
      exact ⟨rfl, hdep.symm, rfl, rfl⟩
    · dsimp only [U0, U1, U2, U3, linComb, W0, W1, W2] at hdep ⊢
      rw [ht0, ht1, ht2, hW0, hW1, hW2]
      exact ⟨rfl, rfl, hdep.symm, rfl⟩
    · dsimp only [U0, U1, U2, U3, linComb, W0, W1, W2] at hdep ⊢
      rw [ht0, ht1, ht2, hW0, hW1, hW2]
      exact ⟨rfl, rfl, rfl, hdep.symm⟩
  have hΔ_eq : f x - f y = cubicPert24 w y - cubicPert24 w x := by
    ext i
    have h1 := congrArg (fun v : Euc 4 => v i) hEq
    simp only [PiLp.sub_apply, PiLp.add_apply] at h1 ⊢
    linarith
  have hu0 : u 0 - d0 f x = fderiv ℝ (cubicPert24 w) x e2_0 := by
    change (fderiv ℝ g x e2_0) - d0 f x = _; rw [hdgx]; simp [d0]
  have hu1 : u 1 - d1 f x = fderiv ℝ (cubicPert24 w) x e2_1 := by
    change (fderiv ℝ g x e2_1) - d1 f x = _; rw [hdgx]; simp [d1]
  have hu2 : u 2 - d0 f y = fderiv ℝ (cubicPert24 w) y e2_0 := by
    change (fderiv ℝ g y e2_0) - d0 f y = _; rw [hdgy]; simp [d0]
  have hu3 : u 3 - d1 f y = fderiv ℝ (cubicPert24 w) y e2_1 := by
    change (fderiv ℝ g y e2_1) - d1 f y = _; rw [hdgy]; simp [d1]
  apply hw_not
  by_cases h0 : y 0 ≠ x 0
  · let z := pack27 (slice4 16 (by omega) w) (slice4 24 (by omega) w) W0 W1 W2
    rcases hpack (slice4 16 (by omega) w) (slice4 24 (by omega) w) W0 W1 W2 with
      ⟨hzx, hzy, hzp1, hzp2, _, _, _, _, _, _⟩
    rcases hU_match (slice4 16 (by omega) w) (slice4 24 (by omega) w) with ⟨hU0, hU1, hU2, hU3⟩
    refine Or.inl (mem_iUnion.mpr ⟨k, z, ⟨by rwa [hzx], by rwa [hzy], by rwa [hzx, hzy]⟩, ?_⟩)
    dsimp only [Φ0]
    rw [hzx, hzy, hzp1, hzp2, hU0, hU1, hU2, hU3, hΔ_eq, hu0, hu1, hu2, hu3]
    exact hermiteSolve0_recover w x y h0
  · push Not at h0
    have h1 : y 1 ≠ x 1 := fun h1' => hxy (by ext i; fin_cases i <;> [exact h0.symm; exact h1'.symm])
    let z := pack27 (slice4 8 (by omega) w) (slice4 20 (by omega) w) W0 W1 W2
    rcases hpack (slice4 8 (by omega) w) (slice4 20 (by omega) w) W0 W1 W2 with
      ⟨hzx, hzy, hzp1, hzp2, _, _, _, _, _, _⟩
    rcases hU_match (slice4 8 (by omega) w) (slice4 20 (by omega) w) with ⟨hU0, hU1, hU2, hU3⟩
    refine Or.inr (mem_iUnion.mpr ⟨k, z, ⟨by rwa [hzx], by rwa [hzy], by rwa [hzx, hzy]⟩, ?_⟩)
    dsimp only [Φ1]
    rw [hzx, hzy, hzp1, hzp2, hU0, hU1, hU2, hU3, hΔ_eq, hu0, hu1, hu2, hu3]
    exact hermiteSolve1_recover w x y h1

/-- Uniform `C⁰` and `C¹` bound for `cubicPert24 w` on any bounded set `K ⊆ Euc 2`. -/
private lemma cubicPert24_c0_c1_bound {K : Set (Euc 2)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Euc 28) (x : Euc 2), x ∈ K →
      ‖cubicPert24 w x‖ ≤ C * ‖w‖ ∧ ‖fderiv ℝ (cubicPert24 w) x‖ ≤ C * ‖w‖ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Euc 2)
  let M : ℝ := max R 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := by linarith
  refine ⟨40 * M ^ 3, by positivity, fun w x hx => ?_⟩
  have hxR : ‖x‖ ≤ M := le_trans (mem_closedBall_zero_iff.mp (hR hx)) (le_max_left _ _)
  have hx0' : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hx1' : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have hx0 : |x 0| ≤ M := hx0'.trans hxR
  have hx1 : |x 1| ≤ M := hx1'.trans hxR
  have hM_le2 : M ≤ M ^ 2 := by nlinarith
  have hM2_le3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have h1_le3 : 1 ≤ M ^ 3 := by nlinarith
  have hs0 : ‖slice4 0 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 0 (by omega) w
  have hs1 : ‖slice4 4 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 4 (by omega) w
  have hs2 : ‖slice4 8 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 8 (by omega) w
  have hs3 : ‖slice4 12 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 12 (by omega) w
  have hs4 : ‖slice4 16 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 16 (by omega) w
  have hs5 : ‖slice4 20 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 20 (by omega) w
  have hs6 : ‖slice4 24 (by omega) w‖ ≤ ‖w‖ := norm_slice4_le 24 (by omega) w
  have hsq0 : |x 0 ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
  have hsq1 : |x 1 ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
  have hcb0 : |x 0 ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 3
  have hcb1 : |x 1 ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 3
  have hmul : |x 0 * x 1| ≤ M ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  constructor
  · unfold cubicPert24
    have htri5 :
        ‖(x 0) • slice4 0 (by omega) w + (x 1) • slice4 4 (by omega) w +
          (x 0 ^ 2) • slice4 8 (by omega) w + (x 0 * x 1) • slice4 12 (by omega) w +
          (x 1 ^ 2) • slice4 16 (by omega) w + (x 0 ^ 3) • slice4 20 (by omega) w +
          (x 1 ^ 3) • slice4 24 (by omega) w‖ ≤
        |x 0| * ‖slice4 0 (by omega) w‖ + |x 1| * ‖slice4 4 (by omega) w‖ +
        |x 0 ^ 2| * ‖slice4 8 (by omega) w‖ + |x 0 * x 1| * ‖slice4 12 (by omega) w‖ +
        |x 1 ^ 2| * ‖slice4 16 (by omega) w‖ + |x 0 ^ 3| * ‖slice4 20 (by omega) w‖ +
        |x 1 ^ 3| * ‖slice4 24 (by omega) w‖ := by
      calc _ ≤ ‖(x 0) • slice4 0 (by omega) w + (x 1) • slice4 4 (by omega) w +
              (x 0 ^ 2) • slice4 8 (by omega) w + (x 0 * x 1) • slice4 12 (by omega) w +
              (x 1 ^ 2) • slice4 16 (by omega) w + (x 0 ^ 3) • slice4 20 (by omega) w‖ +
            ‖(x 1 ^ 3) • slice4 24 (by omega) w‖ := norm_add_le _ _
        _ ≤ ‖(x 0) • slice4 0 (by omega) w + (x 1) • slice4 4 (by omega) w +
              (x 0 ^ 2) • slice4 8 (by omega) w + (x 0 * x 1) • slice4 12 (by omega) w +
              (x 1 ^ 2) • slice4 16 (by omega) w‖ +
            ‖(x 0 ^ 3) • slice4 20 (by omega) w‖ + ‖(x 1 ^ 3) • slice4 24 (by omega) w‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖(x 0) • slice4 0 (by omega) w + (x 1) • slice4 4 (by omega) w +
              (x 0 ^ 2) • slice4 8 (by omega) w + (x 0 * x 1) • slice4 12 (by omega) w‖ +
            ‖(x 1 ^ 2) • slice4 16 (by omega) w‖ +
            ‖(x 0 ^ 3) • slice4 20 (by omega) w‖ + ‖(x 1 ^ 3) • slice4 24 (by omega) w‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ ‖(x 0) • slice4 0 (by omega) w + (x 1) • slice4 4 (by omega) w +
              (x 0 ^ 2) • slice4 8 (by omega) w‖ +
            ‖(x 0 * x 1) • slice4 12 (by omega) w‖ + ‖(x 1 ^ 2) • slice4 16 (by omega) w‖ +
            ‖(x 0 ^ 3) • slice4 20 (by omega) w‖ + ‖(x 1 ^ 3) • slice4 24 (by omega) w‖ :=
            add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ ‖(x 0) • slice4 0 (by omega) w + (x 1) • slice4 4 (by omega) w‖ +
            ‖(x 0 ^ 2) • slice4 8 (by omega) w‖ +
            ‖(x 0 * x 1) • slice4 12 (by omega) w‖ + ‖(x 1 ^ 2) • slice4 16 (by omega) w‖ +
            ‖(x 0 ^ 3) • slice4 20 (by omega) w‖ + ‖(x 1 ^ 3) • slice4 24 (by omega) w‖ :=
            add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ ‖(x 0) • slice4 0 (by omega) w‖ + ‖(x 1) • slice4 4 (by omega) w‖ +
            ‖(x 0 ^ 2) • slice4 8 (by omega) w‖ +
            ‖(x 0 * x 1) • slice4 12 (by omega) w‖ + ‖(x 1 ^ 2) • slice4 16 (by omega) w‖ +
            ‖(x 0 ^ 3) • slice4 20 (by omega) w‖ + ‖(x 1 ^ 3) • slice4 24 (by omega) w‖ :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
        _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
    have t0 : |x 0| * ‖slice4 0 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul (hx0.trans (hM_le2.trans hM2_le3)) hs0 (norm_nonneg _) (by positivity)
    have t1 : |x 1| * ‖slice4 4 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul (hx1.trans (hM_le2.trans hM2_le3)) hs1 (norm_nonneg _) (by positivity)
    have t2 : |x 0 ^ 2| * ‖slice4 8 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul (hsq0.trans hM2_le3) hs2 (norm_nonneg _) (by positivity)
    have t3 : |x 0 * x 1| * ‖slice4 12 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul (hmul.trans hM2_le3) hs3 (norm_nonneg _) (by positivity)
    have t4 : |x 1 ^ 2| * ‖slice4 16 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul (hsq1.trans hM2_le3) hs4 (norm_nonneg _) (by positivity)
    have t5 : |x 0 ^ 3| * ‖slice4 20 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul hcb0 hs5 (norm_nonneg _) (by positivity)
    have t6 : |x 1 ^ 3| * ‖slice4 24 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
      mul_le_mul hcb1 hs6 (norm_nonneg _) (by positivity)
    have hM3w : 0 ≤ M ^ 3 * ‖w‖ := by positivity
    calc ‖cubicPert24 w x‖
        ≤ |x 0| * ‖slice4 0 (by omega) w‖ + |x 1| * ‖slice4 4 (by omega) w‖ +
          |x 0 ^ 2| * ‖slice4 8 (by omega) w‖ + |x 0 * x 1| * ‖slice4 12 (by omega) w‖ +
          |x 1 ^ 2| * ‖slice4 16 (by omega) w‖ + |x 0 ^ 3| * ‖slice4 20 (by omega) w‖ +
          |x 1 ^ 3| * ‖slice4 24 (by omega) w‖ := htri5
      _ ≤ 40 * M ^ 3 * ‖w‖ := by linarith [t0, t1, t2, t3, t4, t5, t6, hM3w]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [linearMap_2_4_apply (fderiv ℝ (cubicPert24 w) x) u,
      fderiv_cubicPert24_e0 w x, fderiv_cubicPert24_e1 w x]
    have hu0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    have hu1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    have hde0 : ‖slice4 0 (by omega) w + (2 * x 0) • slice4 8 (by omega) w +
        (x 1) • slice4 12 (by omega) w + (3 * x 0 ^ 2) • slice4 20 (by omega) w‖ ≤
        10 * M ^ 3 * ‖w‖ := by
      have ht : ‖slice4 0 (by omega) w + (2 * x 0) • slice4 8 (by omega) w +
          (x 1) • slice4 12 (by omega) w + (3 * x 0 ^ 2) • slice4 20 (by omega) w‖ ≤
          ‖slice4 0 (by omega) w‖ + 2 * |x 0| * ‖slice4 8 (by omega) w‖ +
          |x 1| * ‖slice4 12 (by omega) w‖ + 3 * |x 0 ^ 2| * ‖slice4 20 (by omega) w‖ := by
        calc _ ≤ ‖slice4 0 (by omega) w + (2 * x 0) • slice4 8 (by omega) w +
                (x 1) • slice4 12 (by omega) w‖ + ‖(3 * x 0 ^ 2) • slice4 20 (by omega) w‖ := norm_add_le _ _
          _ ≤ ‖slice4 0 (by omega) w + (2 * x 0) • slice4 8 (by omega) w‖ +
              ‖(x 1) • slice4 12 (by omega) w‖ + ‖(3 * x 0 ^ 2) • slice4 20 (by omega) w‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖slice4 0 (by omega) w‖ + ‖(2 * x 0) • slice4 8 (by omega) w‖ +
              ‖(x 1) • slice4 12 (by omega) w‖ + ‖(3 * x 0 ^ 2) • slice4 20 (by omega) w‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ = _ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have a0 : ‖slice4 0 (by omega) w‖ ≤ M ^ 3 * ‖w‖ := by nlinarith [norm_nonneg w]
      have a1 : 2 * |x 0| * ‖slice4 8 (by omega) w‖ ≤ 2 * M ^ 3 * ‖w‖ := by
        have := mul_le_mul (hx0.trans (hM_le2.trans hM2_le3)) hs2 (norm_nonneg _) (by positivity)
        linarith
      have a2 : |x 1| * ‖slice4 12 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
        mul_le_mul (hx1.trans (hM_le2.trans hM2_le3)) hs3 (norm_nonneg _) (by positivity)
      have a3 : 3 * |x 0 ^ 2| * ‖slice4 20 (by omega) w‖ ≤ 3 * M ^ 3 * ‖w‖ := by
        have := mul_le_mul (hsq0.trans hM2_le3) hs5 (norm_nonneg _) (by positivity)
        linarith
      have hM3w : 0 ≤ M ^ 3 * ‖w‖ := by positivity
      linarith
    have hde1 : ‖slice4 4 (by omega) w + (x 0) • slice4 12 (by omega) w +
        (2 * x 1) • slice4 16 (by omega) w + (3 * x 1 ^ 2) • slice4 24 (by omega) w‖ ≤
        10 * M ^ 3 * ‖w‖ := by
      have ht : ‖slice4 4 (by omega) w + (x 0) • slice4 12 (by omega) w +
          (2 * x 1) • slice4 16 (by omega) w + (3 * x 1 ^ 2) • slice4 24 (by omega) w‖ ≤
          ‖slice4 4 (by omega) w‖ + |x 0| * ‖slice4 12 (by omega) w‖ +
          2 * |x 1| * ‖slice4 16 (by omega) w‖ + 3 * |x 1 ^ 2| * ‖slice4 24 (by omega) w‖ := by
        calc _ ≤ ‖slice4 4 (by omega) w + (x 0) • slice4 12 (by omega) w +
                (2 * x 1) • slice4 16 (by omega) w‖ + ‖(3 * x 1 ^ 2) • slice4 24 (by omega) w‖ := norm_add_le _ _
          _ ≤ ‖slice4 4 (by omega) w + (x 0) • slice4 12 (by omega) w‖ +
              ‖(2 * x 1) • slice4 16 (by omega) w‖ + ‖(3 * x 1 ^ 2) • slice4 24 (by omega) w‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖slice4 4 (by omega) w‖ + ‖(x 0) • slice4 12 (by omega) w‖ +
              ‖(2 * x 1) • slice4 16 (by omega) w‖ + ‖(3 * x 1 ^ 2) • slice4 24 (by omega) w‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ = _ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have a0 : ‖slice4 4 (by omega) w‖ ≤ M ^ 3 * ‖w‖ := by nlinarith [norm_nonneg w]
      have a1 : |x 0| * ‖slice4 12 (by omega) w‖ ≤ M ^ 3 * ‖w‖ :=
        mul_le_mul (hx0.trans (hM_le2.trans hM2_le3)) hs3 (norm_nonneg _) (by positivity)
      have a2 : 2 * |x 1| * ‖slice4 16 (by omega) w‖ ≤ 2 * M ^ 3 * ‖w‖ := by
        have := mul_le_mul (hx1.trans (hM_le2.trans hM2_le3)) hs4 (norm_nonneg _) (by positivity)
        linarith
      have a3 : 3 * |x 1 ^ 2| * ‖slice4 24 (by omega) w‖ ≤ 3 * M ^ 3 * ‖w‖ := by
        have := mul_le_mul (hsq1.trans hM2_le3) hs6 (norm_nonneg _) (by positivity)
        linarith
      have hM3w : 0 ≤ M ^ 3 * ‖w‖ := by positivity
      linarith
    calc ‖u 0 • _ + u 1 • _‖
        ≤ ‖u 0 • _‖ + ‖u 1 • _‖ := norm_add_le _ _
      _ = |u 0| * ‖_‖ + |u 1| * ‖_‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖u‖ * (10 * M ^ 3 * ‖w‖) + ‖u‖ * (10 * M ^ 3 * ‖w‖) :=
          add_le_add (mul_le_mul hu0 hde0 (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul hu1 hde1 (norm_nonneg _) (norm_nonneg _))
      _ ≤ 40 * M ^ 3 * ‖w‖ * ‖u‖ := by
          have hnn : 0 ≤ M ^ 3 * ‖w‖ * ‖u‖ := by positivity
          linarith

/-- **WHITNEY'S 4D GENERIC SURFACE IMMERSION THEOREM (`exists_small_generic_immersion_2_4`)**:
For ANY `C^∞` map `f : Euc 2 → Euc 4` on an open `U ⊆ Euc 2`, ANY compact `K ⊆ U`, and ANY `ε > 0`,
there exists a `C^∞` map `g : Euc 2 → Euc 4` (`ContDiffOn ℝ ∞ g U`) and an open neighborhood `U₁`
with `K ⊆ U₁ ⊆ U` such that:
1. `∀ x ∈ K, dist (g x) (f x) < ε` (arbitrarily `C^0`-close!),
2. `∀ x ∈ U₁, Function.Injective (fderiv ℝ g x)` (smooth immersion on `U₁ ⊇ K`!),
3. `∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → IsTransverseAt g g x y` (every double point is transverse!), AND
4. **`{p : Euc 2 × Euc 2 | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite`** (ONLY
   FINITELY MANY transverse double points on `K`!)! -/
theorem exists_small_generic_immersion_2_4
    {f : Euc 2 → Euc 4} {U K : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Euc 2 → Euc 4) (U₁ : Set (Euc 2)),
      IsOpen U₁ ∧ K ⊆ U₁ ∧ U₁ ⊆ U ∧
      ContDiffOn ℝ ∞ g U ∧
      (∀ x ∈ K, dist (g x) (f x) < ε) ∧
      (∀ x ∈ U₁, Function.Injective (fderiv ℝ g x)) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → IsTransverseAt g g x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite := by
  classical
  -- Build a compact neighborhood `K₁` with `K ⊆ U₁ ⊆ K₁ ⊆ U` so `C¹` immersion stability holds on `U₁`!
  have hrad : ∀ x : Euc 2, ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ U) := by
    intro x
    by_cases hxK : x ∈ K
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU x (hKU hxK)
      refine ⟨ρ / 3, by linarith, fun _ y hy => hρ_sub ?_⟩
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith
    · exact ⟨1, zero_lt_one, fun h => False.elim (hxK h)⟩
  choose r hr_pos hr_sub using hrad
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx =>
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov
  let U₁ : Set (Euc 2) := ⋃ c ∈ s, Metric.ball c (r c)
  let K₁ : Set (Euc 2) := ⋃ c ∈ s, Metric.closedBall c (r c)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK₁_cpt : IsCompact K₁ := hs_fin.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hKU₁ : K ⊆ U₁ := hs_cov
  have hU₁K₁ : U₁ ⊆ K₁ := fun _ hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact mem_iUnion₂.mpr ⟨c, hc, Metric.ball_subset_closedBall hxc⟩
  have hK₁U : K₁ ⊆ U := fun _ hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact hr_sub c (hsK hc) (Metric.closedBall_subset_closedBall (by linarith [hr_pos c]) hxc)
  -- Step 1: Small linear immersion perturbation `f₁` (`dist (f₁ x) (f x) < ε / 2` on `K`).
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Euc 2)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨v₀, v₁, hv₀, hv₁, hf₁_imm⟩ :=
    exists_small_linear_immersion_perturbation_2_4 hU (hf.of_le (by simp))
      (div_pos hε (by linarith : (0 : ℝ) < 4 * M))
  let f₁ : Euc 2 → Euc 4 := linPert24 f v₀ v₁
  have hf₁_smooth : ContDiffOn ℝ ∞ f₁ U :=
    (hf.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.smul contDiffOn_const)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.smul contDiffOn_const)
  have hf₁_close : ∀ x ∈ K, dist (f₁ x) (f x) < ε / 2 := fun x hx => by
    have hxM : ‖x‖ ≤ M := le_trans (mem_closedBall_zero_iff.mp (hR hx)) (le_max_left _ _)
    have hx0' : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hx1' : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hx0 : |x 0| ≤ M := hx0'.trans hxM
    have hx1 : |x 1| ≤ M := hx1'.trans hxM
    rw [dist_eq_norm]
    have hsub : f₁ x - f x = (x 0) • v₀ + (x 1) • v₁ := by unfold f₁ linPert24; abel
    rw [hsub]
    calc ‖(x 0) • v₀ + (x 1) • v₁‖
        ≤ ‖(x 0) • v₀‖ + ‖(x 1) • v₁‖ := norm_add_le _ _
      _ = |x 0| * ‖v₀‖ + |x 1| * ‖v₁‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ M * ‖v₀‖ + M * ‖v₁‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hx0 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
      _ < M * (ε / (4 * M)) + M * (ε / (4 * M)) :=
          add_lt_add (mul_lt_mul_of_pos_left hv₀ hM_pos) (mul_lt_mul_of_pos_left hv₁ hM_pos)
      _ = ε / 2 := by field_simp [hM_pos.ne']; ring
  -- Step 2: Get `C¹`-immersion stability margin `η > 0` on `K₁` and cubic perturbation bound `C > 0`.
  obtain ⟨η, hη_pos, hη_stab⟩ :=
    exists_c1_margin_immersion_2_4 hU (hf₁_smooth.of_le (by simp)) hf₁_imm hK₁_cpt hK₁U
  obtain ⟨C, hC_pos, hC_bd⟩ := cubicPert24_c0_c1_bound hK₁_cpt
  let ε₂ : ℝ := min (ε / (2 * C)) (η / C)
  have hε₂_pos : 0 < ε₂ := lt_min (div_pos hε (by positivity)) (div_pos hη_pos hC_pos)
  -- Step 3: Self-transverse cubic perturbation `g = f₁ + cubicPert24 w` (`‖w‖ < ε₂`)!
  obtain ⟨w, hw_norm, hg_trans⟩ :=
    exists_small_cubic_self_transverse_perturbation_2_4 hU (hf₁_smooth.of_le (by simp)) hε₂_pos
  let g : Euc 2 → Euc 4 := fun x => f₁ x + cubicPert24 w x
  have hg_smooth : ContDiffOn ℝ ∞ g U := hf₁_smooth.add (contDiff_cubicPert24 w).contDiffOn
  have hg_imm_K₁ : ∀ x ∈ K₁, Function.Injective (fderiv ℝ g x) := by
    refine hη_stab g fun x hxK₁ => ?_
    have hf1_d : DifferentiableAt ℝ f₁ x :=
      (hf₁_smooth.contDiffAt (hU.mem_nhds (hK₁U hxK₁))).differentiableAt (by simp)
    have hp_d : DifferentiableAt ℝ (cubicPert24 w) x :=
      (hasFDerivAt_cubicPert24 w x).differentiableAt
    have hdiff : fderiv ℝ g x - fderiv ℝ f₁ x = fderiv ℝ (cubicPert24 w) x := by
      change fderiv ℝ (fun z => f₁ z + cubicPert24 w z) x - fderiv ℝ f₁ x = _
      rw [fderiv_fun_add hf1_d hp_d, add_sub_cancel_left]
    rw [hdiff]
    have h1 := (hC_bd w x hxK₁).2
    have hw_lt : ‖w‖ < η / C := lt_of_lt_of_le hw_norm (min_le_right _ _)
    calc ‖fderiv ℝ (cubicPert24 w) x‖ ≤ C * ‖w‖ := h1
      _ < C * (η / C) := mul_lt_mul_of_pos_left hw_lt hC_pos
      _ = η := mul_div_cancel₀ η hC_pos.ne'
  have hg_imm_U₁ : ∀ x ∈ U₁, Function.Injective (fderiv ℝ g x) :=
    fun x hx => hg_imm_K₁ x (hU₁K₁ hx)
  have hg_trans_U₁ : ∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → IsTransverseAt g g x y :=
    fun x hx y hy hne => hg_trans x (hK₁U (hU₁K₁ hx)) y (hK₁U (hU₁K₁ hy)) hne
  have hg_close : ∀ x ∈ K, dist (g x) (f x) < ε := fun x hxK => by
    have h1 : dist (g x) (f₁ x) < ε / 2 := by
      rw [dist_eq_norm]
      have hsub : g x - f₁ x = cubicPert24 w x := add_sub_cancel_left (f₁ x) (cubicPert24 w x)
      rw [hsub]
      have hbd := (hC_bd w x (hU₁K₁ (hKU₁ hxK))).1
      have hw_lt : ‖w‖ < ε / (2 * C) := lt_of_lt_of_le hw_norm (min_le_left _ _)
      calc ‖cubicPert24 w x‖ ≤ C * ‖w‖ := hbd
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hw_lt hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    calc dist (g x) (f x) ≤ dist (g x) (f₁ x) + dist (f₁ x) (f x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hf₁_close x hxK)
      _ = ε := add_halves ε
  have hg_fin : {p : Euc 2 × Euc 2 | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite :=
    self_transverse_double_points_finite hU₁_open ((hg_smooth.mono (hU₁K₁.trans hK₁U)).of_le (by simp))
      hg_imm_U₁ hg_trans_U₁ hK hKU₁
  exact ⟨g, U₁, hU₁_open, hKU₁, hU₁K₁.trans hK₁U, hg_smooth, hg_close, hg_imm_U₁, hg_trans_U₁, hg_fin⟩

end GenericSelfTransverse4D

/-! ## Part 4 — Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity check: perturbs the totally singular constant map `0 : Euc 2 → Euc 4` on
the closed unit 2-disc into a genuine self-transverse smooth immersion with finitely many double
points within `< 1 / 10` of `0`! -/
theorem nonvacuity_generic_immersion_from_zero :
    ∃ (g : Euc 2 → Euc 4) (U₁ : Set (Euc 2)),
      IsOpen U₁ ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ U₁ ∧
      ContDiffOn ℝ ∞ g Set.univ ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ‖g x‖ < 1 / 10) ∧
      (∀ x ∈ U₁, Function.Injective (fderiv ℝ g x)) ∧
      (∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → IsTransverseAt g g x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite := by
  obtain ⟨g, U₁, hU₁, hKU₁, _, hsm, hcl, himm, htr, hfin⟩ :=
    exists_small_generic_immersion_2_4 (f := fun _ : Euc 2 => (0 : Euc 4)) isOpen_univ
      contDiffOn_const (isCompact_closedBall (0 : Euc 2) 1) (subset_univ _) (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨g, U₁, hU₁, hKU₁, hsm, fun x hx => by simpa [dist_zero_right] using hcl x hx, himm, htr, hfin⟩

end NonVacuity

end Poincare4DModern.DiffTop
