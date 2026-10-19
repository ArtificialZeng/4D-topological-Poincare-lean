import DesignThreadDisks

/-!
# CL-003-THREADFLATNESS — the original plane disk of a chart is a flat 2-cell

`IsFlatTwoCell C` (FlatCellStar.lean) asks for an open embedding `φ : ℝ⁴ → X` of the WHOLE model space with
`φ '' (plane ∩ closedBall 0 1) = C`. For an open partial homeomorphism `F : Ambient → X` whose source contains
`solidTorus 2`, the image of the model plane disk `relPlane ∩ solidTorus 2` is such a cell
(`isFlatTwoCell_image_planeDisk`). The witness is `F ∘ coeProd ∘ A ∘ compress M`:

* `compress M x = K • u (M • x)` with Mathlib's `univUnitBall` `u` and `K = √(1 + 1/M²)`: an open embedding of `ℝ⁴`
  into the ball of radius `K`, with `‖compress M x‖ ≤ 1 ↔ ‖x‖ ≤ 1`, a positive multiple of `x`;
* `A`: the affine homeomorphism `x ↦ (π - 1/4 + c x₃, (cz + c x₂, 2 (x₀ + x₁ i)))`, sending the planar unit disk onto
  `{π - 1/4} × {cz} × closedBall 0 2`;
* `coeProd`: the angle quotient on `Ioo (-1/4) (2π - 1/4)` (`AddCircle.openPartialHomeomorphCoe`), times the
  identity;
* `F`, on a thickening of the model disk inside its source (compactness).

Hence `DesignTree.isFlatTwoCell_threadDisk`: every selected threading disk is a flat 2-cell of `X`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function Real

/-! ### A compression of `ℝ⁴` into a slightly larger ball -/

section Compress

/-- `x ↦ K • u (M • x)`, with `u` Mathlib's `univUnitBall` and `K = √(1 + 1 / M ^ 2)`. -/
def compress (M : ℝ) (x : E4) : E4 :=
  √(1 + 1 / M ^ 2) • OpenPartialHomeomorph.univUnitBall (M • x)

theorem compress_eq_smul (M : ℝ) (x : E4) :
    compress M x = (√(1 + 1 / M ^ 2) * (√(1 + ‖M • x‖ ^ 2))⁻¹ * M) • x := by
  rw [compress, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, smul_smul]

theorem compress_factor_pos {M : ℝ} (hM : 0 < M) (x : E4) :
    0 < √(1 + 1 / M ^ 2) * (√(1 + ‖M • x‖ ^ 2))⁻¹ * M := by
  positivity

theorem sq_norm_compress {M : ℝ} (hM : 0 < M) (x : E4) :
    ‖compress M x‖ ^ 2 = (M ^ 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2) / (1 + M ^ 2 * ‖x‖ ^ 2) := by
  rw [compress_eq_smul, norm_smul, Real.norm_of_nonneg (compress_factor_pos hM x).le, norm_smul,
    Real.norm_of_nonneg hM.le, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp

theorem norm_compress_le_one_iff {M : ℝ} (hM : 0 < M) (x : E4) : ‖compress M x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  have hc := norm_nonneg (compress M x)
  have hx := norm_nonneg x
  have key : ‖compress M x‖ ^ 2 ≤ 1 ↔ ‖x‖ ^ 2 ≤ 1 := by
    rw [sq_norm_compress hM, div_le_one (by positivity)]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    have h1 : ‖compress M x‖ ^ 2 ≤ 1 := by nlinarith
    have h2 := key.1 h1
    nlinarith
  · intro h
    have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith
    have h2 := key.2 h1
    nlinarith

theorem norm_compress_lt {M : ℝ} (hM : 0 < M) (x : E4) : ‖compress M x‖ < √(1 + 1 / M ^ 2) := by
  rw [Real.lt_sqrt (norm_nonneg _), sq_norm_compress hM, div_lt_iff₀ (by positivity)]
  have h : 1 / M ^ 2 * (M ^ 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
    field_simp
  have h2 : 0 < 1 / M ^ 2 := by positivity
  nlinarith

theorem continuous_univUnitBall : Continuous (OpenPartialHomeomorph.univUnitBall : E4 → E4) := by
  rw [← continuousOn_univ, ← OpenPartialHomeomorph.univUnitBall_source]
  exact OpenPartialHomeomorph.univUnitBall.continuousOn

theorem continuous_compress (M : ℝ) : Continuous (compress M) := by
  have h : Continuous fun x : E4 => OpenPartialHomeomorph.univUnitBall (M • x) :=
    continuous_univUnitBall.comp (continuous_const_smul M)
  show Continuous fun x : E4 => √(1 + 1 / M ^ 2) • OpenPartialHomeomorph.univUnitBall (M • x)
  exact h.const_smul (√(1 + 1 / M ^ 2))

theorem injective_compress {M : ℝ} (hM : 0 < M) : Injective (compress M) := by
  intro x y h
  have hK : √(1 + 1 / M ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 := smul_right_injective E4 hK h
  have h2 : M • x = M • y := OpenPartialHomeomorph.univUnitBall.injOn
    (by rw [OpenPartialHomeomorph.univUnitBall_source]; exact mem_univ _)
    (by rw [OpenPartialHomeomorph.univUnitBall_source]; exact mem_univ _) h1
  exact smul_right_injective E4 hM.ne' h2

theorem isOpenMap_compress {M : ℝ} (hM : 0 < M) : IsOpenMap (compress M) := by
  have hK : √(1 + 1 / M ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hu : IsOpenMap (OpenPartialHomeomorph.univUnitBall : E4 → E4) := fun W hW =>
    OpenPartialHomeomorph.univUnitBall.isOpen_image_of_subset_source hW
      (by rw [OpenPartialHomeomorph.univUnitBall_source]; exact subset_univ _)
  exact ((isOpenMap_smul₀ hK).comp hu).comp (isOpenMap_smul₀ hM.ne')

theorem compress_mem_plane_iff {M : ℝ} (hM : 0 < M) (x : E4) : compress M x ∈ plane ↔ x ∈ plane := by
  rw [compress_eq_smul]
  have hl := (compress_factor_pos hM x).ne'
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨?_, ?_⟩
    · have : (√(1 + 1 / M ^ 2) * (√(1 + ‖M • x‖ ^ 2))⁻¹ * M) * x 2 = 0 := h2
      exact (mul_eq_zero.1 this).resolve_left hl
    · have : (√(1 + 1 / M ^ 2) * (√(1 + ‖M • x‖ ^ 2))⁻¹ * M) * x 3 = 0 := h3
      exact (mul_eq_zero.1 this).resolve_left hl
  · exact fun hx => plane_smul _ hx

/-- `compress M` is onto the closed unit ball (indeed onto the open ball of radius `K`). -/
theorem exists_compress_eq {M : ℝ} (hM : 0 < M) {y : E4} (hy : ‖y‖ ≤ 1) : ∃ x, compress M x = y := by
  have hK : 1 < √(1 + 1 / M ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    have : 0 < 1 / M ^ 2 := by positivity
    linarith
  have hKpos : 0 < √(1 + 1 / M ^ 2) := zero_lt_one.trans hK
  have hz : (√(1 + 1 / M ^ 2))⁻¹ • y ∈ OpenPartialHomeomorph.univUnitBall.target := by
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg hKpos.le]
    calc (√(1 + 1 / M ^ 2))⁻¹ * ‖y‖ ≤ (√(1 + 1 / M ^ 2))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hKpos.le)
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hK
  refine ⟨M⁻¹ • OpenPartialHomeomorph.univUnitBall.symm ((√(1 + 1 / M ^ 2))⁻¹ • y), ?_⟩
  rw [compress, smul_smul, mul_inv_cancel₀ hM.ne', one_smul,
    OpenPartialHomeomorph.univUnitBall.right_inv hz, smul_smul, mul_inv_cancel₀ hKpos.ne', one_smul]

end Compress

/-! ### Coordinates of `ℝ⁴` -/

section Coord

/-- The coordinate homeomorphism `ℝ⁴ ≃ₜ ℝ × (ℝ × ℂ)`, `x ↦ (x₃, (x₂, x₀ + x₁ i))`. -/
def coordHomeo : E4 ≃ₜ ℝ × (ℝ × ℂ) where
  toFun x := (x 3, (x 2, (x 0 : ℂ) + (x 1 : ℂ) * Complex.I))
  invFun p := !₂[p.2.2.re, p.2.2.im, p.2.1, p.1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨t, y, w⟩
    simp
  continuous_toFun := by
    have h : ∀ i : Fin 4, Continuous fun x : E4 => x i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (h 3).prodMk ((h 2).prodMk ((Complex.continuous_ofReal.comp (h 0)).add
      ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_snd.comp continuous_snd)
    · exact Complex.continuous_im.comp (continuous_snd.comp continuous_snd)
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst

theorem coordHomeo_apply (x : E4) :
    coordHomeo x = (x 3, (x 2, (x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) := rfl

theorem norm_coord01_le (y : E4) : ‖(y 0 : ℂ) + (y 1 : ℂ) * Complex.I‖ ≤ ‖y‖ := by
  rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]

theorem norm_eq_of_mem_plane {y : E4} (hy : y ∈ plane) : ‖y‖ = ‖(y 0 : ℂ) + (y 1 : ℂ) * Complex.I‖ := by
  rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_four, hy.1, hy.2]
  simp

theorem abs_coord_le (y : E4) (i : Fin 4) : |y i| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y i
  rwa [Real.norm_eq_abs] at this

end Coord

/-! ### The affine part and the angle quotient -/

section Charts

/-- `(t, (y, w)) ↦ (π - 1/4 + c t, (cz + c y, 2 w))`. -/
def affineHomeo (c : ℝ) (hc : c ≠ 0) : ℝ × (ℝ × ℂ) ≃ₜ ℝ × (ℝ × ℂ) :=
  ((Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft (π - 1 / 4))).prodCongr
    (((Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft Whitehead.cz)).prodCongr
      (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero))

theorem affineHomeo_apply (c : ℝ) (hc : c ≠ 0) (p : ℝ × (ℝ × ℂ)) :
    affineHomeo c hc p = (π - 1 / 4 + c * p.1, (Whitehead.cz + c * p.2.1, 2 * p.2.2)) := rfl

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The angle quotient on `Ioo (-1/4) (2π - 1/4)`, times the identity. -/
def coeProd : OpenPartialHomeomorph (ℝ × (ℝ × ℂ)) Whitehead.Ambient :=
  (AddCircle.openPartialHomeomorphCoe (2 * π) (-(1 / 4) : ℝ)).prod (OpenPartialHomeomorph.refl (ℝ × ℂ))

theorem coeProd_apply (p : ℝ × (ℝ × ℂ)) : coeProd p = ((p.1 : Real.Angle), p.2) := rfl

theorem coeProd_source : coeProd.source = Ioo (-(1 / 4) : ℝ) (-(1 / 4) + 2 * π) ×ˢ univ := by
  simp [coeProd]

end Charts

namespace Whitehead

theorem isClosed_relPlane : IsClosed relPlane :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)

theorem mem_relPlane_inter_iff {p : Ambient} :
    p ∈ relPlane ∩ solidTorus 2 ↔ p.1 = locθ₀ ∧ p.2.1 = cz ∧ ‖p.2.2‖ ≤ 2 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, (_root_.norm_snd_le p.2).trans h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    show ‖p.2‖ ≤ 2
    rw [Prod.norm_def, max_le_iff, h2, Real.norm_eq_abs]
    exact ⟨by unfold cz; norm_num, h3⟩

/-- **The flat chart with prescribed range.** For any open `V ⊆ e.source` containing the original plane disk, there is
an open embedding of the whole of `ℝ⁴` into `X`, with range in `e '' V`, carrying `plane ∩ closedBall 0 1` exactly onto
`e '' (relPlane ∩ solidTorus 2)`. -/
theorem exists_flatChart_subset {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph Ambient X)
    {V : Set Ambient} (hV : IsOpen V) (hVs : V ⊆ e.source) (hPV : relPlane ∩ solidTorus 2 ⊆ V) :
    ∃ φ : Poincare4D.BingShrinking.E4 → X, IsOpenEmbedding φ ∧
      φ '' (plane ∩ closedBall (0 : Poincare4D.BingShrinking.E4) 1) = e '' (relPlane ∩ solidTorus 2) ∧
      range φ ⊆ e '' V := by
  -- room around the original disk inside the source
  have hPc : IsCompact (relPlane ∩ solidTorus 2) := (isCompact_solidTorus 2).inter_left isClosed_relPlane
  obtain ⟨ε, hε, hthick⟩ := hPc.exists_thickening_subset_open hV hPV
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1
    (Real.Angle.continuous_coe.continuousAt (x := π - 1 / 4)) ε hε
  -- parameters
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε'def]; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε'def]; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε'def]; exact min_le_left _ _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 / ε' := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = √(1 + 1 / M ^ 2) := ⟨_, rfl⟩
  have hM2 : 1 / M ^ 2 = ε' ^ 2 / 4 := by rw [hMdef]; field_simp; norm_num
  have hK1 : 1 < K := by
    rw [hKdef, Real.lt_sqrt zero_le_one]
    have : 0 < 1 / M ^ 2 := by positivity
    linarith
  have hKpos : 0 < K := zero_lt_one.trans hK1
  have hKle : K ≤ 1 + ε' / 8 := by
    rw [hKdef, ← Real.sqrt_sq (show (0 : ℝ) ≤ 1 + ε' / 8 by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hM2]
    nlinarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min ε' δ / 4 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact div_pos (lt_min hε'pos hδ) (by norm_num)
  have hcε : c ≤ ε' / 4 := by rw [hcdef]; have := min_le_left ε' δ; linarith
  have hcδ : c ≤ δ / 4 := by rw [hcdef]; have := min_le_right ε' δ; linarith
  have hnorm : ∀ x, ‖compress M x‖ < K := fun x => hKdef ▸ norm_compress_lt hM x
  -- the map
  let ψ₁ : Poincare4D.BingShrinking.E4 → ℝ × (ℝ × ℂ) := fun x => affineHomeo c hc.ne' (coordHomeo (compress M x))
  have hψ₁_apply : ∀ x, ψ₁ x = (π - 1 / 4 + c * compress M x 3,
      (cz + c * compress M x 2, 2 * ((compress M x 0 : ℂ) + (compress M x 1 : ℂ) * Complex.I))) := fun _ => rfl
  have hψ₁c : Continuous ψ₁ :=
    (affineHomeo c hc.ne').continuous.comp (coordHomeo.continuous.comp (continuous_compress M))
  have hψ₁i : Injective ψ₁ :=
    (affineHomeo c hc.ne').injective.comp (coordHomeo.injective.comp (injective_compress hM))
  have hψ₁o : IsOpenMap ψ₁ :=
    (affineHomeo c hc.ne').isOpenMap.comp (coordHomeo.isOpenMap.comp (isOpenMap_compress hM))
  -- the compressed coordinates are small
  have hsmall : ∀ x (i : Fin 4), c * |compress M x i| < δ ∧ c * |compress M x i| < ε' := fun x i => by
    have h1 := abs_coord_le (compress M x) i
    have h2 := hnorm x
    have h4 : |compress M x i| < 2 := by linarith
    have h5 : c * |compress M x i| < c * 2 := mul_lt_mul_of_pos_left h4 hc
    constructor <;> linarith
  -- (S1) the values lie in the source of the angle chart
  have hS1 : ∀ x, ψ₁ x ∈ coeProd.source := fun x => by
    rw [coeProd_source, hψ₁_apply]
    have h := (hsmall x 3).2
    rw [← abs_of_pos hc, ← abs_mul] at h
    have h1 := abs_lt.1 h
    have := Real.two_le_pi
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  -- (S2) and in the thickening, hence in the source of `e`
  have hS2 : ∀ x, coeProd (ψ₁ x) ∈ V := fun x => by
    apply hthick
    rw [Metric.mem_thickening_iff]
    have hwK : ‖2 * ((compress M x 0 : ℂ) + (compress M x 1 : ℂ) * Complex.I)‖ < 2 * K := by
      rw [norm_mul, Complex.norm_two]
      have := norm_coord01_le (compress M x)
      have := hnorm x
      linarith
    refine ⟨(locθ₀, (cz, K⁻¹ • (2 * ((compress M x 0 : ℂ) + (compress M x 1 : ℂ) * Complex.I)))), ?_, ?_⟩
    · rw [mem_relPlane_inter_iff]
      refine ⟨rfl, rfl, ?_⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hKpos.le, inv_mul_le_iff₀ hKpos]
      linarith
    · rw [coeProd_apply, hψ₁_apply, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · have h := (hsmall x 3).1
        rw [← abs_of_pos hc, ← abs_mul] at h
        exact hδε (x := π - 1 / 4 + c * compress M x 3) (by rw [Real.dist_eq, add_sub_cancel_left]; exact h)
      · have h := (hsmall x 2).2
        rw [← abs_of_pos hc, ← abs_mul] at h
        rw [Real.dist_eq, add_sub_cancel_left]
        exact h.trans_le hε'ε
      · rw [dist_eq_norm]
        set w : ℂ := 2 * ((compress M x 0 : ℂ) + (compress M x 1 : ℂ) * Complex.I) with hw
        have hK' : 0 ≤ 1 - K⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hK1.le
        have h1 : w - K⁻¹ • w = (1 - K⁻¹) • w := by rw [sub_smul, one_smul]
        rw [h1, norm_smul, Real.norm_of_nonneg hK']
        have h2 : (1 - K⁻¹) * ‖w‖ ≤ (1 - K⁻¹) * (2 * K) := mul_le_mul_of_nonneg_left hwK.le hK'
        have h3 : (1 - K⁻¹) * (2 * K) = 2 * (K - 1) := by field_simp
        linarith
  -- the flat chart
  refine ⟨fun x => e (coeProd (ψ₁ x)), ?_, ?_, ?_⟩
  · have hcont : Continuous fun x => e (coeProd (ψ₁ x)) := by
      have h1 : Continuous fun x => coeProd (ψ₁ x) := coeProd.continuousOn.comp_continuous hψ₁c hS1
      exact e.continuousOn.comp_continuous h1 fun x => hVs (hS2 x)
    have hinj : Injective fun x => e (coeProd (ψ₁ x)) := by
      intro x x' h
      have h1 : coeProd (ψ₁ x) = coeProd (ψ₁ x') := e.injOn (hVs (hS2 x)) (hVs (hS2 x')) h
      exact hψ₁i (coeProd.injOn (hS1 x) (hS1 x') h1)
    have hopen : IsOpenMap fun x => e (coeProd (ψ₁ x)) := by
      intro U hU
      have h2 : IsOpen (coeProd '' (ψ₁ '' U)) :=
        coeProd.isOpen_image_of_subset_source (hψ₁o U hU) (by rintro _ ⟨x, -, rfl⟩; exact hS1 x)
      have h3 : IsOpen (e '' (coeProd '' (ψ₁ '' U))) :=
        e.isOpen_image_of_subset_source h2 (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact hVs (hS2 x))
      have h4 : (fun x => e (coeProd (ψ₁ x))) '' U = e '' (coeProd '' (ψ₁ '' U)) := by
        rw [image_image, image_image]
      rw [h4]
      exact h3
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  · have hψ : (fun x => coeProd (ψ₁ x)) '' (plane ∩ closedBall (0 : Poincare4D.BingShrinking.E4) 1) = relPlane ∩ solidTorus 2 := by
      ext p
      constructor
      · rintro ⟨x, ⟨hxP, hxB⟩, rfl⟩
        have hyP := (compress_mem_plane_iff hM x).2 hxP
        have hyB : ‖compress M x‖ ≤ 1 := (norm_compress_le_one_iff hM x).2 (mem_closedBall_zero_iff.1 hxB)
        rw [mem_relPlane_inter_iff]
        refine ⟨?_, ?_, ?_⟩
        · show ((π - 1 / 4 + c * compress M x 3 : ℝ) : Real.Angle) = locθ₀
          rw [hyP.2, mul_zero, add_zero]
          rfl
        · show cz + c * compress M x 2 = cz
          rw [hyP.1, mul_zero, add_zero]
        · show ‖2 * ((compress M x 0 : ℂ) + (compress M x 1 : ℂ) * Complex.I)‖ ≤ 2
          rw [norm_mul, Complex.norm_two]
          have := norm_coord01_le (compress M x)
          linarith
      · intro hp
        obtain ⟨h1, h2, h3⟩ := mem_relPlane_inter_iff.1 hp
        have hy : coordHomeo (coordHomeo.symm (0, (0, p.2.2 / 2))) = (0, (0, p.2.2 / 2)) :=
          coordHomeo.apply_symm_apply _
        set y : Poincare4D.BingShrinking.E4 := coordHomeo.symm (0, (0, p.2.2 / 2)) with hydef
        rw [coordHomeo_apply] at hy
        have hyP : y ∈ plane := ⟨(Prod.ext_iff.1 (Prod.ext_iff.1 hy).2).1, (Prod.ext_iff.1 hy).1⟩
        have hy01 : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I = p.2.2 / 2 := (Prod.ext_iff.1 (Prod.ext_iff.1 hy).2).2
        have hyB : ‖y‖ ≤ 1 := by
          rw [norm_eq_of_mem_plane hyP, hy01, norm_div, Complex.norm_two]
          linarith
        obtain ⟨x, hx⟩ := exists_compress_eq hM hyB
        have hxP : x ∈ plane := (compress_mem_plane_iff hM x).1 (by rw [hx]; exact hyP)
        have hxB : ‖x‖ ≤ 1 := (norm_compress_le_one_iff hM x).1 (by rw [hx]; exact hyB)
        refine ⟨x, ⟨hxP, mem_closedBall_zero_iff.2 hxB⟩, ?_⟩
        show coeProd (affineHomeo c hc.ne' (coordHomeo (compress M x))) = p
        rw [hx, coordHomeo_apply, hyP.1, hyP.2, hy01, affineHomeo_apply, coeProd_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show ((π - 1 / 4 + c * 0 : ℝ) : Real.Angle) = p.1
          rw [h1, mul_zero, add_zero]
          rfl
        · show cz + c * 0 = p.2.1
          rw [h2, mul_zero, add_zero]
        · show 2 * (p.2.2 / 2) = p.2.2
          ring
    show (fun x => e (coeProd (ψ₁ x))) '' (plane ∩ closedBall (0 : Poincare4D.BingShrinking.E4) 1) = e '' (relPlane ∩ solidTorus 2)
    rw [← hψ, image_image]
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hS2 x, rfl⟩

/-- **CL-003-THREADFLATNESS, producer.** The original plane disk of a chart whose source contains `solidTorus 2` is a
flat 2-cell: the image of `plane ∩ closedBall 0 1` under an open embedding of the whole of `ℝ⁴`. -/
theorem isFlatTwoCell_chartPlane {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source) :
    IsFlatTwoCell (e '' (relPlane ∩ solidTorus 2)) :=
  let ⟨φ, h1, h2, _⟩ := exists_flatChart_subset e e.open_source subset_rfl (inter_subset_right.trans he)
  ⟨φ, h1, h2⟩

end Whitehead

end Poincare4D.BingShrinking

#print axioms Poincare4D.BingShrinking.Whitehead.exists_flatChart_subset
#print axioms Poincare4D.BingShrinking.Whitehead.isFlatTwoCell_chartPlane
