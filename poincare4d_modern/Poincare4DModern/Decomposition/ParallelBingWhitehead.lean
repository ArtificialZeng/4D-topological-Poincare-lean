import Poincare4DModern.Decomposition.BingWhitehead

set_option autoImplicit false

namespace Poincare4DModern.Decomposition

/-!
# Parallel-Before-Bing & Signed-Whitehead Shrinking (BKKPR Ch. 5, 8, 13.2, 26–28)

This module closes the parallel-before-Bing and signed-Whitehead gap between legacy
`RamifiedBWSpec` (which only supported Bing-before-parallel and positive Whitehead clasps)
and genuine 4D gropes, towers, and skyscrapers in BKKPR Chapters 13.2 & 26–28:

1. **Part 1 — Signed Whitehead Double Embeddings (`whiteheadEmbNeg`, `whiteheadEmbSigned`)**:
   - Orientation-reversing isometric involution `solidTorusReflectY : SolidTorus ≃ₜ SolidTorus`,
     `((x, y), w) ↦ ((x, -y), w)`, fixing the `S¹`-coordinate and `D²`-radius identically while
     reversing clasp sign (flipping the universal-cover lift linking number `lk(L₀, L₁)` from
     `-1` to `+1`).
   - Orientation-preserving negative Whitehead double
     `whiteheadEmbNeg := solidTorusReflectY ∘ whiteheadEmb ∘ solidTorusReflectY : SolidTorusEmb`
     and `whiteheadEmbSigned (pos : Bool) : SolidTorusEmb`.
   - Conjugated interlacing bound `whiteheadEmbNeg_interlacing_bound` and unified
     `whiteheadEmbSigned_interlacing_bound`.

2. **Part 2 — Generalized Parallel-Before-Bing & Parallel-Before-Signed-Whitehead Specs**:
   - `BingNodeSpec`: supports single Bing, legacy Bing-before-parallel (`ramified`),
     genuine **parallel-before-Bing** (`parallel g`, for genus-`g` surface stages in Ch. 13.2),
     and **parallel-before-ramified-Bing** (`parallelRamified g nL nR`).
   - `WhiteheadNodeSpec`: supports single signed Whitehead, legacy Whitehead-before-parallel
     (`ramified pos nW`), genuine **parallel-before-signed-Whitehead** (`parallel m sgn`, for `m`
     signed cap double points), and **parallel-before-ramified-signed-Whitehead**
     (`parallelRamified m sgn nW`).
   - `ParallelRamifiedBWSpec`, with exact backward-compatibility embedding
     `RamifiedBWSpec.toParallelSpec` and convenience constructor
     `ParallelRamifiedBWSpec.ofParallelGenusAndSignedCaps`.

3. **Part 3 — BKKPR Theorem 8.4 / Theorem 8.1 / Scholium 8.13 Shrinkability & Ambient Lift**:
   - Generalized radial squeeze `radialSqueezeFrom R ρ` for arbitrary radius `R ∈ (0, 1)`.
   - Disjoint-support boundary-fixing isotopy composition `composeDisjointBoundaryFixingIsotopies`
     across the `g` (or `m`) pairwise disjoint parallel tubes `parallelCopy g hg j`.
   - Full staged isotopic shrinking (`parallelRamifiedBW_stageIsotopicallyShrinkable`),
     Bing shrinking criterion (`parallelRamifiedBW_shrinks_of_not_summable`,
     `parallelRamifiedBW_isShrinkableRel_of_not_summable`),
     Scholium 8.13 (`parallelRamifiedBW_scholium_8_13`), pure parallel-Bing shrinking
     (`parallelPureBing_shrinks`), and ambient pushforward (`parallelRamifiedBW_ambient_scholium_8_13`)
     for any compact metric space `X` (`S³`, `B⁴`, `StandardHandleH`, etc.).
-/

/-! ## Part 1: Clasp-Reversing Reflection and Signed Whitehead Doubles -/

/-- Reflection `(x, y) ↦ (x, -y)` on `ClosedUnitBall 2`. -/
noncomputable def closedUnitBallReflectY (z : ClosedUnitBall 2) : ClosedUnitBall 2 :=
  ⟨mkEuc2 ((z : Euc 2) 0) (-((z : Euc 2) 1)), by
    show mkEuc2 ((z : Euc 2) 0) (-((z : Euc 2) 1)) ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖mkEuc2 ((z : Euc 2) 0) (-((z : Euc 2) 1))‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
      rw [norm_sq_mkEuc2, norm_sq_euc2]; ring
    have hle := norm_closedUnitBall2 z
    nlinarith [norm_nonneg (mkEuc2 ((z : Euc 2) 0) (-((z : Euc 2) 1))), norm_nonneg (z : Euc 2)]⟩

@[simp] lemma closedUnitBallReflectY_apply_zero (z : ClosedUnitBall 2) :
    ((closedUnitBallReflectY z : ClosedUnitBall 2) : Euc 2) 0 = (z : Euc 2) 0 := rfl

@[simp] lemma closedUnitBallReflectY_apply_one (z : ClosedUnitBall 2) :
    ((closedUnitBallReflectY z : ClosedUnitBall 2) : Euc 2) 1 = -((z : Euc 2) 1) := rfl

lemma closedUnitBallReflectY_involutive (z : ClosedUnitBall 2) :
    closedUnitBallReflectY (closedUnitBallReflectY z) = z := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [closedUnitBallReflectY]
  · simp [closedUnitBallReflectY]

lemma closedUnitBallReflectY_norm (z : ClosedUnitBall 2) :
    ‖((closedUnitBallReflectY z : ClosedUnitBall 2) : Euc 2)‖ = ‖(z : Euc 2)‖ := by
  have hsq : ‖((closedUnitBallReflectY z : ClosedUnitBall 2) : Euc 2)‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
    change ‖mkEuc2 ((z : Euc 2) 0) (-((z : Euc 2) 1))‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2
    rw [norm_sq_mkEuc2, norm_sq_euc2]; ring
  nlinarith [norm_nonneg ((closedUnitBallReflectY z : ClosedUnitBall 2) : Euc 2),
    norm_nonneg (z : Euc 2)]

lemma closedUnitBallReflectY_isometry : Isometry closedUnitBallReflectY := by
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  change ‖((closedUnitBallReflectY z₁ : ClosedUnitBall 2) : Euc 2) -
      ((closedUnitBallReflectY z₂ : ClosedUnitBall 2) : Euc 2)‖ =
    ‖(z₁ : Euc 2) - (z₂ : Euc 2)‖
  have hsq : ‖((closedUnitBallReflectY z₁ : ClosedUnitBall 2) : Euc 2) -
        ((closedUnitBallReflectY z₂ : ClosedUnitBall 2) : Euc 2)‖ ^ 2 =
      ‖(z₁ : Euc 2) - (z₂ : Euc 2)‖ ^ 2 := by
    rw [norm_sq_euc2, norm_sq_euc2]
    change (((closedUnitBallReflectY z₁ : ClosedUnitBall 2) : Euc 2) 0 -
        ((closedUnitBallReflectY z₂ : ClosedUnitBall 2) : Euc 2) 0) ^ 2 +
      (((closedUnitBallReflectY z₁ : ClosedUnitBall 2) : Euc 2) 1 -
        ((closedUnitBallReflectY z₂ : ClosedUnitBall 2) : Euc 2) 1) ^ 2 =
      ((z₁ : Euc 2) 0 - (z₂ : Euc 2) 0) ^ 2 + ((z₁ : Euc 2) 1 - (z₂ : Euc 2) 1) ^ 2
    simp only [closedUnitBallReflectY_apply_zero, closedUnitBallReflectY_apply_one]
    ring
  nlinarith [norm_nonneg (((closedUnitBallReflectY z₁ : ClosedUnitBall 2) : Euc 2) -
      ((closedUnitBallReflectY z₂ : ClosedUnitBall 2) : Euc 2)),
    norm_nonneg ((z₁ : Euc 2) - (z₂ : Euc 2))]

lemma continuous_closedUnitBallReflectY : Continuous closedUnitBallReflectY :=
  closedUnitBallReflectY_isometry.continuous

/-- Orientation-reversing isometric reflection `((x, y), w) ↦ ((x, -y), w)` on
`SolidTorus = D² × S¹`. Preserves the `S¹`-coordinate and radial norm identically while
reversing the clasp sign of the 3D Whitehead double. -/
noncomputable def solidTorusReflectY : SolidTorus ≃ₜ SolidTorus where
  toFun p := (closedUnitBallReflectY p.1, p.2)
  invFun p := (closedUnitBallReflectY p.1, p.2)
  left_inv p := Prod.ext (closedUnitBallReflectY_involutive p.1) rfl
  right_inv p := Prod.ext (closedUnitBallReflectY_involutive p.1) rfl
  continuous_toFun := (continuous_closedUnitBallReflectY.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_closedUnitBallReflectY.comp continuous_fst).prodMk continuous_snd

@[simp] lemma solidTorusReflectY_fst (p : SolidTorus) :
    (solidTorusReflectY p).1 = closedUnitBallReflectY p.1 := rfl

@[simp] lemma solidTorusReflectY_snd (p : SolidTorus) :
    (solidTorusReflectY p).2 = p.2 := rfl

@[simp] lemma solidTorusReflectY_symm :
    solidTorusReflectY.symm = solidTorusReflectY := rfl

@[simp] lemma solidTorusReflectY_involutive (p : SolidTorus) :
    solidTorusReflectY (solidTorusReflectY p) = p :=
  solidTorusReflectY.left_inv p

lemma solidTorusReflectY_norm (p : SolidTorus) :
    ‖((solidTorusReflectY p).1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ :=
  closedUnitBallReflectY_norm p.1

lemma solidTorusReflectY_isometry : Isometry solidTorusReflectY := by
  rw [isometry_iff_dist_eq]
  intro p₁ p₂
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [solidTorusReflectY_fst, solidTorusReflectY_snd,
    closedUnitBallReflectY_isometry.dist_eq]

lemma solidTorusReflectY_mem_boundary_iff {p : SolidTorus} :
    solidTorusReflectY p ∈ solidTorusBoundary ↔ p ∈ solidTorusBoundary := by
  rw [mem_solidTorusBoundary_iff, mem_solidTorusBoundary_iff, solidTorusReflectY_norm]

lemma solidTorusReflectY_mem_int_iff {p : SolidTorus} :
    solidTorusReflectY p ∈ intSolidTorus ↔ p ∈ intSolidTorus := by
  rw [mem_intSolidTorus_iff, mem_intSolidTorus_iff, solidTorusReflectY_norm]

lemma solidTorusReflectY_image_int :
    solidTorusReflectY '' intSolidTorus = intSolidTorus := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact solidTorusReflectY_mem_int_iff.mpr hq
  · intro hp
    exact ⟨solidTorusReflectY p, solidTorusReflectY_mem_int_iff.mpr hp,
      solidTorusReflectY_involutive p⟩

/-- Conjugate a `BoundaryFixingIsotopy` by any homeomorphism `τ : SolidTorus ≃ₜ SolidTorus` whose
inverse preserves `solidTorusBoundary`. -/
def BoundaryFixingIsotopy.conj (H : BoundaryFixingIsotopy) (τ : SolidTorus ≃ₜ SolidTorus)
    (hτB : ∀ p ∈ solidTorusBoundary, τ.symm p ∈ solidTorusBoundary) : BoundaryFixingIsotopy where
  toFun t := (τ.symm.trans (H.toFun t)).trans τ
  continuous_eval :=
    τ.continuous.comp (H.continuous_eval.comp
      (continuous_fst.prodMk (τ.symm.continuous.comp continuous_snd)))
  at_zero := by
    apply Homeomorph.ext
    intro p
    change τ (H.toFun 0 (τ.symm p)) = p
    rw [H.at_zero]
    exact τ.apply_symm_apply p
  fixes_boundary t p hp := by
    change τ (H.toFun t (τ.symm p)) = p
    rw [H.fixes_boundary t (τ.symm p) (hτB p hp)]
    exact τ.apply_symm_apply p

/-- Conjugate a `BoundaryFixingIsotopy` by the clasp-reversing reflection `solidTorusReflectY`. -/
noncomputable def BoundaryFixingIsotopy.conjReflectY (H : BoundaryFixingIsotopy) :
    BoundaryFixingIsotopy :=
  H.conj solidTorusReflectY (fun _ hp => solidTorusReflectY_mem_boundary_iff.mpr hp)

@[simp] lemma BoundaryFixingIsotopy.conjReflectY_apply (H : BoundaryFixingIsotopy)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) :
    (H.conjReflectY.toFun t) p = solidTorusReflectY (H.toFun t (solidTorusReflectY p)) := rfl

lemma BoundaryFixingIsotopy.conjReflectY_fst_eq {H : BoundaryFixingIsotopy}
    (hfst : ∀ p : SolidTorus, (H.toFun 1 p).1 = p.1) (p : SolidTorus) :
    ((H.conjReflectY.toFun 1) p).1 = p.1 := by
  change closedUnitBallReflectY (H.toFun 1 (solidTorusReflectY p)).1 = p.1
  rw [hfst (solidTorusReflectY p)]
  exact closedUnitBallReflectY_involutive p.1

/-- Orientation-preserving negative-clasp 3D Whitehead double in `SolidTorus = D² × S¹`, obtained
by conjugating `whiteheadEmb` by the orientation-reversing isometric reflection
`solidTorusReflectY : ((x, y), w) ↦ ((x, -y), w)`. -/
noncomputable def whiteheadEmbNeg : SolidTorusEmb where
  toFun := solidTorusReflectY ∘ whiteheadEmb.toFun ∘ solidTorusReflectY
  continuous_toFun :=
    solidTorusReflectY.continuous.comp
      (whiteheadEmb.continuous_toFun.comp solidTorusReflectY.continuous)
  injective :=
    solidTorusReflectY.injective.comp
      (whiteheadEmb.injective.comp solidTorusReflectY.injective)
  isOpen_image_int := by
    rw [Set.image_comp, Set.image_comp, solidTorusReflectY_image_int]
    exact solidTorusReflectY.isOpenMap _ whiteheadEmb.isOpen_image_int

@[simp] lemma whiteheadEmbNeg_toFun (p : SolidTorus) :
    whiteheadEmbNeg.toFun p = solidTorusReflectY (whiteheadEmb.toFun (solidTorusReflectY p)) := rfl

lemma whiteheadEmbNeg_range :
    Set.range whiteheadEmbNeg.toFun = solidTorusReflectY '' Set.range whiteheadEmb.toFun := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨whiteheadEmb.toFun (solidTorusReflectY p), ⟨solidTorusReflectY p, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨solidTorusReflectY q, by simp [whiteheadEmbNeg_toFun]⟩

lemma whiteheadEmbNeg_norm_le_half (p : SolidTorus) :
    ‖((whiteheadEmbNeg.toFun p).1 : Euc 2)‖ ≤ 1 / 2 := by
  rw [whiteheadEmbNeg_toFun, solidTorusReflectY_norm]
  exact whiteheadEmb_norm_le_half (solidTorusReflectY p)

lemma whiteheadEmbNeg_range_subset_int : Set.range whiteheadEmbNeg.toFun ⊆ intSolidTorus := by
  rintro _ ⟨p, rfl⟩
  rw [mem_intSolidTorus_iff]
  linarith [whiteheadEmbNeg_norm_le_half p]

lemma whiteheadEmbNeg_diam_eq :
    Metric.diam (Set.range whiteheadEmbNeg.toFun) = Metric.diam (Set.range whiteheadEmb.toFun) := by
  rw [whiteheadEmbNeg_range, solidTorusReflectY_isometry.diam_image]

lemma whiteheadEmbNeg_conj_eq (p : SolidTorus) :
    solidTorusReflectY (whiteheadEmbNeg.toFun (solidTorusReflectY p)) = whiteheadEmb.toFun p := by
  simp [whiteheadEmbNeg_toFun]

/-- **BKKPR Chapter 8 — Negative-Clasp Whitehead Interlacing Bound (`D_{W⁻}(k) ≤ 2k - 1`)**:
Obtained directly by conjugating `whitehead_interlacing_bound` via `solidTorusReflectY`. -/
theorem whiteheadEmbNeg_interlacing_bound {e : SolidTorus → SolidTorus} (he : Continuous e)
    {A B : Set SolidTorus} (hA : IsClosed A) (hB : IsClosed B) {k : ℕ}
    (h : HasInterlacing e A B k) :
    ∃ H : BoundaryFixingIsotopy,
      (∀ p : SolidTorus, (H.toFun 1 p).1 = p.1) ∧
      HasInterlacing (e ∘ H.toFun 1 ∘ whiteheadEmbNeg.toFun) A B (whiteheadStep k) := by
  have he' : Continuous (e ∘ solidTorusReflectY) := he.comp solidTorusReflectY.continuous
  have h' : HasInterlacing (e ∘ solidTorusReflectY) A B k :=
    h.of_comp_snd_eq solidTorusReflectY_snd
  obtain ⟨H, hfst, hW⟩ := whitehead_interlacing_bound he' hA hB h'
  refine ⟨H.conjReflectY, H.conjReflectY_fst_eq hfst, ?_⟩
  have hcomp : e ∘ H.conjReflectY.toFun 1 ∘ whiteheadEmbNeg.toFun =
      ((e ∘ solidTorusReflectY) ∘ H.toFun 1 ∘ whiteheadEmb.toFun) ∘ solidTorusReflectY := by
    funext p
    simp [whiteheadEmbNeg_toFun]
  rw [hcomp]
  exact hW.of_comp_snd_eq solidTorusReflectY_snd

/-- Signed 3D Whitehead double embedding in `SolidTorus = D² × S¹`:
`true` selects `whiteheadEmb` (`Wh⁺`), and `false` selects `whiteheadEmbNeg` (`Wh⁻`). -/
noncomputable def whiteheadEmbSigned (pos : Bool) : SolidTorusEmb :=
  if pos then whiteheadEmb else whiteheadEmbNeg

@[simp] lemma whiteheadEmbSigned_true : whiteheadEmbSigned true = whiteheadEmb := rfl

@[simp] lemma whiteheadEmbSigned_false : whiteheadEmbSigned false = whiteheadEmbNeg := rfl

lemma whiteheadEmbSigned_norm_le_half (pos : Bool) (p : SolidTorus) :
    ‖(((whiteheadEmbSigned pos).toFun p).1 : Euc 2)‖ ≤ 1 / 2 := by
  cases pos
  · exact whiteheadEmbNeg_norm_le_half p
  · exact whiteheadEmb_norm_le_half p

lemma whiteheadEmbSigned_range_subset_int (pos : Bool) :
    Set.range (whiteheadEmbSigned pos).toFun ⊆ intSolidTorus := by
  cases pos
  · exact whiteheadEmbNeg_range_subset_int
  · exact whiteheadEmb_range_subset_int

lemma whiteheadEmbSigned_conj_reflect (pos : Bool) (p : SolidTorus) :
    solidTorusReflectY ((whiteheadEmbSigned pos).toFun (solidTorusReflectY p)) =
      (whiteheadEmbSigned (!pos)).toFun p := by
  cases pos
  · exact whiteheadEmbNeg_conj_eq p
  · rfl

lemma whiteheadEmbSigned_diam_eq (pos : Bool) :
    Metric.diam (Set.range (whiteheadEmbSigned pos).toFun) =
      Metric.diam (Set.range whiteheadEmb.toFun) := by
  cases pos
  · exact whiteheadEmbNeg_diam_eq
  · rfl

/-- Unified signed Whitehead interlacing bound (`D_{W^±}(k) ≤ 2k - 1`) for both clasp signs. -/
theorem whiteheadEmbSigned_interlacing_bound (pos : Bool)
    {e : SolidTorus → SolidTorus} (he : Continuous e)
    {A B : Set SolidTorus} (hA : IsClosed A) (hB : IsClosed B) {k : ℕ}
    (h : HasInterlacing e A B k) :
    ∃ H : BoundaryFixingIsotopy,
      (∀ p : SolidTorus, (H.toFun 1 p).1 = p.1) ∧
      HasInterlacing (e ∘ H.toFun 1 ∘ (whiteheadEmbSigned pos).toFun) A B (whiteheadStep k) := by
  cases pos
  · exact whiteheadEmbNeg_interlacing_bound he hA hB h
  · exact whitehead_interlacing_bound he hA hB h

/-! ## Part 2: Generalized Radial Squeeze & Disjoint-Support Isotopy Composition -/

/-- Compactness bound: any compact subset of `intSolidTorus` has radial norm bounded by some
`R ∈ (0, 1)`. -/
lemma exists_radius_lt_one_of_isCompact_subset_int {K : Set SolidTorus}
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ intSolidTorus) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ p ∈ K, ‖(p.1 : Euc 2)‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun _ hp => False.elim hp⟩
  · have hcont : Continuous (fun p : SolidTorus => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨p₀, hp₀K, hp₀max⟩ := hK_cpt.exists_isMaxOn hne hcont.continuousOn
    have hp₀lt : ‖(p₀.1 : Euc 2)‖ < 1 := (mem_intSolidTorus_iff).mp (hK_sub hp₀K)
    refine ⟨max (1 / 2) ‖(p₀.1 : Euc 2)‖, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) hp₀lt, fun p hp => ?_⟩
    exact (hp₀max hp).trans (le_max_right _ _)

/-- Generalized radial squeeze ratio `r ↦ ψ(r) / r` mapping `[0, R] → [0, ρ]` linearly and
`[R, 1] → [ρ, 1]` linearly for arbitrary `0 < ρ < R < 1`. -/
private noncomputable def squeezeRatioFrom (R ρ r : ℝ) : ℝ :=
  if r ≤ R then ρ / R else (ρ + (1 - ρ) * (r - R) / (1 - R)) / r

private lemma continuousOn_squeezeRatioFrom {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ContinuousOn (squeezeRatioFrom R ρ) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (squeezeRatioFrom R ρ) (Set.Icc 0 R) := by
    refine (continuousOn_const (c := ρ / R)).congr fun r hr => ?_
    unfold squeezeRatioFrom
    rw [ite_eq_left hr.2]
  have h2 : ContinuousOn (squeezeRatioFrom R ρ) (Set.Icc R 1) := by
    have heq : Set.EqOn (squeezeRatioFrom R ρ)
        (fun r => (ρ + (1 - ρ) * (r - R) / (1 - R)) / r) (Set.Icc R 1) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · simp [squeezeRatioFrom]
      · unfold squeezeRatioFrom
        rw [ite_eq_right (not_le.mpr hgt)]
    refine ContinuousOn.congr ?_ heq
    have h1R : (1 - R : ℝ) ≠ 0 := by linarith
    refine ContinuousOn.div ?_ continuousOn_id fun r hr => by linarith [hr.1]
    fun_prop
  have hunion := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  refine hunion.mono fun r hr => ?_
  rcases le_total r R with hle | hge
  · exact Or.inl ⟨hr.1, hle⟩
  · exact Or.inr ⟨hge, hr.2⟩

private lemma squeezeRatioFrom_mul {R : ℝ} (hR0 : 0 < R) (ρ r : ℝ) :
    squeezeRatioFrom R ρ r * r =
      if r ≤ R then (ρ / R) * r else ρ + (1 - ρ) * (r - R) / (1 - R) := by
  unfold squeezeRatioFrom
  split_ifs with h
  · rfl
  · have hpos : r ≠ 0 := by linarith
    exact div_mul_cancel₀ _ hpos

private noncomputable def squeezeMultFrom (R ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℝ :=
  (1 - t.1) + t.1 * squeezeRatioFrom R ρ r

private noncomputable def squeezeRadFrom (R ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℝ :=
  (1 - t.1) * r + t.1 * (if r ≤ R then (ρ / R) * r else ρ + (1 - ρ) * (r - R) / (1 - R))

private lemma squeezeMultFrom_mul {R : ℝ} (hR0 : 0 < R) (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (r : ℝ) :
    squeezeMultFrom R ρ t r * r = squeezeRadFrom R ρ t r := by
  dsimp [squeezeMultFrom, squeezeRadFrom]
  rw [add_mul, mul_assoc, squeezeRatioFrom_mul hR0 ρ r]

private lemma squeezeMultFrom_pos {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) (t : Set.Icc (0 : ℝ) 1) {r : ℝ} :
    0 < squeezeMultFrom R ρ t r := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsr : 0 < squeezeRatioFrom R ρ r := by
    unfold squeezeRatioFrom
    split_ifs with h
    · exact div_pos hρ0 hR0
    · have hrR : 0 < r - R := by linarith
      have hr0 : 0 < r := by linarith
      have hterm : 0 < (1 - ρ) * (r - R) / (1 - R) := div_pos (mul_pos h1ρ hrR) h1R
      exact div_pos (by linarith) hr0
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos
  · dsimp [squeezeMultFrom]; rw [← h0]; norm_num
  · dsimp [squeezeMultFrom]; nlinarith [t.2.2]

private lemma squeezeRadFrom_strictMono {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) (t : Set.Icc (0 : ℝ) 1) :
    StrictMonoOn (squeezeRadFrom R ρ t) (Set.Icc 0 1) := by
  intro a _ b _ hab
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hslope1 : 0 < ρ / R := div_pos hρ0 hR0
  have hslope2 : 0 < (1 - ρ) / (1 - R) := div_pos h1ρ h1R
  have hpsi : (if a ≤ R then (ρ / R) * a else ρ + (1 - ρ) * (a - R) / (1 - R)) <
      (if b ≤ R then (ρ / R) * b else ρ + (1 - ρ) * (b - R) / (1 - R)) := by
    split_ifs with ha1 hb1 hb1
    · exact mul_lt_mul_of_pos_left hab hslope1
    · have h1 : (ρ / R) * a ≤ ρ := by
        calc (ρ / R) * a ≤ (ρ / R) * R := mul_le_mul_of_nonneg_left ha1 hslope1.le
          _ = ρ := div_mul_cancel₀ ρ hR0.ne'
      have h2 : 0 < (1 - ρ) * (b - R) / (1 - R) := div_pos (mul_pos h1ρ (by linarith)) h1R
      linarith
    · linarith
    · have hsub : (1 - ρ) * (a - R) / (1 - R) < (1 - ρ) * (b - R) / (1 - R) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) h1ρ) h1R
      linarith
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · dsimp [squeezeRadFrom]; rw [← h0]; linarith
  · dsimp [squeezeRadFrom]; nlinarith

private lemma squeezeRadFrom_zero (R ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (hR0 : 0 < R) :
    squeezeRadFrom R ρ t 0 = 0 := by
  dsimp [squeezeRadFrom]
  rw [ite_eq_left hR0.le]
  ring

private lemma squeezeRadFrom_one {R : ℝ} (hR1 : R < 1) (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    squeezeRadFrom R ρ t 1 = 1 := by
  dsimp [squeezeRadFrom]
  rw [ite_eq_right (not_le.mpr hR1)]
  have h1R : (1 - R : ℝ) ≠ 0 := by linarith
  field_simp [h1R]
  ring

private lemma squeezeRadFrom_le_one {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) (t : Set.Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    squeezeRadFrom R ρ t r ≤ 1 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · exact (squeezeRadFrom_one hR1 ρ t).le
  · exact ((squeezeRadFrom_strictMono hR0 hR1 hρ0 hρR t) ⟨hr0, hr1⟩ ⟨by norm_num, le_rfl⟩ hlt).le.trans
      (squeezeRadFrom_one hR1 ρ t).le

private noncomputable def radialSqueezeFromFun {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) : SolidTorus :=
  (⟨squeezeMultFrom R ρ t ‖(p.1 : Euc 2)‖ • (p.1 : Euc 2), by
    show squeezeMultFrom R ρ t ‖(p.1 : Euc 2)‖ • (p.1 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hn0 : 0 ≤ ‖(p.1 : Euc 2)‖ := norm_nonneg _
    have hn1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 p.1
    rw [abs_of_pos (squeezeMultFrom_pos hR0 hR1 hρ0 hρR t), squeezeMultFrom_mul hR0]
    exact squeezeRadFrom_le_one hR0 hR1 hρ0 hρR t hn0 hn1⟩, p.2)

/-- Generalized radial squeeze isotopy on `SolidTorus`: fixes `solidTorusBoundary`, preserves the
`S¹`-coordinate identically, and at `t = 1` maps `{p | ‖p.1‖ ≤ R}` into `{p | ‖p.1‖ ≤ ρ}` for any
`0 < ρ < R < 1`. -/
noncomputable def radialSqueezeFrom {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) : BoundaryFixingIsotopy :=
  BoundaryFixingIsotopy.ofBijective (radialSqueezeFromFun hR0 hR1 hρ0 hρR)
    (by
      refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_snd)
      have hnorm : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => ‖(q.2.1 : Euc 2)‖) :=
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm
      have hratio : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus =>
          squeezeRatioFrom R ρ ‖(q.2.1 : Euc 2)‖) :=
        (continuousOn_squeezeRatioFrom hR0 hR1).comp_continuous hnorm fun q =>
          ⟨norm_nonneg _, norm_closedUnitBall2 q.2.1⟩
      have ht : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => q.1.1) :=
        continuous_subtype_val.comp continuous_fst
      exact (((continuous_const.sub ht).add (ht.mul hratio)).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    (fun t => by
      constructor
      · rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
        have hw : w₁ = w₂ := congrArg Prod.snd h
        subst hw
        have hz_vec : squeezeMultFrom R ρ t ‖(z₁ : Euc 2)‖ • (z₁ : Euc 2) =
            squeezeMultFrom R ρ t ‖(z₂ : Euc 2)‖ • (z₂ : Euc 2) :=
          congrArg (fun p : SolidTorus => (p.1 : Euc 2)) h
        have hn1_le : ‖(z₁ : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 z₁
        have hn2_le : ‖(z₂ : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 z₂
        have hnorm_eq : squeezeRadFrom R ρ t ‖(z₁ : Euc 2)‖ = squeezeRadFrom R ρ t ‖(z₂ : Euc 2)‖ := by
          have h' := congrArg norm hz_vec
          simp only [norm_smul, Real.norm_eq_abs,
            abs_of_pos (squeezeMultFrom_pos hR0 hR1 hρ0 hρR t),
            squeezeMultFrom_mul hR0] at h'
          exact h'
        have hr_eq : ‖(z₁ : Euc 2)‖ = ‖(z₂ : Euc 2)‖ :=
          (squeezeRadFrom_strictMono hR0 hR1 hρ0 hρR t).injOn
            ⟨norm_nonneg _, hn1_le⟩ ⟨norm_nonneg _, hn2_le⟩ hnorm_eq
        rw [hr_eq] at hz_vec
        have hz_eq : (z₁ : Euc 2) = (z₂ : Euc 2) :=
          smul_right_injective (Euc 2) (squeezeMultFrom_pos hR0 hR1 hρ0 hρR t).ne' hz_vec
        exact Prod.ext (Subtype.ext hz_eq) rfl
      · rintro ⟨z, w⟩
        have hnz0 : 0 ≤ ‖(z : Euc 2)‖ := norm_nonneg _
        have hnz1 : ‖(z : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 z
        have hrad_cont : ContinuousOn (squeezeRadFrom R ρ t) (Set.Icc 0 1) :=
          ((continuousOn_squeezeRatioFrom hR0 hR1).const_mul t.1 |>.const_add (1 - t.1) |>.mul
            continuousOn_id).congr fun r _ => (squeezeMultFrom_mul hR0 ρ t r).symm
        have hmem : ‖(z : Euc 2)‖ ∈ Set.Icc (squeezeRadFrom R ρ t 0) (squeezeRadFrom R ρ t 1) := by
          rw [squeezeRadFrom_zero R ρ t hR0, squeezeRadFrom_one hR1 ρ t]
          exact ⟨hnz0, hnz1⟩
        obtain ⟨r, hr, hrad_r⟩ :=
          intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hrad_cont hmem
        by_cases hz0 : (z : Euc 2) = 0
        · refine ⟨(⟨0, by simp [ClosedUnitBall]⟩, w), ?_⟩
          apply Prod.ext
          · apply Subtype.ext; simp [radialSqueezeFromFun, hz0]
          · rfl
        · have hnz_pos : 0 < ‖(z : Euc 2)‖ := norm_pos_iff.mpr hz0
          have hr_pos : 0 < r := by
            rcases eq_or_lt_of_le hr.1 with rfl | hpos
            · rw [squeezeRadFrom_zero R ρ t hR0] at hrad_r; linarith
            · exact hpos
          let z' : ClosedUnitBall 2 := ⟨(r / ‖(z : Euc 2)‖) • (z : Euc 2), by
            show (r / ‖(z : Euc 2)‖) • (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hr_pos hnz_pos), div_mul_cancel₀ _ hnz_pos.ne']
            exact hr.2⟩
          have hz'_norm : ‖(z' : Euc 2)‖ = r := by
            simp only [z', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hnz_pos),
              div_mul_cancel₀ _ hnz_pos.ne']
          refine ⟨(z', w), ?_⟩
          apply Prod.ext
          · apply Subtype.ext
            change squeezeMultFrom R ρ t ‖(z' : Euc 2)‖ • (z' : Euc 2) = (z : Euc 2)
            rw [hz'_norm]
            simp only [z', smul_smul]
            have hmul : squeezeMultFrom R ρ t r * (r / ‖(z : Euc 2)‖) = 1 := by
              rw [← mul_div_assoc, squeezeMultFrom_mul hR0, hrad_r, div_self hnz_pos.ne']
            rw [hmul, one_smul]
          · rfl)
    (fun ⟨z, w⟩ => by
      apply Prod.ext
      · apply Subtype.ext; simp [radialSqueezeFromFun, squeezeMultFrom]
      · rfl)
    (fun t ⟨z, w⟩ hp => by
      have hz1 : ‖(z : Euc 2)‖ = 1 := by
        have h : (z : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1 := hp
        rwa [Metric.mem_sphere, dist_zero_right] at h
      have hsr1 : squeezeRatioFrom R ρ 1 = 1 := by
        unfold squeezeRatioFrom
        rw [ite_eq_right (not_le.mpr hR1)]
        have h1R : (1 - R : ℝ) ≠ 0 := by linarith
        field_simp [h1R]
        ring
      apply Prod.ext
      · apply Subtype.ext
        change squeezeMultFrom R ρ t ‖(z : Euc 2)‖ • (z : Euc 2) = (z : Euc 2)
        rw [hz1]
        have hm1 : squeezeMultFrom R ρ t 1 = 1 := by dsimp [squeezeMultFrom]; rw [hsr1]; ring
        rw [hm1, one_smul]
      · rfl)

lemma radialSqueezeFrom_snd {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) :
    ((radialSqueezeFrom hR0 hR1 hρ0 hρR).toFun t p).2 = p.2 := rfl

lemma radialSqueezeFrom_at_one_norm_le {R ρ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hρ0 : 0 < ρ) (hρR : ρ < R) {p : SolidTorus} (hp : ‖(p.1 : Euc 2)‖ ≤ R) :
    ‖(((radialSqueezeFrom hR0 hR1 hρ0 hρR).toFun 1 p).1 : Euc 2)‖ ≤ ρ := by
  change ‖squeezeMultFrom R ρ 1 ‖(p.1 : Euc 2)‖ • (p.1 : Euc 2)‖ ≤ ρ
  have hm : squeezeMultFrom R ρ 1 ‖(p.1 : Euc 2)‖ = ρ / R := by
    dsimp [squeezeMultFrom, squeezeRatioFrom]
    rw [ite_eq_left hp]
    ring
  rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0 hR0)]
  calc (ρ / R) * ‖(p.1 : Euc 2)‖ ≤ (ρ / R) * R :=
        mul_le_mul_of_nonneg_left hp (div_nonneg hρ0.le hR0.le)
    _ = ρ := div_mul_cancel₀ ρ hR0.ne'

/-- Compose independent `BoundaryFixingIsotopy`s supported inside a finite pairwise disjoint family
of interior `SolidTorusEmb`s into a single `BoundaryFixingIsotopy` on `SolidTorus`. -/
theorem composeDisjointBoundaryFixingIsotopies {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (E : α → SolidTorusEmb)
    (hsub : ∀ a ∈ L, Set.range (E a).toFun ⊆ intSolidTorus)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (Set.range (E a).toFun) (Set.range (E b).toFun))
    (H : α → BoundaryFixingIsotopy) :
    ∃ H_tot : BoundaryFixingIsotopy,
      (∀ a ∈ L, ∀ p : SolidTorus, H_tot.toFun 1 ((E a).toFun p) = (E a).toFun ((H a).toFun 1 p)) ∧
      (∀ a ∈ L, ∀ t, ∀ x ∈ Set.range (E a).toFun, H_tot.toFun t x ∈ Set.range (E a).toFun) := by
  obtain ⟨h, hisot, hact⟩ := SolidTorusEmb.exists_composeDisjointIsotopies L hL E hdisj H
  rcases hisot with ⟨F, hF_cont, hF_0, hF_1, hF_pres⟩
  have hF_bdry : ∀ t, ∀ p ∈ solidTorusBoundary, F t p = p := by
    intro t p hpB
    apply (hF_pres t).1 p
    intro T hT hpT
    rcases Finset.mem_image.mp hT with ⟨a, ha, rfl⟩
    exact mem_solidTorusBoundary_iff_not_int.mp hpB (hsub a (List.mem_toFinset.mp ha) hpT)
  refine ⟨⟨F, hF_cont, hF_0, hF_bdry⟩, ?_, ?_⟩
  · intro a ha p
    change F 1 ((E a).toFun p) = (E a).toFun ((H a).toFun 1 p)
    rw [hF_1]
    exact hact a ha p
  · intro a ha t x hx
    exact (hF_pres t).2 (Set.range (E a).toFun)
      (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)) x hx

/-! ## Part 3: Generalized Parallel-Before-Bing & Parallel-Before-Signed-Whitehead Specs -/

private lemma pairwise_flatMap_disjoint {α β : Type*} {L : List α} {f : α → List β}
    {R : β → β → Prop}
    (hinner : ∀ a ∈ L, (f a).Pairwise R)
    (houter : L.Pairwise fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (L.flatMap f).Pairwise R := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at houter
    refine ⟨hinner a List.mem_cons_self,
      ih (fun x hx => hinner x (List.mem_cons_of_mem a hx)) houter.2, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rcases List.mem_flatMap.mp hb₂ with ⟨a₂, ha₂, hb₂'⟩
    exact houter.1 a₂ ha₂ b₁ hb₁ b₂ hb₂'

private lemma pairwise_getElem_of_symm {α : Type*} {L : List α} {R : α → α → Prop}
    (hP : L.Pairwise R) (hsymm : ∀ {x y}, R x y → R y x)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    R L[i] L[j] := by
  rw [List.pairwise_iff_getElem] at hP
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hP i j hi hj hlt
  · exact hsymm (hP j i hj hi hgt)

private lemma range_comp_subset_left {e₁ e₂ : SolidTorusEmb}
    (hsub : Set.range e₂.toFun ⊆ intSolidTorus) :
    Set.range (e₁.comp e₂ hsub).toFun ⊆ Set.range e₁.toFun :=
  Set.range_comp_subset_range e₂.toFun e₁.toFun

/-- Specification of the child solid tori at a single Bing-type stage node. -/
inductive BingNodeSpec where
  /-- Standard unramified single Bing double `[bingL, bingR]`. -/
  | single : BingNodeSpec
  /-- Legacy Bing-before-parallel ramification (`RamifiedBWSpec` convention):
  `nL` parallel copies inside `bingL` and `nR` parallel copies inside `bingR`. -/
  | ramified (nL nR : ℕ) (hnL : 0 < nL) (hnR : 0 < nR) : BingNodeSpec
  /-- **Parallel-before-Bing** (BKKPR Ch. 13.2 genus-`g` surface stage):
  `g ≥ 1` pairwise disjoint parallel copies `parallelCopy g hg j`, with an unramified
  Bing double `(bingL, bingR)` inside each copy `j : Fin g`. -/
  | parallel (g : ℕ) (hg : 0 < g) : BingNodeSpec
  /-- **Parallel-before-ramified-Bing**: `g ≥ 1` pairwise disjoint parallel copies
  `parallelCopy g hg j`, and inside each copy `j : Fin g`, a Bing double whose left
  and right tubes are further ramified into `nL j` and `nR j` parallel copies. -/
  | parallelRamified (g : ℕ) (hg : 0 < g) (nL nR : Fin g → ℕ)
      (hnL : ∀ j, 0 < nL j) (hnR : ∀ j, 0 < nR j) : BingNodeSpec

namespace BingNodeSpec

private noncomputable def bingLParallel (nL : ℕ) (hnL : 0 < nL) (a : Fin nL) : SolidTorusEmb :=
  bingL.comp (parallelCopy nL hnL a) (parallelCopy_range_subset_int _ _)

private noncomputable def bingRParallel (nR : ℕ) (hnR : 0 < nR) (b : Fin nR) : SolidTorusEmb :=
  bingR.comp (parallelCopy nR hnR b) (parallelCopy_range_subset_int _ _)

private lemma bingLParallel_range_subset_int {nL : ℕ} (hnL : 0 < nL) (a : Fin nL) :
    Set.range (bingLParallel nL hnL a).toFun ⊆ intSolidTorus :=
  (range_comp_subset_left _).trans bingL_range_subset_int

private lemma bingRParallel_range_subset_int {nR : ℕ} (hnR : 0 < nR) (b : Fin nR) :
    Set.range (bingRParallel nR hnR b).toFun ⊆ intSolidTorus :=
  (range_comp_subset_left _).trans bingR_range_subset_int

/-- Explicit list of child `SolidTorusEmb`s specified by a `BingNodeSpec`. -/
noncomputable def children : BingNodeSpec → List SolidTorusEmb
  | .single => [bingL, bingR]
  | .ramified nL nR hnL hnR =>
      ((List.finRange nL).map fun a => bingLParallel nL hnL a) ++
      ((List.finRange nR).map fun b => bingRParallel nR hnR b)
  | .parallel g hg =>
      ((List.finRange g).map fun j => (parallelCopy g hg j).comp bingL bingL_range_subset_int) ++
      ((List.finRange g).map fun j => (parallelCopy g hg j).comp bingR bingR_range_subset_int)
  | .parallelRamified g hg nL nR hnL hnR =>
      (List.finRange g).flatMap fun j =>
        ((List.finRange (nL j)).map fun a =>
            (parallelCopy g hg j).comp (bingLParallel (nL j) (hnL j) a)
              (bingLParallel_range_subset_int (hnL j) a)) ++
        ((List.finRange (nR j)).map fun b =>
            (parallelCopy g hg j).comp (bingRParallel (nR j) (hnR j) b)
              (bingRParallel_range_subset_int (hnR j) b))

@[simp] lemma children_length_single : BingNodeSpec.single.children.length = 2 := rfl

@[simp] lemma children_length_ramified (nL nR : ℕ) (hnL : 0 < nL) (hnR : 0 < nR) :
    (BingNodeSpec.ramified nL nR hnL hnR).children.length = nL + nR := by
  simp [children]

@[simp] lemma children_length_parallel (g : ℕ) (hg : 0 < g) :
    (BingNodeSpec.parallel g hg).children.length = g + g := by
  simp [children]

lemma children_getElem_parallel_left {g : ℕ} (hg : 0 < g) {c : ℕ} (hc : c < g) :
    (BingNodeSpec.parallel g hg).children[c]'(by simp [children]; omega) =
      (parallelCopy g hg ⟨c, hc⟩).comp bingL bingL_range_subset_int := by
  simp [children, List.getElem_append_left, hc]

lemma children_getElem_parallel_right {g : ℕ} (hg : 0 < g) {c : ℕ} (hc1 : g ≤ c) (hc2 : c < g + g) :
    (BingNodeSpec.parallel g hg).children[c]'(by simp [children]; omega) =
      (parallelCopy g hg ⟨c - g, by omega⟩).comp bingR bingR_range_subset_int := by
  simp [children, List.getElem_append_right, hc1]

lemma children_length_pos (node : BingNodeSpec) : 0 < node.children.length := by
  cases node with
  | single => simp [children]
  | ramified nL nR hnL hnR =>
    simp [children]; omega
  | parallel g hg =>
    simp [children]; omega
  | parallelRamified g hg nL nR hnL hnR =>
    have hne : (BingNodeSpec.parallelRamified g hg nL nR hnL hnR).children ≠ [] := by
      intro hemp
      have h0 : (⟨0, hg⟩ : Fin g) ∈ List.finRange g := List.mem_finRange _
      have ha : (⟨0, hnL ⟨0, hg⟩⟩ : Fin (nL ⟨0, hg⟩)) ∈ List.finRange (nL ⟨0, hg⟩) :=
        List.mem_finRange _
      have hmem : (parallelCopy g hg ⟨0, hg⟩).comp
            (bingLParallel (nL ⟨0, hg⟩) (hnL ⟨0, hg⟩) ⟨0, hnL ⟨0, hg⟩⟩)
            (bingLParallel_range_subset_int (hnL ⟨0, hg⟩) ⟨0, hnL ⟨0, hg⟩⟩) ∈
          (BingNodeSpec.parallelRamified g hg nL nR hnL hnR).children := by
        simp only [children, List.mem_flatMap, List.mem_append, List.mem_map]
        exact ⟨⟨0, hg⟩, h0, Or.inl ⟨⟨0, hnL ⟨0, hg⟩⟩, ha, rfl⟩⟩
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    exact List.length_pos_iff.mpr hne

lemma children_range_subset_int (node : BingNodeSpec) :
    ∀ e ∈ node.children, Set.range e.toFun ⊆ intSolidTorus := by
  cases node with
  | single =>
    intro e he
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact bingL_range_subset_int
    · exact bingR_range_subset_int
  | ramified nL nR hnL hnR =>
    intro e he
    simp only [children, List.mem_append, List.mem_map] at he
    rcases he with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
    · exact bingLParallel_range_subset_int hnL a
    · exact bingRParallel_range_subset_int hnR b
  | parallel g hg =>
    intro e he
    simp only [children, List.mem_append, List.mem_map] at he
    rcases he with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · exact (range_comp_subset_left _).trans (parallelCopy_range_subset_int hg j)
    · exact (range_comp_subset_left _).trans (parallelCopy_range_subset_int hg j)
  | parallelRamified g hg nL nR hnL hnR =>
    intro e he
    simp only [children, List.mem_flatMap, List.mem_append, List.mem_map] at he
    rcases he with ⟨j, -, ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩⟩
    · exact (range_comp_subset_left _).trans (parallelCopy_range_subset_int hg j)
    · exact (range_comp_subset_left _).trans (parallelCopy_range_subset_int hg j)

private lemma disjoint_range_comp_left {e : SolidTorusEmb} {c₁ c₂ : SolidTorusEmb}
    (h1 : Set.range c₁.toFun ⊆ intSolidTorus) (h2 : Set.range c₂.toFun ⊆ intSolidTorus)
    (hdisj : Disjoint (Set.range c₁.toFun) (Set.range c₂.toFun)) :
    Disjoint (Set.range (e.comp c₁ h1).toFun) (Set.range (e.comp c₂ h2).toFun) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  exact Set.disjoint_left.mp hdisj ⟨p₁, rfl⟩ ⟨p₂, e.injective hEq⟩

private lemma pairwise_disjoint_ramified_aux (nL nR : ℕ) (hnL : 0 < nL) (hnR : 0 < nR) :
    (((List.finRange nL).map fun a => bingLParallel nL hnL a) ++
     ((List.finRange nR).map fun b => bingRParallel nR hnR b)).Pairwise
      (fun e₁ e₂ => Disjoint (Set.range e₁.toFun) (Set.range e₂.toFun)) := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.nodup_finRange nL).imp fun {a₁ a₂} hne =>
      disjoint_range_comp_left _ _ (disjoint_range_parallelCopy hnL hne)
  · rw [List.pairwise_map]
    exact (List.nodup_finRange nR).imp fun {b₁ b₂} hne =>
      disjoint_range_comp_left _ _ (disjoint_range_parallelCopy hnR hne)
  · intro e₁ he₁ e₂ he₂
    rcases List.mem_map.mp he₁ with ⟨a, -, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨b, -, rfl⟩
    exact disjoint_range_bingL_bingR.mono
      (range_comp_subset_left _) (range_comp_subset_left _)

lemma children_pairwise_disjoint (node : BingNodeSpec) :
    node.children.Pairwise (fun e₁ e₂ => Disjoint (Set.range e₁.toFun) (Set.range e₂.toFun)) := by
  cases node with
  | single =>
    simp only [children, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true]
    exact ⟨disjoint_range_bingL_bingR, by simp⟩
  | ramified nL nR hnL hnR =>
    exact pairwise_disjoint_ramified_aux nL nR hnL hnR
  | parallel g hg =>
    unfold children
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_finRange g).imp fun {j₁ j₂} hne =>
        (disjoint_range_parallelCopy hg hne).mono
          (range_comp_subset_left _) (range_comp_subset_left _)
    · rw [List.pairwise_map]
      exact (List.nodup_finRange g).imp fun {j₁ j₂} hne =>
        (disjoint_range_parallelCopy hg hne).mono
          (range_comp_subset_left _) (range_comp_subset_left _)
    · intro e₁ he₁ e₂ he₂
      rcases List.mem_map.mp he₁ with ⟨j₁, -, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨j₂, -, rfl⟩
      by_cases hEq : j₁ = j₂
      · subst hEq
        exact disjoint_range_comp_left _ _ disjoint_range_bingL_bingR
      · exact (disjoint_range_parallelCopy hg hEq).mono
          (range_comp_subset_left _) (range_comp_subset_left _)
  | parallelRamified g hg nL nR hnL hnR =>
    unfold children
    refine pairwise_flatMap_disjoint ?_ ?_
    · intro j _
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (List.nodup_finRange (nL j)).imp fun {a₁ a₂} hne =>
          disjoint_range_comp_left _ _
            (disjoint_range_comp_left _ _ (disjoint_range_parallelCopy (hnL j) hne))
      · rw [List.pairwise_map]
        exact (List.nodup_finRange (nR j)).imp fun {b₁ b₂} hne =>
          disjoint_range_comp_left _ _
            (disjoint_range_comp_left _ _ (disjoint_range_parallelCopy (hnR j) hne))
      · intro e₁ he₁ e₂ he₂
        rcases List.mem_map.mp he₁ with ⟨a, -, rfl⟩
        rcases List.mem_map.mp he₂ with ⟨b, -, rfl⟩
        refine disjoint_range_comp_left _ _ ?_
        exact disjoint_range_bingL_bingR.mono
          (range_comp_subset_left _) (range_comp_subset_left _)
    · refine (List.nodup_finRange g).imp fun {j₁ j₂} hne e₁ he₁ e₂ he₂ => ?_
      have h1 : Set.range e₁.toFun ⊆ Set.range (parallelCopy g hg j₁).toFun := by
        simp only [List.mem_append, List.mem_map] at he₁
        rcases he₁ with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩ <;> exact range_comp_subset_left _
      have h2 : Set.range e₂.toFun ⊆ Set.range (parallelCopy g hg j₂).toFun := by
        simp only [List.mem_append, List.mem_map] at he₂
        rcases he₂ with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩ <;> exact range_comp_subset_left _
      exact (disjoint_range_parallelCopy hg hne).mono h1 h2

/-- Uniform radial bound `R ∈ (0, 1)` and single-step Bing rotation trick (`k ↦ bingStep k`) for
every `BingNodeSpec` — including parallel-before-Bing via disjoint-support isotopy composition. -/
theorem exists_radius_and_step (node : BingNodeSpec) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      ∀ {e₀ : SolidTorus → SolidTorus}, Continuous e₀ →
      ∀ {A B : Set SolidTorus}, IsClosed A → IsClosed B →
      ∀ {k : ℕ}, HasInterlacing e₀ A B k →
      ∃ H : BoundaryFixingIsotopy,
        (∀ child ∈ node.children,
          HasInterlacing (e₀ ∘ H.toFun 1 ∘ child.toFun) A B (bingStep k)) ∧
        (∀ child ∈ node.children, ∀ p : SolidTorus,
          ‖((H.toFun 1 (child.toFun p)).1 : Euc 2)‖ ≤ R) := by
  classical
  cases node with
  | single =>
    refine ⟨1 / 2, by norm_num, by norm_num, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    obtain ⟨H, hfst, hL, hR⟩ := bing_rotation_trick he₀ hA hB hint₀
    refine ⟨H, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl
      · exact hL
      · exact hR
    · intro child hch p
      rw [hfst]
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl
      · exact bingL_norm_le_half p
      · exact bingR_norm_le_half p
  | ramified nL nR hnL hnR =>
    refine ⟨1 / 2, by norm_num, by norm_num, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    obtain ⟨H, hfst, hL, hR⟩ := bing_rotation_trick he₀ hA hB hint₀
    refine ⟨H, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_append, List.mem_map] at hch
      rcases hch with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
      · exact hL.of_comp_snd_eq (parallelCopy_snd hnL a)
      · exact hR.of_comp_snd_eq (parallelCopy_snd hnR b)
    · intro child hch p
      rw [hfst]
      simp only [children, List.mem_append, List.mem_map] at hch
      rcases hch with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
      · exact bingL_norm_le_half _
      · exact bingR_norm_le_half _
  | parallel g hg =>
    let K : Set SolidTorus := ⋃ j : Fin g, Set.range (parallelCopy g hg j).toFun
    have hK_cpt : IsCompact K := isCompact_iUnion fun j => (parallelCopy g hg j).isCompact_range
    have hK_sub : K ⊆ intSolidTorus := Set.iUnion_subset fun j => parallelCopy_range_subset_int hg j
    obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_lt_one_of_isCompact_subset_int hK_cpt hK_sub
    refine ⟨R, hR0, hR1, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    have hbuild : ∀ j : Fin g, ∃ Hj : BoundaryFixingIsotopy,
        HasInterlacing ((e₀ ∘ (parallelCopy g hg j).toFun) ∘ Hj.toFun 1 ∘ bingL.toFun) A B
          (bingStep k) ∧
        HasInterlacing ((e₀ ∘ (parallelCopy g hg j).toFun) ∘ Hj.toFun 1 ∘ bingR.toFun) A B
          (bingStep k) := fun j => by
      obtain ⟨Hj, -, hL, hR⟩ := bing_rotation_trick (he₀.comp (parallelCopy g hg j).continuous_toFun)
        hA hB (hint₀.of_comp_snd_eq (parallelCopy_snd hg j))
      exact ⟨Hj, hL, hR⟩
    let Hj : Fin g → BoundaryFixingIsotopy := fun j => Classical.choose (hbuild j)
    obtain ⟨H_tot, hact, -⟩ := composeDisjointBoundaryFixingIsotopies
      (List.finRange g) (List.nodup_finRange g) (parallelCopy g hg)
      (fun j _ => parallelCopy_range_subset_int hg j)
      (fun j₁ _ j₂ _ hne => disjoint_range_parallelCopy hg hne) Hj
    refine ⟨H_tot, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_append, List.mem_map] at hch
      rcases hch with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
      · have hcomp : e₀ ∘ H_tot.toFun 1 ∘
            ((parallelCopy g hg j).comp bingL bingL_range_subset_int).toFun =
            (e₀ ∘ (parallelCopy g hg j).toFun) ∘ (Hj j).toFun 1 ∘ bingL.toFun := by
          funext p
          exact congrArg e₀ (hact j (List.mem_finRange j) (bingL.toFun p))
        rw [hcomp]
        exact (Classical.choose_spec (hbuild j)).1
      · have hcomp : e₀ ∘ H_tot.toFun 1 ∘
            ((parallelCopy g hg j).comp bingR bingR_range_subset_int).toFun =
            (e₀ ∘ (parallelCopy g hg j).toFun) ∘ (Hj j).toFun 1 ∘ bingR.toFun := by
          funext p
          exact congrArg e₀ (hact j (List.mem_finRange j) (bingR.toFun p))
        rw [hcomp]
        exact (Classical.choose_spec (hbuild j)).2
    · intro child hch p
      simp only [children, List.mem_append, List.mem_map] at hch
      rcases hch with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
      · have hmem : H_tot.toFun 1 ((parallelCopy g hg j).toFun (bingL.toFun p)) ∈ K := by
          rw [hact j (List.mem_finRange j)]
          exact Set.mem_iUnion.mpr ⟨j, ⟨_, rfl⟩⟩
        exact hKR _ hmem
      · have hmem : H_tot.toFun 1 ((parallelCopy g hg j).toFun (bingR.toFun p)) ∈ K := by
          rw [hact j (List.mem_finRange j)]
          exact Set.mem_iUnion.mpr ⟨j, ⟨_, rfl⟩⟩
        exact hKR _ hmem
  | parallelRamified g hg nL nR hnL hnR =>
    let K : Set SolidTorus := ⋃ j : Fin g, Set.range (parallelCopy g hg j).toFun
    have hK_cpt : IsCompact K := isCompact_iUnion fun j => (parallelCopy g hg j).isCompact_range
    have hK_sub : K ⊆ intSolidTorus := Set.iUnion_subset fun j => parallelCopy_range_subset_int hg j
    obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_lt_one_of_isCompact_subset_int hK_cpt hK_sub
    refine ⟨R, hR0, hR1, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    have hbuild : ∀ j : Fin g, ∃ Hj : BoundaryFixingIsotopy,
        HasInterlacing ((e₀ ∘ (parallelCopy g hg j).toFun) ∘ Hj.toFun 1 ∘ bingL.toFun) A B
          (bingStep k) ∧
        HasInterlacing ((e₀ ∘ (parallelCopy g hg j).toFun) ∘ Hj.toFun 1 ∘ bingR.toFun) A B
          (bingStep k) := fun j => by
      obtain ⟨Hj, -, hL, hR⟩ := bing_rotation_trick (he₀.comp (parallelCopy g hg j).continuous_toFun)
        hA hB (hint₀.of_comp_snd_eq (parallelCopy_snd hg j))
      exact ⟨Hj, hL, hR⟩
    let Hj : Fin g → BoundaryFixingIsotopy := fun j => Classical.choose (hbuild j)
    obtain ⟨H_tot, hact, -⟩ := composeDisjointBoundaryFixingIsotopies
      (List.finRange g) (List.nodup_finRange g) (parallelCopy g hg)
      (fun j _ => parallelCopy_range_subset_int hg j)
      (fun j₁ _ j₂ _ hne => disjoint_range_parallelCopy hg hne) Hj
    refine ⟨H_tot, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_flatMap, List.mem_append, List.mem_map] at hch
      rcases hch with ⟨j, -, ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩⟩
      · have hcomp : e₀ ∘ H_tot.toFun 1 ∘
            ((parallelCopy g hg j).comp (bingLParallel (nL j) (hnL j) a)
              (bingLParallel_range_subset_int (hnL j) a)).toFun =
            ((e₀ ∘ (parallelCopy g hg j).toFun) ∘ (Hj j).toFun 1 ∘ bingL.toFun) ∘
              (parallelCopy (nL j) (hnL j) a).toFun := by
          funext p
          exact congrArg e₀ (hact j (List.mem_finRange j) _)
        rw [hcomp]
        exact (Classical.choose_spec (hbuild j)).1.of_comp_snd_eq (parallelCopy_snd (hnL j) a)
      · have hcomp : e₀ ∘ H_tot.toFun 1 ∘
            ((parallelCopy g hg j).comp (bingRParallel (nR j) (hnR j) b)
              (bingRParallel_range_subset_int (hnR j) b)).toFun =
            ((e₀ ∘ (parallelCopy g hg j).toFun) ∘ (Hj j).toFun 1 ∘ bingR.toFun) ∘
              (parallelCopy (nR j) (hnR j) b).toFun := by
          funext p
          exact congrArg e₀ (hact j (List.mem_finRange j) _)
        rw [hcomp]
        exact (Classical.choose_spec (hbuild j)).2.of_comp_snd_eq (parallelCopy_snd (hnR j) b)
    · intro child hch p
      simp only [children, List.mem_flatMap, List.mem_append, List.mem_map] at hch
      rcases hch with ⟨j, -, ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩⟩
      · have hmem : H_tot.toFun 1 ((parallelCopy g hg j).toFun
            ((bingLParallel (nL j) (hnL j) a).toFun p)) ∈ K := by
          rw [hact j (List.mem_finRange j)]
          exact Set.mem_iUnion.mpr ⟨j, ⟨_, rfl⟩⟩
        exact hKR _ hmem
      · have hmem : H_tot.toFun 1 ((parallelCopy g hg j).toFun
            ((bingRParallel (nR j) (hnR j) b).toFun p)) ∈ K := by
          rw [hact j (List.mem_finRange j)]
          exact Set.mem_iUnion.mpr ⟨j, ⟨_, rfl⟩⟩
        exact hKR _ hmem

end BingNodeSpec

/-- Specification of the child solid tori at a single Whitehead-type stage node. -/
inductive WhiteheadNodeSpec where
  /-- Single signed Whitehead double `[whiteheadEmbSigned pos]`. -/
  | single (pos : Bool) : WhiteheadNodeSpec
  /-- Legacy Whitehead-before-parallel ramification (`RamifiedBWSpec` convention when `pos = true`):
  `nW` parallel copies inside `whiteheadEmbSigned pos`. -/
  | ramified (pos : Bool) (nW : ℕ) (hnW : 0 < nW) : WhiteheadNodeSpec
  /-- **Parallel-before-signed-Whitehead** (BKKPR Ch. 13.2 / Ch. 26–28 `m` signed cap double
  points): `m ≥ 1` pairwise disjoint parallel copies `parallelCopy m hm j`, with a signed
  Whitehead double `whiteheadEmbSigned (sgn j)` inside each copy `j : Fin m`. -/
  | parallel (m : ℕ) (hm : 0 < m) (sgn : Fin m → Bool) : WhiteheadNodeSpec
  /-- **Parallel-before-ramified-signed-Whitehead**: `m ≥ 1` pairwise disjoint parallel copies
  `parallelCopy m hm j`, and inside each copy `j : Fin m`, a signed Whitehead double
  `whiteheadEmbSigned (sgn j)` further ramified into `nW j` parallel copies. -/
  | parallelRamified (m : ℕ) (hm : 0 < m) (sgn : Fin m → Bool) (nW : Fin m → ℕ)
      (hnW : ∀ j, 0 < nW j) : WhiteheadNodeSpec

namespace WhiteheadNodeSpec

private noncomputable def whSignedParallel (pos : Bool) (nW : ℕ) (hnW : 0 < nW) (a : Fin nW) :
    SolidTorusEmb :=
  (whiteheadEmbSigned pos).comp (parallelCopy nW hnW a) (parallelCopy_range_subset_int _ _)

private lemma whSignedParallel_range_subset_int (pos : Bool) {nW : ℕ} (hnW : 0 < nW) (a : Fin nW) :
    Set.range (whSignedParallel pos nW hnW a).toFun ⊆ intSolidTorus :=
  (range_comp_subset_left _).trans (whiteheadEmbSigned_range_subset_int pos)

private lemma disjoint_range_comp_left {e : SolidTorusEmb} {c₁ c₂ : SolidTorusEmb}
    (h1 : Set.range c₁.toFun ⊆ intSolidTorus) (h2 : Set.range c₂.toFun ⊆ intSolidTorus)
    (hdisj : Disjoint (Set.range c₁.toFun) (Set.range c₂.toFun)) :
    Disjoint (Set.range (e.comp c₁ h1).toFun) (Set.range (e.comp c₂ h2).toFun) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  exact Set.disjoint_left.mp hdisj ⟨p₁, rfl⟩ ⟨p₂, e.injective hEq⟩

/-- Explicit list of child `SolidTorusEmb`s specified by a `WhiteheadNodeSpec`. -/
noncomputable def children : WhiteheadNodeSpec → List SolidTorusEmb
  | .single pos => [whiteheadEmbSigned pos]
  | .ramified pos nW hnW =>
      (List.finRange nW).map fun a => whSignedParallel pos nW hnW a
  | .parallel m hm sgn =>
      (List.finRange m).map fun j =>
        (parallelCopy m hm j).comp (whiteheadEmbSigned (sgn j))
          (whiteheadEmbSigned_range_subset_int (sgn j))
  | .parallelRamified m hm sgn nW hnW =>
      (List.finRange m).flatMap fun j =>
        (List.finRange (nW j)).map fun a =>
          (parallelCopy m hm j).comp (whSignedParallel (sgn j) (nW j) (hnW j) a)
            (whSignedParallel_range_subset_int (sgn j) (hnW j) a)

@[simp] lemma children_length_single (pos : Bool) :
    (WhiteheadNodeSpec.single pos).children.length = 1 := rfl

@[simp] lemma children_length_ramified (pos : Bool) (nW : ℕ) (hnW : 0 < nW) :
    (WhiteheadNodeSpec.ramified pos nW hnW).children.length = nW := by
  simp [children]

@[simp] lemma children_length_parallel (m : ℕ) (hm : 0 < m) (sgn : Fin m → Bool) :
    (WhiteheadNodeSpec.parallel m hm sgn).children.length = m := by
  simp [children]

lemma children_getElem_parallel {m : ℕ} (hm : 0 < m) (sgn : Fin m → Bool) {c : ℕ} (hc : c < m) :
    (WhiteheadNodeSpec.parallel m hm sgn).children[c]'(by simp [children]; omega) =
      (parallelCopy m hm ⟨c, hc⟩).comp (whiteheadEmbSigned (sgn ⟨c, hc⟩))
        (whiteheadEmbSigned_range_subset_int (sgn ⟨c, hc⟩)) := by
  simp [children]

lemma children_length_pos (node : WhiteheadNodeSpec) : 0 < node.children.length := by
  cases node with
  | single _ => simp [children]
  | ramified _ _ hnW => simpa [children] using hnW
  | parallel _ hm _ => simpa [children] using hm
  | parallelRamified m hm sgn nW hnW =>
    have hne : (WhiteheadNodeSpec.parallelRamified m hm sgn nW hnW).children ≠ [] := by
      intro hemp
      have h0 : (⟨0, hm⟩ : Fin m) ∈ List.finRange m := List.mem_finRange _
      have ha : (⟨0, hnW ⟨0, hm⟩⟩ : Fin (nW ⟨0, hm⟩)) ∈ List.finRange (nW ⟨0, hm⟩) :=
        List.mem_finRange _
      have hmem : (parallelCopy m hm ⟨0, hm⟩).comp
            (whSignedParallel (sgn ⟨0, hm⟩) (nW ⟨0, hm⟩) (hnW ⟨0, hm⟩) ⟨0, hnW ⟨0, hm⟩⟩)
            (whSignedParallel_range_subset_int (sgn ⟨0, hm⟩) (hnW ⟨0, hm⟩) ⟨0, hnW ⟨0, hm⟩⟩) ∈
          (WhiteheadNodeSpec.parallelRamified m hm sgn nW hnW).children := by
        simp only [children, List.mem_flatMap, List.mem_map]
        exact ⟨⟨0, hm⟩, h0, ⟨0, hnW ⟨0, hm⟩⟩, ha, rfl⟩
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    exact List.length_pos_iff.mpr hne

lemma children_range_subset_int (node : WhiteheadNodeSpec) :
    ∀ e ∈ node.children, Set.range e.toFun ⊆ intSolidTorus := by
  cases node with
  | single pos =>
    intro e he
    simp only [children, List.mem_singleton] at he
    subst he
    exact whiteheadEmbSigned_range_subset_int pos
  | ramified pos nW hnW =>
    intro e he
    simp only [children, List.mem_map] at he
    rcases he with ⟨a, -, rfl⟩
    exact whSignedParallel_range_subset_int pos hnW a
  | parallel m hm sgn =>
    intro e he
    simp only [children, List.mem_map] at he
    rcases he with ⟨j, -, rfl⟩
    exact (range_comp_subset_left _).trans (parallelCopy_range_subset_int hm j)
  | parallelRamified m hm sgn nW hnW =>
    intro e he
    simp only [children, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨j, -, a, -, rfl⟩
    exact (range_comp_subset_left _).trans (parallelCopy_range_subset_int hm j)

lemma children_pairwise_disjoint (node : WhiteheadNodeSpec) :
    node.children.Pairwise (fun e₁ e₂ => Disjoint (Set.range e₁.toFun) (Set.range e₂.toFun)) := by
  cases node with
  | single _ =>
    simp [children]
  | ramified pos nW hnW =>
    unfold children
    rw [List.pairwise_map]
    exact (List.nodup_finRange nW).imp fun {a₁ a₂} hne =>
      disjoint_range_comp_left _ _ (disjoint_range_parallelCopy hnW hne)
  | parallel m hm sgn =>
    unfold children
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun {j₁ j₂} hne =>
      (disjoint_range_parallelCopy hm hne).mono
        (range_comp_subset_left _) (range_comp_subset_left _)
  | parallelRamified m hm sgn nW hnW =>
    unfold children
    refine pairwise_flatMap_disjoint ?_ ?_
    · intro j _
      rw [List.pairwise_map]
      exact (List.nodup_finRange (nW j)).imp fun {a₁ a₂} hne =>
        disjoint_range_comp_left _ _
          (disjoint_range_comp_left _ _ (disjoint_range_parallelCopy (hnW j) hne))
    · refine (List.nodup_finRange m).imp fun {j₁ j₂} hne e₁ he₁ e₂ he₂ => ?_
      rcases List.mem_map.mp he₁ with ⟨a₁, -, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨a₂, -, rfl⟩
      exact (disjoint_range_parallelCopy hm hne).mono
        (range_comp_subset_left _) (range_comp_subset_left _)

/-- Uniform radial bound `R ∈ (0, 1)` and single-step signed Whitehead interlacing bound
(`k ↦ whiteheadStep k`) for every `WhiteheadNodeSpec` — including mixed-sign
parallel-before-Whitehead via disjoint-support isotopy composition. -/
theorem exists_radius_and_step (node : WhiteheadNodeSpec) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      ∀ {e₀ : SolidTorus → SolidTorus}, Continuous e₀ →
      ∀ {A B : Set SolidTorus}, IsClosed A → IsClosed B →
      ∀ {k : ℕ}, HasInterlacing e₀ A B k →
      ∃ H : BoundaryFixingIsotopy,
        (∀ child ∈ node.children,
          HasInterlacing (e₀ ∘ H.toFun 1 ∘ child.toFun) A B (whiteheadStep k)) ∧
        (∀ child ∈ node.children, ∀ p : SolidTorus,
          ‖((H.toFun 1 (child.toFun p)).1 : Euc 2)‖ ≤ R) := by
  classical
  cases node with
  | single pos =>
    refine ⟨1 / 2, by norm_num, by norm_num, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    obtain ⟨H, hfst, hW⟩ := whiteheadEmbSigned_interlacing_bound pos he₀ hA hB hint₀
    refine ⟨H, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_singleton] at hch
      subst hch
      exact hW
    · intro child hch p
      rw [hfst]
      simp only [children, List.mem_singleton] at hch
      subst hch
      exact whiteheadEmbSigned_norm_le_half pos p
  | ramified pos nW hnW =>
    refine ⟨1 / 2, by norm_num, by norm_num, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    obtain ⟨H, hfst, hW⟩ := whiteheadEmbSigned_interlacing_bound pos he₀ hA hB hint₀
    refine ⟨H, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_map] at hch
      rcases hch with ⟨a, -, rfl⟩
      exact hW.of_comp_snd_eq (parallelCopy_snd hnW a)
    · intro child hch p
      rw [hfst]
      simp only [children, List.mem_map] at hch
      rcases hch with ⟨a, -, rfl⟩
      exact whiteheadEmbSigned_norm_le_half pos _
  | parallel m hm sgn =>
    let K : Set SolidTorus := ⋃ j : Fin m, Set.range (parallelCopy m hm j).toFun
    have hK_cpt : IsCompact K := isCompact_iUnion fun j => (parallelCopy m hm j).isCompact_range
    have hK_sub : K ⊆ intSolidTorus := Set.iUnion_subset fun j => parallelCopy_range_subset_int hm j
    obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_lt_one_of_isCompact_subset_int hK_cpt hK_sub
    refine ⟨R, hR0, hR1, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    have hbuild : ∀ j : Fin m, ∃ Hj : BoundaryFixingIsotopy,
        HasInterlacing
          ((e₀ ∘ (parallelCopy m hm j).toFun) ∘ Hj.toFun 1 ∘ (whiteheadEmbSigned (sgn j)).toFun)
          A B (whiteheadStep k) := fun j => by
      obtain ⟨Hj, -, hW⟩ := whiteheadEmbSigned_interlacing_bound (sgn j)
        (he₀.comp (parallelCopy m hm j).continuous_toFun) hA hB
        (hint₀.of_comp_snd_eq (parallelCopy_snd hm j))
      exact ⟨Hj, hW⟩
    let Hj : Fin m → BoundaryFixingIsotopy := fun j => Classical.choose (hbuild j)
    obtain ⟨H_tot, hact, -⟩ := composeDisjointBoundaryFixingIsotopies
      (List.finRange m) (List.nodup_finRange m) (parallelCopy m hm)
      (fun j _ => parallelCopy_range_subset_int hm j)
      (fun j₁ _ j₂ _ hne => disjoint_range_parallelCopy hm hne) Hj
    refine ⟨H_tot, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_map] at hch
      rcases hch with ⟨j, -, rfl⟩
      have hcomp : e₀ ∘ H_tot.toFun 1 ∘
          ((parallelCopy m hm j).comp (whiteheadEmbSigned (sgn j))
            (whiteheadEmbSigned_range_subset_int (sgn j))).toFun =
          (e₀ ∘ (parallelCopy m hm j).toFun) ∘ (Hj j).toFun 1 ∘
            (whiteheadEmbSigned (sgn j)).toFun := by
        funext p
        exact congrArg e₀ (hact j (List.mem_finRange j) ((whiteheadEmbSigned (sgn j)).toFun p))
      rw [hcomp]
      exact Classical.choose_spec (hbuild j)
    · intro child hch p
      simp only [children, List.mem_map] at hch
      rcases hch with ⟨j, -, rfl⟩
      have hmem : H_tot.toFun 1 ((parallelCopy m hm j).toFun
          ((whiteheadEmbSigned (sgn j)).toFun p)) ∈ K := by
        rw [hact j (List.mem_finRange j)]
        exact Set.mem_iUnion.mpr ⟨j, ⟨_, rfl⟩⟩
      exact hKR _ hmem
  | parallelRamified m hm sgn nW hnW =>
    let K : Set SolidTorus := ⋃ j : Fin m, Set.range (parallelCopy m hm j).toFun
    have hK_cpt : IsCompact K := isCompact_iUnion fun j => (parallelCopy m hm j).isCompact_range
    have hK_sub : K ⊆ intSolidTorus := Set.iUnion_subset fun j => parallelCopy_range_subset_int hm j
    obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_lt_one_of_isCompact_subset_int hK_cpt hK_sub
    refine ⟨R, hR0, hR1, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    have hbuild : ∀ j : Fin m, ∃ Hj : BoundaryFixingIsotopy,
        HasInterlacing
          ((e₀ ∘ (parallelCopy m hm j).toFun) ∘ Hj.toFun 1 ∘ (whiteheadEmbSigned (sgn j)).toFun)
          A B (whiteheadStep k) := fun j => by
      obtain ⟨Hj, -, hW⟩ := whiteheadEmbSigned_interlacing_bound (sgn j)
        (he₀.comp (parallelCopy m hm j).continuous_toFun) hA hB
        (hint₀.of_comp_snd_eq (parallelCopy_snd hm j))
      exact ⟨Hj, hW⟩
    let Hj : Fin m → BoundaryFixingIsotopy := fun j => Classical.choose (hbuild j)
    obtain ⟨H_tot, hact, -⟩ := composeDisjointBoundaryFixingIsotopies
      (List.finRange m) (List.nodup_finRange m) (parallelCopy m hm)
      (fun j _ => parallelCopy_range_subset_int hm j)
      (fun j₁ _ j₂ _ hne => disjoint_range_parallelCopy hm hne) Hj
    refine ⟨H_tot, ?_, ?_⟩
    · intro child hch
      simp only [children, List.mem_flatMap, List.mem_map] at hch
      rcases hch with ⟨j, -, a, -, rfl⟩
      have hcomp : e₀ ∘ H_tot.toFun 1 ∘
          ((parallelCopy m hm j).comp (whSignedParallel (sgn j) (nW j) (hnW j) a)
            (whSignedParallel_range_subset_int (sgn j) (hnW j) a)).toFun =
          ((e₀ ∘ (parallelCopy m hm j).toFun) ∘ (Hj j).toFun 1 ∘
            (whiteheadEmbSigned (sgn j)).toFun) ∘ (parallelCopy (nW j) (hnW j) a).toFun := by
        funext p
        exact congrArg e₀ (hact j (List.mem_finRange j) _)
      rw [hcomp]
      exact (Classical.choose_spec (hbuild j)).of_comp_snd_eq (parallelCopy_snd (hnW j) a)
    · intro child hch p
      simp only [children, List.mem_flatMap, List.mem_map] at hch
      rcases hch with ⟨j, -, a, -, rfl⟩
      have hmem : H_tot.toFun 1 ((parallelCopy m hm j).toFun
          ((whSignedParallel (sgn j) (nW j) (hnW j) a).toFun p)) ∈ K := by
        rw [hact j (List.mem_finRange j)]
        exact Set.mem_iUnion.mpr ⟨j, ⟨_, rfl⟩⟩
      exact hKR _ hmem

end WhiteheadNodeSpec

/-- Generalized specification of a mixed Bing–Whitehead defining sequence in `SolidTorus = D² × S¹`
supporting **parallel-before-Bing** (genus-`g` surface stages), **parallel-before-signed-Whitehead**
(`m` signed cap double points with arbitrary `±` clasp signs), optional inner ramification, and
legacy Bing/Whitehead-before-parallel as special cases. -/
structure ParallelRamifiedBWSpec where
  sched : ℕ → LayerKind
  bingNode : List ℕ → BingNodeSpec
  whiteheadNode : List ℕ → WhiteheadNodeSpec

namespace ParallelRamifiedBWSpec

/-- Convenience constructor for genuine BKKPR Ch. 13.2 / Ch. 26–28 gropes & towers:
at each Bing stage node `p`, splits into `genus p ≥ 1` parallel Bing doubles; at each Whitehead
stage node `p`, splits into `capCount p ≥ 1` parallel signed Whitehead doubles with signs
`capSign p : Fin (capCount p) → Bool`. -/
def ofParallelGenusAndSignedCaps (sched : ℕ → LayerKind)
    (genus : List ℕ → ℕ) (genus_pos : ∀ p, 0 < genus p)
    (capCount : List ℕ → ℕ) (capCount_pos : ∀ p, 0 < capCount p)
    (capSign : ∀ p, Fin (capCount p) → Bool) : ParallelRamifiedBWSpec where
  sched := sched
  bingNode p := BingNodeSpec.parallel (genus p) (genus_pos p)
  whiteheadNode p := WhiteheadNodeSpec.parallel (capCount p) (capCount_pos p) (capSign p)

/-- List of child `SolidTorusEmb`s inside the stage-`path.length` torus indexed by `path`. -/
noncomputable def childList (spec : ParallelRamifiedBWSpec) (path : List ℕ) : List SolidTorusEmb :=
  match spec.sched path.length with
  | .bing => (spec.bingNode path).children
  | .whitehead => (spec.whiteheadNode path).children

/-- Number of child solid tori inside the stage-`path.length` torus indexed by `path`. -/
noncomputable def childCount (spec : ParallelRamifiedBWSpec) (path : List ℕ) : ℕ :=
  (spec.childList path).length

lemma childCount_pos (spec : ParallelRamifiedBWSpec) (path : List ℕ) :
    0 < spec.childCount path := by
  unfold childCount childList
  cases spec.sched path.length
  · exact (spec.bingNode path).children_length_pos
  · exact (spec.whiteheadNode path).children_length_pos

/-- The `c`-th child solid torus embedding inside the stage-`path.length` torus `path`. -/
noncomputable def childEmb (spec : ParallelRamifiedBWSpec) (path : List ℕ) (c : ℕ) :
    SolidTorusEmb :=
  if hc : c < spec.childCount path then
    (spec.childList path)[c]'hc
  else SolidTorusEmb.id

lemma childEmb_mem_childList (spec : ParallelRamifiedBWSpec) (path : List ℕ) {c : ℕ}
    (hc : c < spec.childCount path) :
    spec.childEmb path c ∈ spec.childList path := by
  simp only [childEmb, hc, ↓reduceDIte]
  exact List.getElem_mem hc

lemma childEmb_range_subset_int (spec : ParallelRamifiedBWSpec) (path : List ℕ) (c : ℕ)
    (hc : c < spec.childCount path) :
    Set.range (spec.childEmb path c).toFun ⊆ intSolidTorus := by
  have hmem := spec.childEmb_mem_childList path hc
  unfold childList at hmem
  cases hsc : spec.sched path.length with
  | bing =>
    rw [hsc] at hmem
    exact (spec.bingNode path).children_range_subset_int _ hmem
  | whitehead =>
    rw [hsc] at hmem
    exact (spec.whiteheadNode path).children_range_subset_int _ hmem

lemma disjoint_range_childEmb (spec : ParallelRamifiedBWSpec) (path : List ℕ) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < spec.childCount path) (hc₂ : c₂ < spec.childCount path) (hne : c₁ ≠ c₂) :
    Disjoint (Set.range (spec.childEmb path c₁).toFun)
      (Set.range (spec.childEmb path c₂).toFun) := by
  simp only [childEmb, hc₁, hc₂, ↓reduceDIte]
  have hP : (spec.childList path).Pairwise
      (fun e₁ e₂ => Disjoint (Set.range e₁.toFun) (Set.range e₂.toFun)) := by
    unfold childList
    cases spec.sched path.length
    · exact (spec.bingNode path).children_pairwise_disjoint
    · exact (spec.whiteheadNode path).children_pairwise_disjoint
  exact pairwise_getElem_of_symm hP (fun h => h.symm) hc₁ hc₂ hne

/-- List of valid stage-`n` tree paths (stored newest-child-first: `c :: parent`). -/
noncomputable def paths (spec : ParallelRamifiedBWSpec) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (spec.paths n).flatMap fun p =>
      (List.range (spec.childCount p)).map fun c => c :: p

lemma mem_paths_succ_iff (spec : ParallelRamifiedBWSpec) (n : ℕ) (q : List ℕ) :
    q ∈ spec.paths (n + 1) ↔ ∃ p ∈ spec.paths n, ∃ c < spec.childCount p, q = c :: p := by
  simp only [paths, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, hp, c, hc, rfl⟩; exact ⟨p, hp, c, hc, rfl⟩
  · rintro ⟨p, hp, c, hc, rfl⟩; exact ⟨p, hp, c, hc, rfl⟩

lemma paths_nonempty (spec : ParallelRamifiedBWSpec) (n : ℕ) : ∃ p, p ∈ spec.paths n := by
  induction n with
  | zero => exact ⟨[], by simp [paths]⟩
  | succ n ih =>
    rcases ih with ⟨p, hp⟩
    exact ⟨0 :: p, (spec.mem_paths_succ_iff n _).mpr ⟨p, hp, 0, spec.childCount_pos p, rfl⟩⟩

lemma paths_length (spec : ParallelRamifiedBWSpec) {n : ℕ} {p : List ℕ} (hp : p ∈ spec.paths n) :
    p.length = n := by
  induction n generalizing p with
  | zero =>
    have : p = [] := by simpa [paths] using hp
    simp [this]
  | succ n ih =>
    rcases (spec.mem_paths_succ_iff n p).mp hp with ⟨par, hpar, c, -, rfl⟩
    simp [ih hpar]

lemma drop_mem_paths (spec : ParallelRamifiedBWSpec) {m j : ℕ} {q : List ℕ}
    (hq : q ∈ spec.paths (m + j)) : q.drop j ∈ spec.paths m := by
  induction j generalizing q with
  | zero => simpa using hq
  | succ j ih =>
    have hq' : q ∈ spec.paths ((m + j) + 1) := hq
    rcases (spec.mem_paths_succ_iff (m + j) q).mp hq' with ⟨par, hpar, c, -, rfl⟩
    exact ih hpar

lemma paths_nodup (spec : ParallelRamifiedBWSpec) (n : ℕ) : (spec.paths n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    have haux : ∀ (L : List (List ℕ)), L.Nodup →
        (L.flatMap fun p => (List.range (spec.childCount p)).map fun c => c :: p).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ihr =>
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(List.nodup_range).map (fun c₁ c₂ h => (List.cons.inj h).1),
          ihr (List.nodup_cons.mp hL).2, ?_⟩
        intro q hq1 q' hq2 hEq
        subst hEq
        rcases List.mem_map.mp hq1 with ⟨c₁, -, rfl⟩
        rcases List.mem_flatMap.mp hq2 with ⟨b, hb, hcb⟩
        rcases List.mem_map.mp hcb with ⟨c₂, -, hcons⟩
        have hab : b = a := (List.cons.inj hcons).2
        exact (List.nodup_cons.mp hL).1 (hab ▸ hb)
    exact haux (spec.paths n) ih

/-- Cumulative solid torus embedding indexed by a tree path `path : List ℕ`. -/
noncomputable def emb (spec : ParallelRamifiedBWSpec) : List ℕ → SolidTorusEmb
  | [] => SolidTorusEmb.id
  | c :: p =>
    if hc : c < spec.childCount p then
      (spec.emb p).comp (spec.childEmb p c) (spec.childEmb_range_subset_int p c hc)
    else spec.emb p

lemma emb_cons_toFun (spec : ParallelRamifiedBWSpec) {p : List ℕ} {c : ℕ}
    (hc : c < spec.childCount p) :
    (spec.emb (c :: p)).toFun = (spec.emb p).toFun ∘ (spec.childEmb p c).toFun := by
  simp [emb, hc, SolidTorusEmb.comp]

lemma range_emb_cons_subset (spec : ParallelRamifiedBWSpec) {p : List ℕ} {c : ℕ}
    (hc : c < spec.childCount p) :
    Set.range (spec.emb (c :: p)).toFun ⊆ Set.range (spec.emb p).toFun := by
  rw [spec.emb_cons_toFun hc]
  exact Set.range_comp_subset_range _ _

lemma disjoint_range_emb (spec : ParallelRamifiedBWSpec) {n : ℕ} {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths n) (hp₂ : p₂ ∈ spec.paths n) (hne : p₁ ≠ p₂) :
    Disjoint (Set.range (spec.emb p₁).toFun) (Set.range (spec.emb p₂).toFun) := by
  induction n generalizing p₁ p₂ with
  | zero =>
    have h1 : p₁ = [] := by simpa [paths] using hp₁
    have h2 : p₂ = [] := by simpa [paths] using hp₂
    exact (hne (h1.trans h2.symm)).elim
  | succ n ih =>
    rcases (spec.mem_paths_succ_iff n p₁).mp hp₁ with ⟨par₁, hpar₁, c₁, hc₁, rfl⟩
    rcases (spec.mem_paths_succ_iff n p₂).mp hp₂ with ⟨par₂, hpar₂, c₂, hc₂, rfl⟩
    by_cases hpar : par₁ = par₂
    · subst hpar
      have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
      rw [spec.emb_cons_toFun hc₁, spec.emb_cons_toFun hc₂, Set.disjoint_left]
      rintro _ ⟨x₁, rfl⟩ ⟨x₂, hEq⟩
      exact Set.disjoint_left.mp (spec.disjoint_range_childEmb par₁ hc₁ hc₂ hcne)
        ⟨x₁, rfl⟩ ⟨x₂, (spec.emb par₁).injective hEq⟩
    · exact (ih hpar₁ hpar₂ hpar).mono
        (spec.range_emb_cons_subset hc₁) (spec.range_emb_cons_subset hc₂)

/-- Concrete `DefiningSequence SolidTorus` associated with a `ParallelRamifiedBWSpec`. -/
noncomputable def definingSequence (spec : ParallelRamifiedBWSpec) :
    DefiningSequence SolidTorus where
  stage n := (spec.paths n).toFinset.image (fun p => Set.range (spec.emb p).toFun)
  nonempty n T hT := by
    rcases Finset.mem_image.mp hT with ⟨p, -, rfl⟩
    exact ⟨(spec.emb p).toFun (⟨0, by simp [ClosedUnitBall]⟩, circleOfPhase 0), ⟨_, rfl⟩⟩
  compact n T hT := by
    rcases Finset.mem_image.mp hT with ⟨p, -, rfl⟩
    exact (spec.emb p).isCompact_range
  pairwiseDisjoint n := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₂) with ⟨p₂, hp₂, rfl⟩
    have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
    exact spec.disjoint_range_emb (List.mem_toFinset.mp hp₁) (List.mem_toFinset.mp hp₂) hpne
  nested n T hT := by
    rcases Finset.mem_image.mp hT with ⟨q, hq, rfl⟩
    rcases (spec.mem_paths_succ_iff n q).mp (List.mem_toFinset.mp hq) with ⟨p, hp, c, hc, rfl⟩
    exact ⟨Set.range (spec.emb p).toFun, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp),
      spec.range_emb_cons_subset hc⟩

/-- All stage-1 solid tori lie inside `intSolidTorus`, so `solidTorusBoundary` lies inside
`(spec.definingSequence.stageUnion 1)ᶜ`. -/
lemma boundary_subset_compl_stageUnion_one (spec : ParallelRamifiedBWSpec) :
    solidTorusBoundary ⊆ (spec.definingSequence.stageUnion 1)ᶜ := by
  intro x hxB hxU
  rcases (spec.definingSequence.mem_stageUnion_iff).mp hxU with ⟨T, hT, hxT⟩
  rcases Finset.mem_image.mp hT with ⟨q, hq, rfl⟩
  rcases (spec.mem_paths_succ_iff 0 q).mp (List.mem_toFinset.mp hq) with ⟨p, hp, c, hc, rfl⟩
  have hp0 : p = [] := by simpa [paths] using hp
  subst hp0
  rw [spec.emb_cons_toFun hc] at hxT
  rcases hxT with ⟨y, rfl⟩
  have hint : (spec.childEmb [] c).toFun y ∈ intSolidTorus :=
    spec.childEmb_range_subset_int [] c hc ⟨y, rfl⟩
  exact mem_solidTorusBoundary_iff_not_int.mp hxB hint

/-! ### Part 4: BKKPR Theorem 8.4 / Theorem 8.1 / Scholium 8.13 Shrinkability -/

private lemma exists_uniform_modulus_list {α : Type*} (L : List α) (E : α → SolidTorusEmb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ L, ∀ x y : SolidTorus,
      dist x y < δ → dist ((E a).toFun x) ((E a).toFun y) < ε := by
  induction L with
  | nil => exact ⟨1, zero_lt_one, fun _ ha => nomatch ha⟩
  | cons a rest ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (E a).continuous_toFun) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb x y hxy => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact h₁ (lt_of_lt_of_le hxy (min_le_left _ _))
    · exact h₂ b hrest x y (lt_of_lt_of_le hxy (min_le_right _ _))

/-- Unified single-node shrinking step for `ParallelRamifiedBWSpec`: produces a uniform radius
`R ∈ (0, 1)` depending ONLY on `q` and `spec`, such that for every continuous `e₀` with
`HasInterlacing e₀ A B k`, there is a `BoundaryFixingIsotopy` `H` dropping the interlacing of
every child `c < spec.childCount q` to `layerStep (spec.sched q.length) k` while keeping every
repositioned child inside `closedBall 0 R × S¹`. -/
lemma exists_node_radius_and_step (spec : ParallelRamifiedBWSpec) (q : List ℕ) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      ∀ {e₀ : SolidTorus → SolidTorus}, Continuous e₀ →
      ∀ {A B : Set SolidTorus}, IsClosed A → IsClosed B →
      ∀ {k : ℕ}, HasInterlacing e₀ A B k →
      ∃ H : BoundaryFixingIsotopy,
        (∀ c, c < spec.childCount q →
          HasInterlacing (e₀ ∘ H.toFun 1 ∘ (spec.childEmb q c).toFun) A B
            (layerStep (spec.sched q.length) k)) ∧
        (∀ c, c < spec.childCount q → ∀ p : SolidTorus,
          ‖((H.toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ R) := by
  cases hsc : spec.sched q.length with
  | bing =>
    obtain ⟨R, hR0, hR1, hstep⟩ := (spec.bingNode q).exists_radius_and_step
    refine ⟨R, hR0, hR1, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    obtain ⟨H, hinter, hrad⟩ := hstep he₀ hA hB hint₀
    refine ⟨H, fun c hc => ?_, fun c hc p => ?_⟩
    · have hmem : spec.childEmb q c ∈ (spec.bingNode q).children := by
        have h := spec.childEmb_mem_childList q hc
        unfold childList at h
        rwa [hsc] at h
      exact hinter _ hmem
    · have hmem : spec.childEmb q c ∈ (spec.bingNode q).children := by
        have h := spec.childEmb_mem_childList q hc
        unfold childList at h
        rwa [hsc] at h
      exact hrad _ hmem p
  | whitehead =>
    obtain ⟨R, hR0, hR1, hstep⟩ := (spec.whiteheadNode q).exists_radius_and_step
    refine ⟨R, hR0, hR1, fun {e₀} he₀ {A B} hA hB {k} hint₀ => ?_⟩
    obtain ⟨H, hinter, hrad⟩ := hstep he₀ hA hB hint₀
    refine ⟨H, fun c hc => ?_, fun c hc p => ?_⟩
    · have hmem : spec.childEmb q c ∈ (spec.whiteheadNode q).children := by
        have h := spec.childEmb_mem_childList q hc
        unfold childList at h
        rwa [hsc] at h
      exact hinter _ hmem
    · have hmem : spec.childEmb q c ∈ (spec.whiteheadNode q).children := by
        have h := spec.childEmb_mem_childList q hc
        unfold childList at h
        rwa [hsc] at h
      exact hrad _ hmem p

private structure ParallelShrinkPrefix (spec : ParallelRamifiedBWSpec) (m : ℕ) (ρ : ℝ) (k₀ : ℕ)
    (A B : Set SolidTorus) (j : ℕ) where
  hs : Fin j → SolidTorus ≃ₜ SolidTorus
  hisot : ∀ i : Fin j,
    IsotopicToIdPreserving
      ((spec.definingSequence.stage (m + i.val)).image
        (fun T => partialComp hs i.val (Nat.le_of_lt i.isLt) '' T))
      (hs i)
  hinter : ∀ q ∈ spec.paths (m + j),
    HasInterlacing (partialComp hs j le_rfl ∘ (spec.emb q).toFun) A B
      (scheduleIter spec.sched m j k₀)
  hrad : 1 ≤ j → ∀ q ∈ spec.paths (m + j),
    Set.range (partialComp hs j le_rfl ∘ (spec.emb q).toFun) ⊆
      (spec.emb (q.drop j)).toFun '' {x : SolidTorus | ‖(x.1 : Euc 2)‖ ≤ ρ}

private theorem parallelShrinkPrefix_step (spec : ParallelRamifiedBWSpec) (m : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (k₀ : ℕ) {A B : Set SolidTorus}
    (hA : IsClosed A) (hB : IsClosed B) (j : ℕ)
    (st : ParallelShrinkPrefix spec m ρ k₀ A B j) :
    ∃ _ : ParallelShrinkPrefix spec m ρ k₀ A B (j + 1), True := by
  classical
  let G : SolidTorus ≃ₜ SolidTorus := partialComp st.hs j le_rfl
  let E : List ℕ → SolidTorusEmb := fun q => (spec.emb q).homeoComp G
  have hE_disj : ∀ q₁ ∈ spec.paths (m + j), ∀ q₂ ∈ spec.paths (m + j), q₁ ≠ q₂ →
      Disjoint (Set.range (E q₁).toFun) (Set.range (E q₂).toFun) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint (Set.range (G ∘ (spec.emb q₁).toFun)) (Set.range (G ∘ (spec.emb q₂).toFun))
    rw [Set.range_comp, Set.range_comp]
    exact (spec.disjoint_range_emb hq₁ hq₂ hne).image G.injective.injOn
      (Set.subset_univ _) (Set.subset_univ _)
  have hbuild_H : ∀ q ∈ spec.paths (m + j),
      ∃ H : BoundaryFixingIsotopy,
        (∀ c (hc : c < spec.childCount q),
          HasInterlacing ((E q).toFun ∘ H.toFun 1 ∘ (spec.childEmb q c).toFun) A B
            (scheduleIter spec.sched m (j + 1) k₀)) ∧
        (j = 0 → ∀ c (hc : c < spec.childCount q), ∀ p : SolidTorus,
          ‖((H.toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ ρ) := by
    intro q hq
    have hq_len : q.length = m + j := spec.paths_length hq
    have hint_q : HasInterlacing (E q).toFun A B (scheduleIter spec.sched m j k₀) :=
      st.hinter q hq
    obtain ⟨R, hR0, hR1, hstep⟩ := spec.exists_node_radius_and_step q
    by_cases hj0 : j = 0
    · let ρ' : ℝ := min ρ (R / 2)
      have hρ'0 : 0 < ρ' := lt_min hρ0 (half_pos hR0)
      have hρ'R : ρ' < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR0)
      have hρ'le : ρ' ≤ ρ := min_le_left _ _
      let sq : BoundaryFixingIsotopy := radialSqueezeFrom hR0 hR1 hρ'0 hρ'R
      have hint_sq : HasInterlacing ((E q).toFun ∘ sq.toFun 1) A B
          (scheduleIter spec.sched m j k₀) :=
        hint_q.of_comp_snd_eq (radialSqueezeFrom_snd hR0 hR1 hρ'0 hρ'R 1)
      obtain ⟨Hrot, hinter_rot, hrad_rot⟩ := hstep
        ((E q).continuous_toFun.comp (sq.toFun 1).continuous) hA hB hint_sq
      refine ⟨Hrot.trans sq, ?_, ?_⟩
      · intro c hc
        have h := hinter_rot c hc
        rwa [hq_len] at h
      · intro _ c hc p
        have hnorm : ‖((Hrot.toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ R :=
          hrad_rot c hc p
        exact (radialSqueezeFrom_at_one_norm_le hR0 hR1 hρ'0 hρ'R hnorm).trans hρ'le
    · obtain ⟨Hrot, hinter_rot, -⟩ := hstep (E q).continuous_toFun hA hB hint_q
      refine ⟨Hrot, fun c hc => ?_, fun h => (hj0 h).elim⟩
      have h := hinter_rot c hc
      rwa [hq_len] at h
  let H : List ℕ → BoundaryFixingIsotopy := fun q =>
    if hq : q ∈ spec.paths (m + j) then Classical.choose (hbuild_H q hq)
    else BoundaryFixingIsotopy.refl
  have hH_inter : ∀ q (hq : q ∈ spec.paths (m + j)), ∀ c (hc : c < spec.childCount q),
      HasInterlacing ((E q).toFun ∘ (H q).toFun 1 ∘ (spec.childEmb q c).toFun) A B
        (scheduleIter spec.sched m (j + 1) k₀) := by
    intro q hq c hc
    simpa [H, hq] using (Classical.choose_spec (hbuild_H q hq)).1 c hc
  have hH_rad0 : j = 0 → ∀ q (hq : q ∈ spec.paths (m + j)), ∀ c (hc : c < spec.childCount q),
      ∀ p : SolidTorus, ‖(((H q).toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ ρ := by
    intro hj0 q hq c hc p
    simpa [H, hq] using (Classical.choose_spec (hbuild_H q hq)).2 hj0 c hc p
  obtain ⟨h_step, hisot_step, hact_step⟩ := SolidTorusEmb.exists_composeDisjointIsotopies
    (spec.paths (m + j)) (spec.paths_nodup (m + j)) E hE_disj H
  let hs' : Fin (j + 1) → SolidTorus ≃ₜ SolidTorus := fun i =>
    if hi : i.val < j then st.hs ⟨i.val, hi⟩ else h_step
  have hpre_eq : ∀ (r : ℕ) (hr : r ≤ j),
      partialComp hs' r (Nat.le_succ_of_le hr) = partialComp st.hs r hr := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hlt : r < j := hr
      simp only [partialComp]
      rw [ih (Nat.le_of_succ_le hr)]
      simp [hs', hlt]
  have hcomp_end : partialComp hs' (j + 1) le_rfl = G.trans h_step := by
    change (partialComp hs' j (Nat.le_succ j)).trans (hs' ⟨j, Nat.lt_succ_self j⟩) = G.trans h_step
    rw [hpre_eq j le_rfl]
    simp [hs', G]
  have hisot_new : ∀ i : Fin (j + 1),
      IsotopicToIdPreserving
        ((spec.definingSequence.stage (m + i.val)).image
          (fun T => partialComp hs' i.val (Nat.le_of_lt i.isLt) '' T))
        (hs' i) := by
    intro i
    by_cases hi : i.val < j
    · rw [hpre_eq i.val (Nat.le_of_lt hi)]
      simpa [hs', hi] using st.hisot ⟨i.val, hi⟩
    · have hi_eq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
      subst hi_eq
      have hhs_i : hs' ⟨j, Nat.lt_succ_self j⟩ = h_step := by simp [hs']
      rw [hhs_i, hpre_eq j le_rfl]
      have hcoll : ((spec.definingSequence.stage (m + j)).image (fun T => G '' T)) =
          (spec.paths (m + j)).toFinset.image (fun q => Set.range (E q).toFun) := by
        change ((spec.paths (m + j)).toFinset.image (fun q => Set.range (spec.emb q).toFun)).image
            (fun T => G '' T) = _
        rw [Finset.image_image]
        refine Finset.image_congr fun q _ => ?_
        change G '' Set.range (spec.emb q).toFun = Set.range (G ∘ (spec.emb q).toFun)
        rw [Set.range_comp]
      change IsotopicToIdPreserving ((spec.definingSequence.stage (m + j)).image (fun T => G '' T)) h_step
      rw [hcoll]
      exact hisot_step
  have hact_child : ∀ q (hq : q ∈ spec.paths (m + j)), ∀ c (hc : c < spec.childCount q),
      (partialComp hs' (j + 1) le_rfl ∘ (spec.emb (c :: q)).toFun) =
        (E q).toFun ∘ (H q).toFun 1 ∘ (spec.childEmb q c).toFun := by
    intro q hq c hc
    funext p
    rw [hcomp_end]
    change h_step (G ((spec.emb (c :: q)).toFun p)) = _
    rw [spec.emb_cons_toFun hc]
    exact hact_step q hq ((spec.childEmb q c).toFun p)
  refine ⟨⟨hs', hisot_new, ?_, ?_⟩, trivial⟩
  · intro q' hq'
    rcases (spec.mem_paths_succ_iff (m + j) q').mp hq' with ⟨q, hq, c, hc, rfl⟩
    rw [hact_child q hq c hc]
    exact hH_inter q hq c hc
  · intro _ q' hq'
    rcases (spec.mem_paths_succ_iff (m + j) q').mp hq' with ⟨q, hq, c, hc, rfl⟩
    rw [hact_child q hq c hc]
    by_cases hj0 : j = 0
    · subst hj0
      rintro _ ⟨p, rfl⟩
      have hGid : G = Homeomorph.refl SolidTorus := rfl
      change G ((spec.emb q).toFun ((H q).toFun 1 ((spec.childEmb q c).toFun p))) ∈
        (spec.emb q).toFun '' {x : SolidTorus | ‖(x.1 : Euc 2)‖ ≤ ρ}
      rw [hGid]
      exact ⟨(H q).toFun 1 ((spec.childEmb q c).toFun p), hH_rad0 rfl q hq c hc p, rfl⟩
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hsub := st.hrad hj1 q hq
      have hdrop : (c :: q).drop (j + 1) = q.drop j := rfl
      rw [hdrop]
      rintro _ ⟨p, rfl⟩
      exact hsub ⟨(H q).toFun 1 ((spec.childEmb q c).toFun p), rfl⟩

/-- **BKKPR Theorem 8.4 (Staged Isotopic Shrinking for `ParallelRamifiedBWSpec`)**:
If `spec.sched` drives every interlacing number `k` to `0` from every starting stage `m`, then
`spec.definingSequence` satisfies `StageIsotopicallyShrinkable`. -/
theorem parallelRamifiedBW_stageIsotopicallyShrinkable (spec : ParallelRamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0) :
    spec.definingSequence.StageIsotopicallyShrinkable := by
  intro m ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := exists_uniform_modulus_list (spec.paths m) spec.emb (half_pos hε)
  let ρ : ℝ := min (1 / 4) (δ / 3)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have h2ρ_lt : 2 * ρ < δ := by
    have : ρ ≤ δ / 3 := min_le_right _ _
    linarith
  let k₀' : ℕ := Nat.floor (2 * Real.pi / δ)
  let k₀ : ℕ := k₀' + 1
  have hk₀_pos : 0 < k₀ := Nat.succ_pos k₀'
  have h2pi_lt : 2 * Real.pi / (k₀ : ℝ) < δ := by
    have hlt : 2 * Real.pi / δ < (k₀ : ℝ) := by
      simpa [k₀, k₀', Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * Real.pi / δ)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hk₀_pos)]
    have h1 := (div_lt_iff₀ hδ_pos).mp hlt
    linarith
  obtain ⟨p, hp0⟩ := hzero m k₀
  have hp_ge : 1 ≤ p := by
    by_contra hnot
    have hpz : p = 0 := by omega
    subst hpz
    simp [scheduleIter, k₀] at hp0
  let A : Set SolidTorus := ⋃ anc ∈ spec.paths m, stdDiscA (spec.emb anc) k₀
  let B : Set SolidTorus := ⋃ anc ∈ spec.paths m, stdDiscB (spec.emb anc) k₀
  have hA_closed : IsClosed A :=
    (spec.paths m).finite_toSet.isClosed_biUnion fun anc _ => isClosed_stdDiscSet (spec.emb anc) k₀ 0
  have hB_closed : IsClosed B :=
    (spec.paths m).finite_toSet.isClosed_biUnion fun anc _ =>
      isClosed_stdDiscSet (spec.emb anc) k₀ (1 / (2 * (k₀ : ℝ)))
  have hinit_inter : ∀ anc ∈ spec.paths m, HasInterlacing (spec.emb anc).toFun A B k₀ := by
    intro anc hanc
    obtain ⟨A', B', τ, hAB, hmono, hlast, havoid⟩ := hasInterlacing_standard (spec.emb anc) k₀'
    have hliftA : ∀ z s, (spec.emb anc).toFun (z, circleOfPhase s) ∉ stdDiscA (spec.emb anc) k₀ →
        (spec.emb anc).toFun (z, circleOfPhase s) ∉ A := by
      intro z s hloc hmemA
      rcases Set.mem_iUnion₂.mp hmemA with ⟨anc', hanc', hmem'⟩
      by_cases heq : anc' = anc
      · exact hloc (heq ▸ hmem')
      · exact Set.disjoint_left.mp (spec.disjoint_range_emb hanc hanc' (Ne.symm heq))
          ⟨(z, circleOfPhase s), rfl⟩ (stdDiscSet_subset_range _ _ _ hmem')
    have hliftB : ∀ z s, (spec.emb anc).toFun (z, circleOfPhase s) ∉ stdDiscB (spec.emb anc) k₀ →
        (spec.emb anc).toFun (z, circleOfPhase s) ∉ B := by
      intro z s hloc hmemB
      rcases Set.mem_iUnion₂.mp hmemB with ⟨anc', hanc', hmem'⟩
      by_cases heq : anc' = anc
      · exact hloc (heq ▸ hmem')
      · exact Set.disjoint_left.mp (spec.disjoint_range_emb hanc hanc' (Ne.symm heq))
          ⟨(z, circleOfPhase s), rfl⟩ (stdDiscSet_subset_range _ _ _ hmem')
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨A, B, τ, Or.inl ⟨rfl, rfl⟩, hmono, hlast, fun j s hs z => ?_⟩
      have hloc := havoid j s hs z
      split_ifs with hev
      · rw [ite_eq_left hev] at hloc; exact hliftB z s hloc
      · rw [ite_eq_right hev] at hloc; exact hliftA z s hloc
    · refine ⟨B, A, τ, Or.inr ⟨rfl, rfl⟩, hmono, hlast, fun j s hs z => ?_⟩
      have hloc := havoid j s hs z
      split_ifs with hev
      · rw [ite_eq_left hev] at hloc; exact hliftA z s hloc
      · rw [ite_eq_right hev] at hloc; exact hliftB z s hloc
  let st0 : ParallelShrinkPrefix spec m ρ k₀ A B 0 :=
    ⟨Fin.elim0, fun i => Fin.elim0 i,
      fun q hq => by simpa [partialComp, scheduleIter] using hinit_inter q hq,
      fun h => by omega⟩
  have hex_prefix : ∀ j : ℕ, ∃ _ : ParallelShrinkPrefix spec m ρ k₀ A B j, True := by
    intro j
    induction j with
    | zero => exact ⟨st0, trivial⟩
    | succ j ih =>
      rcases ih with ⟨st, -⟩
      exact parallelShrinkPrefix_step spec m hρ0 k₀ hA_closed hB_closed j st
  obtain ⟨st, -⟩ := hex_prefix p
  refine ⟨p, st.hs, st.hisot, ?_⟩
  intro T hT
  rcases Finset.mem_image.mp hT with ⟨q, hq_fin, rfl⟩
  have hq : q ∈ spec.paths (m + p) := List.mem_toFinset.mp hq_fin
  let G : SolidTorus ≃ₜ SolidTorus := partialComp st.hs p le_rfl
  let anc : List ℕ := q.drop p
  have hanc : anc ∈ spec.paths m := spec.drop_mem_paths hq
  have hrad_q : Set.range (G ∘ (spec.emb q).toFun) ⊆
      (spec.emb anc).toFun '' {x : SolidTorus | ‖(x.1 : Euc 2)‖ ≤ ρ} :=
    st.hrad hp_ge q hq
  have hsub_range : Set.range (G ∘ (spec.emb q).toFun) ⊆ Set.range (spec.emb anc).toFun :=
    hrad_q.trans (Set.image_subset_range _ _)
  have hint0 : Disjoint (Set.range (G ∘ (spec.emb q).toFun)) A ∨
      Disjoint (Set.range (G ∘ (spec.emb q).toFun)) B := by
    have h := st.hinter q hq
    rwa [hp0] at h
  have hdisj_anc :
      Disjoint (Set.range (G ∘ (spec.emb q).toFun)) (stdDiscA (spec.emb anc) k₀) ∨
      Disjoint (Set.range (G ∘ (spec.emb q).toFun)) (stdDiscB (spec.emb anc) k₀) :=
    hint0.imp
      (Disjoint.mono_right (Set.subset_biUnion_of_mem (u := fun a => stdDiscA (spec.emb a) k₀) hanc))
      (Disjoint.mono_right (Set.subset_biUnion_of_mem (u := fun a => stdDiscB (spec.emb a) k₀) hanc))
  let pull : SolidTorus → SolidTorus := fun r =>
    (spec.emb anc).toHomeoRange.symm ⟨G ((spec.emb q).toFun r), hsub_range ⟨r, rfl⟩⟩
  have hpull_cont : Continuous pull :=
    (spec.emb anc).toHomeoRange.symm.continuous.comp
      ((G.continuous.comp (spec.emb q).continuous_toFun).codRestrict fun r => hsub_range ⟨r, rfl⟩)
  have hpull_apply : ∀ r : SolidTorus, (spec.emb anc).toFun (pull r) = G ((spec.emb q).toFun r) := by
    intro r
    exact congrArg Subtype.val ((spec.emb anc).toHomeoRange.apply_symm_apply
      ⟨G ((spec.emb q).toFun r), hsub_range ⟨r, rfl⟩⟩)
  have hpull_norm : ∀ r : SolidTorus, ‖((pull r).1 : Euc 2)‖ ≤ ρ := by
    intro r
    obtain ⟨x, hxρ, hxEq⟩ := hrad_q ⟨r, rfl⟩
    have hEq : x = pull r := (spec.emb anc).injective (hxEq.trans (hpull_apply r).symm)
    rwa [← hEq]
  let W : Set (UnitSphere 2) := Set.range (fun r => (pull r).2)
  have hW_preconn : IsPreconnected W :=
    (isConnected_range (continuous_snd.comp hpull_cont)).isPreconnected
  have hW_dist : ∀ r₁ r₂ : SolidTorus, dist (pull r₁).2 (pull r₂).2 ≤ 2 * Real.pi / (k₀ : ℝ) := by
    have hfrom_disj : ∀ offset : ℝ,
        Disjoint (Set.range (G ∘ (spec.emb q).toFun)) (stdDiscSet (spec.emb anc) k₀ offset) →
        ∀ r₁ r₂ : SolidTorus, dist (pull r₁).2 (pull r₂).2 ≤ 2 * Real.pi / (k₀ : ℝ) := by
      intro offset hdisj r₁ r₂
      refine circleArc_of_avoid_equispaced hk₀_pos offset hW_preconn ?_
        (pull r₁).2 ⟨r₁, rfl⟩ (pull r₂).2 ⟨r₂, rfl⟩
      rintro j ⟨r, hr⟩
      have hmem : G ((spec.emb q).toFun r) ∈ stdDiscSet (spec.emb anc) k₀ offset := by
        rw [← hpull_apply r]
        exact Set.mem_iUnion.mpr ⟨j, ⟨pull r, hr, rfl⟩⟩
      exact Set.disjoint_left.mp hdisj ⟨r, rfl⟩ hmem
    rcases hdisj_anc with hA' | hB'
    · exact hfrom_disj 0 hA'
    · exact hfrom_disj (1 / (2 * (k₀ : ℝ))) hB'
  have hdiam_le : Metric.diam (G '' Set.range (spec.emb q).toFun) ≤ ε / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨_, ⟨r₁, rfl⟩, rfl⟩ _ ⟨_, ⟨r₂, rfl⟩, rfl⟩
    rw [← hpull_apply r₁, ← hpull_apply r₂]
    have hd1 : dist (pull r₁).1 (pull r₂).1 < δ := by
      have htri : dist (pull r₁).1 (pull r₂).1 ≤ 2 * ρ := by
        change ‖((pull r₁).1 : Euc 2) - ((pull r₂).1 : Euc 2)‖ ≤ 2 * ρ
        calc ‖((pull r₁).1 : Euc 2) - ((pull r₂).1 : Euc 2)‖
            ≤ ‖((pull r₁).1 : Euc 2)‖ + ‖((pull r₂).1 : Euc 2)‖ := norm_sub_le _ _
          _ ≤ ρ + ρ := add_le_add (hpull_norm r₁) (hpull_norm r₂)
          _ = 2 * ρ := by ring
      exact lt_of_le_of_lt htri h2ρ_lt
    have hd2 : dist (pull r₁).2 (pull r₂).2 < δ := lt_of_le_of_lt (hW_dist r₁ r₂) h2pi_lt
    have hdist_lt : dist (pull r₁) (pull r₂) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hd1 hd2
    exact le_of_lt (hδ_uc anc hanc (pull r₁) (pull r₂) hdist_lt)
  exact lt_of_le_of_lt hdiam_le (half_lt_self hε)

/-- **BKKPR Theorem 8.4 (Sufficiency, rel `(DS.stageUnion 1)ᶜ`)** for `ParallelRamifiedBWSpec`. -/
theorem parallelRamifiedBW_shrinks_of_hits_zero (spec : ParallelRamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      (spec.definingSequence.stageUnion 1)ᶜ :=
  spec.definingSequence.definingSequence_shrinks_of_stage_shrink
    (spec.parallelRamifiedBW_stageIsotopicallyShrinkable hzero).stage_shrink 1 mQ hmQ

/-- **BKKPR Theorem 8.4 (Sufficiency, rel `∂(D² × S¹)`)** for `ParallelRamifiedBWSpec`. -/
theorem parallelRamifiedBW_shrinks_rel_boundary_of_hits_zero (spec : ParallelRamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary := by
  intro ε hε
  obtain ⟨h, hfix, hdist⟩ := spec.parallelRamifiedBW_shrinks_of_hits_zero hzero mQ hmQ ε hε
  exact ⟨h, fun x hx => hfix x (spec.boundary_subset_compl_stageUnion_one hx), hdist⟩

/-- Explicit `IsShrinkableRel` (Bing Shrinking Criterion) form for `ParallelRamifiedBWSpec`. -/
theorem parallelRamifiedBW_isShrinkableRel_of_hits_zero (spec : ParallelRamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @IsShrinkableRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary := by
  let _ : MetricSpace spec.definingSequence.decomp.QuotSpace := mQ.replaceTopology hmQ.symm
  have _ : CompactSpace spec.definingSequence.decomp.QuotSpace :=
    spec.definingSequence.decomp.compactSpace_quotSpace
  exact isShrinkableRel_of_approximableByHomeomorphsRel
    (spec.parallelRamifiedBW_shrinks_rel_boundary_of_hits_zero hzero mQ hmQ)

/-- **BKKPR Theorem 8.1 / Theorem 26.1 (Sufficiency)** for `ParallelRamifiedBWSpec` under
`spec.sched = bwSchedule b` and `∑ b_i / 2^i = ∞`. -/
theorem parallelRamifiedBW_shrinks_of_not_summable (spec : ParallelRamifiedBWSpec) {b : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b)
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i))
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.parallelRamifiedBW_shrinks_rel_boundary_of_hits_zero
    (fun m k => hsched ▸ bwSchedule_hits_zero_of_not_summable hdiv m k) mQ hmQ

/-- Explicit `IsShrinkableRel` corollary under `spec.sched = bwSchedule b` and `∑ b_i / 2^i = ∞`. -/
theorem parallelRamifiedBW_isShrinkableRel_of_not_summable (spec : ParallelRamifiedBWSpec)
    {b : ℕ → ℕ} (hsched : spec.sched = bwSchedule b)
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i))
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @IsShrinkableRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.parallelRamifiedBW_isShrinkableRel_of_hits_zero
    (fun m k => hsched ▸ bwSchedule_hits_zero_of_not_summable hdiv m k) mQ hmQ

/-- **BKKPR Scholium 8.13 (General Schedule Form)** for `ParallelRamifiedBWSpec`. -/
theorem parallelRamifiedBW_scholium_8_13_of_hits_zero (spec : ParallelRamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0) :
    ∃ (h : ℕ → SolidTorus ≃ₜ SolidTorus) (G_inf : C(SolidTorus, SolidTorus))
      (e : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          ((spec.definingSequence.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n)) ∧
      Filter.Tendsto
        (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (spec.definingSequence.stageUnion 1)ᶜ, G_inf x = x) ∧
      (∀ x ∈ solidTorusBoundary, G_inf x = x) ∧
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ spec.definingSequence.decomp.rel x y) ∧
      (∀ x : SolidTorus, e (spec.definingSequence.decomp.proj x) = G_inf x) ∧
      (∀ Δ ∈ spec.definingSequence.decomp.elements, ∃ y : SolidTorus, G_inf '' Δ = {y}) := by
  have hS : spec.definingSequence.StageIsotopicallyShrinkable :=
    spec.parallelRamifiedBW_stageIsotopicallyShrinkable hzero
  obtain ⟨h, G_inf, e, hisot, htend, hsurj, hfix1, hfib, hfac⟩ :=
    spec.definingSequence.definingSequence_scholium_limit hS 1
  refine ⟨h, G_inf, e, hisot, htend, hsurj, hfix1,
    fun x hx => hfix1 x (spec.boundary_subset_compl_stageUnion_one hx), hfib, hfac, ?_⟩
  rintro Δ ⟨c, rfl⟩
  obtain ⟨x₀, hx₀⟩ := c.inter_nonempty
  refine ⟨G_inf x₀, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hxΔ, rfl⟩
    exact (hfib x x₀).mpr (Or.inr ⟨c.inter, ⟨c, rfl⟩, hxΔ, hx₀⟩)
  · rintro rfl
    exact ⟨x₀, hx₀, rfl⟩

/-- **BKKPR Scholium 8.13 / Scholium 26.2 for `ParallelRamifiedBWSpec`**:
Exact parallel-before-Bing and parallel-before-signed-Whitehead generalization of
`RamifiedBWSpec.mixedRamifiedBW_scholium_8_13`. Under `spec.sched = bwSchedule b` and
`¬ Summable (fun i => (b i : ℝ) / 2 ^ i)`, produces the full staged shrinking homeomorphism
sequence `h`, uniform limit `G_inf : C(SolidTorus, SolidTorus)` fixing `solidTorusBoundary`
pointwise with fibers equal to `spec.definingSequence.decomp.rel`, and quotient homeomorphism
`e : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus`. -/
theorem parallelRamifiedBW_scholium_8_13 (spec : ParallelRamifiedBWSpec) {b : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b)
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i)) :
    ∃ (h : ℕ → SolidTorus ≃ₜ SolidTorus) (G_inf : C(SolidTorus, SolidTorus))
      (e : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          ((spec.definingSequence.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n)) ∧
      Filter.Tendsto
        (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (spec.definingSequence.stageUnion 1)ᶜ, G_inf x = x) ∧
      (∀ x ∈ solidTorusBoundary, G_inf x = x) ∧
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ spec.definingSequence.decomp.rel x y) ∧
      (∀ x : SolidTorus, e (spec.definingSequence.decomp.proj x) = G_inf x) ∧
      (∀ Δ ∈ spec.definingSequence.decomp.elements, ∃ y : SolidTorus, G_inf '' Δ = {y}) :=
  spec.parallelRamifiedBW_scholium_8_13_of_hits_zero
    (fun m k => hsched ▸ bwSchedule_hits_zero_of_not_summable hdiv m k)

/-- **BKKPR Theorem 5.4 (Pure Parallel-Before-Bing Shrinks)**:
Every pure (parallel-before-Bing or ramified) Bing decomposition of `D² × S¹` shrinks rel
`solidTorusBoundary`. -/
theorem parallelPureBing_shrinks (spec : ParallelRamifiedBWSpec)
    (hsched : spec.sched = fun _ => LayerKind.bing)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.parallelRamifiedBW_shrinks_rel_boundary_of_hits_zero
    (fun m k => ⟨k, hsched ▸ pureBing_hits_zero m k⟩) mQ hmQ

/-! ### Part 5: Ambient Pushforward to Any Compact Metric Space (`S³`, `B⁴`, `StandardHandleH`) -/

section AmbientPushforward

section AmbientExtend

variable {X : Type*} [TopologicalSpace X]

private noncomputable def extendBoundaryFixingMap (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) (f : SolidTorus → SolidTorus) (x : X) : X := by
  classical
  exact if hx : x ∈ Set.range ι then ι (f (hι_emb.toHomeomorph.symm ⟨x, hx⟩)) else x

private lemma extendBoundaryFixingMap_apply (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) (f : SolidTorus → SolidTorus) (p : SolidTorus) :
    extendBoundaryFixingMap ι hι_emb f (ι p) = ι (f p) := by
  classical
  unfold extendBoundaryFixingMap
  have hp : ι p ∈ Set.range ι := ⟨p, rfl⟩
  rw [dite_eq_left hp]
  have hsymm : hι_emb.toHomeomorph.symm ⟨ι p, hp⟩ = p := by
    apply hι_emb.toHomeomorph.injective
    apply Subtype.ext
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [hsymm]

private lemma extendBoundaryFixingMap_of_not_range (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) (f : SolidTorus → SolidTorus) {x : X}
    (hx : x ∉ Set.range ι) :
    extendBoundaryFixingMap ι hι_emb f x = x := by
  classical
  unfold extendBoundaryFixingMap
  rw [dite_eq_right hx]

private lemma extendBoundaryFixingMap_of_not_int (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) {f : SolidTorus → SolidTorus}
    (hf_fix : ∀ p ∈ solidTorusBoundary, f p = p) {x : X} (hx : x ∉ ι '' intSolidTorus) :
    extendBoundaryFixingMap ι hι_emb f x = x := by
  by_cases hmem : x ∈ Set.range ι
  · rcases hmem with ⟨p, rfl⟩
    have hp_not_int : p ∉ intSolidTorus := fun hp => hx ⟨p, hp, rfl⟩
    have hpB : p ∈ solidTorusBoundary := mem_solidTorusBoundary_iff_not_int.mpr hp_not_int
    rw [extendBoundaryFixingMap_apply, hf_fix p hpB]
  · exact extendBoundaryFixingMap_of_not_range ι hι_emb f hmem

variable [T2Space X]

private lemma continuous_extendBoundaryFixingMap (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) (hι_open : IsOpen (ι '' intSolidTorus))
    {f : SolidTorus → SolidTorus} (hf_cont : Continuous f)
    (hf_fix : ∀ p ∈ solidTorusBoundary, f p = p) :
    Continuous (extendBoundaryFixingMap ι hι_emb f) := by
  have hcl1 : IsClosed (Set.range ι) := (isCompact_range hι_emb.continuous).isClosed
  have hcl2 : IsClosed (ι '' intSolidTorus)ᶜ := hι_open.isClosed_compl
  have hcov : Set.range ι ∪ (ι '' intSolidTorus)ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ι '' intSolidTorus
    · exact Or.inl (Set.image_subset_range _ _ hx)
    · exact Or.inr hx
  have hc1 : ContinuousOn (extendBoundaryFixingMap ι hι_emb f) (Set.range ι) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.range ι).domRestrict (extendBoundaryFixingMap ι hι_emb f) =
        fun x => ι (f (hι_emb.toHomeomorph.symm x)) := by
      funext x
      have hx : ι (hι_emb.toHomeomorph.symm x) = x.1 :=
        congrArg Subtype.val (hι_emb.toHomeomorph.apply_symm_apply x)
      change extendBoundaryFixingMap ι hι_emb f x.1 = ι (f (hι_emb.toHomeomorph.symm x))
      rw [← hx, extendBoundaryFixingMap_apply]
    rw [hEq]
    exact hι_emb.continuous.comp (hf_cont.comp hι_emb.toHomeomorph.symm.continuous)
  have hc2 : ContinuousOn (extendBoundaryFixingMap ι hι_emb f) (ι '' intSolidTorus)ᶜ :=
    continuousOn_id.congr fun x hx => extendBoundaryFixingMap_of_not_int ι hι_emb hf_fix hx
  rw [← continuousOn_univ, ← hcov]
  exact hc1.union_of_isClosed hc2 hcl1 hcl2

private noncomputable def extendBoundaryFixingHomeo (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) (hι_open : IsOpen (ι '' intSolidTorus))
    (g : SolidTorus ≃ₜ SolidTorus) (hg_fix : ∀ p ∈ solidTorusBoundary, g p = p) : X ≃ₜ X where
  toFun := extendBoundaryFixingMap ι hι_emb g
  invFun := extendBoundaryFixingMap ι hι_emb g.symm
  left_inv x := by
    by_cases hx : x ∈ Set.range ι
    · rcases hx with ⟨p, rfl⟩
      rw [extendBoundaryFixingMap_apply, extendBoundaryFixingMap_apply, g.symm_apply_apply]
    · rw [extendBoundaryFixingMap_of_not_range ι hι_emb g hx,
        extendBoundaryFixingMap_of_not_range ι hι_emb g.symm hx]
  right_inv x := by
    by_cases hx : x ∈ Set.range ι
    · rcases hx with ⟨p, rfl⟩
      rw [extendBoundaryFixingMap_apply, extendBoundaryFixingMap_apply, g.apply_symm_apply]
    · rw [extendBoundaryFixingMap_of_not_range ι hι_emb g.symm hx,
        extendBoundaryFixingMap_of_not_range ι hι_emb g hx]
  continuous_toFun := continuous_extendBoundaryFixingMap ι hι_emb hι_open g.continuous hg_fix
  continuous_invFun := continuous_extendBoundaryFixingMap ι hι_emb hι_open g.symm.continuous
    fun p hp => g.symm_apply_eq.mpr (hg_fix p hp).symm

private lemma continuous_extendBoundaryFixingIsotopy (ι : SolidTorus → X)
    (hι_emb : Topology.IsEmbedding ι) (hι_open : IsOpen (ι '' intSolidTorus))
    (F : Set.Icc (0 : ℝ) 1 → SolidTorus ≃ₜ SolidTorus)
    (hF_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × SolidTorus => F p.1 p.2))
    (hF_fix : ∀ s, ∀ p ∈ solidTorusBoundary, F s p = p) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × X =>
      extendBoundaryFixingHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) := by
  let S1 : Set (Set.Icc (0 : ℝ) 1 × X) := Set.univ ×ˢ Set.range ι
  let S2 : Set (Set.Icc (0 : ℝ) 1 × X) := Set.univ ×ˢ (ι '' intSolidTorus)ᶜ
  have hS1 : IsClosed S1 := isClosed_univ.prod (isCompact_range hι_emb.continuous).isClosed
  have hS2 : IsClosed S2 := isClosed_univ.prod hι_open.isClosed_compl
  have hcov : S1 ∪ S2 = Set.univ := by
    ext ⟨s, x⟩
    simp only [S1, S2, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff,
      iff_true]
    by_cases hx : x ∈ ι '' intSolidTorus
    · exact Or.inl (Set.image_subset_range _ _ hx)
    · exact Or.inr hx
  have hc1 : ContinuousOn
      (fun p : Set.Icc (0 : ℝ) 1 × X =>
        extendBoundaryFixingHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) S1 := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ψ : S1 → Set.Icc (0 : ℝ) 1 × SolidTorus := fun q =>
      (q.1.1, hι_emb.toHomeomorph.symm ⟨q.1.2, q.2.2⟩)
    have hψ_cont : Continuous ψ :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (hι_emb.toHomeomorph.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    have hEq : S1.domRestrict
        (fun p : Set.Icc (0 : ℝ) 1 × X =>
          extendBoundaryFixingHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) =
        fun q => ι (F (ψ q).1 (ψ q).2) := by
      funext q
      have hq : ι (hι_emb.toHomeomorph.symm ⟨q.1.2, q.2.2⟩) = q.1.2 :=
        congrArg Subtype.val (hι_emb.toHomeomorph.apply_symm_apply ⟨q.1.2, q.2.2⟩)
      change extendBoundaryFixingMap ι hι_emb (F q.1.1) q.1.2 = ι (F q.1.1 (ψ q).2)
      rw [← hq, extendBoundaryFixingMap_apply]
    rw [hEq]
    exact hι_emb.continuous.comp (hF_cont.comp hψ_cont)
  have hc2 : ContinuousOn
      (fun p : Set.Icc (0 : ℝ) 1 × X =>
        extendBoundaryFixingHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) S2 :=
    continuous_snd.continuousOn.congr fun p hp =>
      extendBoundaryFixingMap_of_not_int ι hι_emb (hF_fix p.1) hp.2
  rw [← continuousOn_univ, ← hcov]
  exact hc1.union_of_isClosed hc2 hS1 hS2

end AmbientExtend

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Pushforward of stages `1, 2, …` of `spec.definingSequence` along an embedding
`ι : SolidTorus ↪ X` into any compact metric space `X` (`S³`, `B⁴`, `StandardHandleH`, …). -/
noncomputable def ambientDefiningSequence (spec : ParallelRamifiedBWSpec)
    (ι : SolidTorus → X) (hι_emb : Topology.IsEmbedding ι) : DefiningSequence X where
  stage n := (spec.definingSequence.stage (1 + n)).image (fun T => ι '' T)
  nonempty n S hS := by
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    exact (spec.definingSequence.nonempty (1 + n) T hT).image ι
  compact n S hS := by
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    exact (spec.definingSequence.compact (1 + n) T hT).image hι_emb.continuous
  pairwiseDisjoint n := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨T₂, hT₂, rfl⟩
    have hTne : T₁ ≠ T₂ := fun h => hne (by rw [h])
    exact (spec.definingSequence.pairwiseDisjoint (1 + n) hT₁ hT₂ hTne).image
      hι_emb.injective.injOn (Set.subset_univ _) (Set.subset_univ _)
  nested n S hS := by
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    obtain ⟨T', hT', hsub⟩ := spec.definingSequence.nested (1 + n) T hT
    exact ⟨ι '' T', Finset.mem_image_of_mem _ hT', Set.image_mono hsub⟩

lemma ambientDefiningSequence_compl_int_subset (spec : ParallelRamifiedBWSpec)
    (ι : SolidTorus → X) (hι_emb : Topology.IsEmbedding ι) :
    (ι '' intSolidTorus)ᶜ ⊆ ((spec.ambientDefiningSequence ι hι_emb).stageUnion 0)ᶜ := by
  intro x hx hxU
  rcases ((spec.ambientDefiningSequence ι hι_emb).mem_stageUnion_iff).mp hxU with ⟨S, hS, hxS⟩
  rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
  rcases hxS with ⟨p, hpT, rfl⟩
  have hpU1 : p ∈ spec.definingSequence.stageUnion 1 :=
    spec.definingSequence.subset_stageUnion hT hpT
  have hpInt : p ∈ intSolidTorus := by
    by_contra hnot
    have hpB : p ∈ solidTorusBoundary := mem_solidTorusBoundary_iff_not_int.mpr hnot
    exact spec.boundary_subset_compl_stageUnion_one hpB hpU1
  exact hx ⟨p, hpInt, rfl⟩

lemma ambientDefiningSequence_rel_iff (spec : ParallelRamifiedBWSpec)
    (ι : SolidTorus → X) (hι_emb : Topology.IsEmbedding ι) (x y : X) :
    (spec.ambientDefiningSequence ι hι_emb).decomp.rel x y ↔
      x = y ∨ ∃ u v : SolidTorus, ι u = x ∧ ι v = y ∧ spec.definingSequence.decomp.rel u v := by
  let DS := spec.definingSequence
  let ADS := spec.ambientDefiningSequence ι hι_emb
  rw [ADS.rel_iff]
  constructor
  · rintro (rfl | hall)
    · exact Or.inl rfl
    · obtain ⟨S₀, hS₀, hx₀, hy₀⟩ := hall 0
      rcases Finset.mem_image.mp hS₀ with ⟨T₀, hT₀, rfl⟩
      rcases hx₀ with ⟨u, hu₀, rfl⟩
      rcases hy₀ with ⟨v, hv₀, rfl⟩
      refine Or.inr ⟨u, v, rfl, rfl, (DS.rel_iff).mpr (Or.inr fun k => ?_)⟩
      cases k with
      | zero =>
        obtain ⟨T', hT', hsub⟩ := DS.nested 0 T₀ hT₀
        exact ⟨T', hT', hsub hu₀, hsub hv₀⟩
      | succ n =>
        obtain ⟨S, hS, hxu, hyv⟩ := hall n
        rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
        rcases hxu with ⟨u', hu', huEq⟩
        rcases hyv with ⟨v', hv', hvEq⟩
        have hT' : T ∈ DS.stage (n + 1) := by simpa [Nat.add_comm] using hT
        exact ⟨T, hT', hι_emb.injective huEq ▸ hu', hι_emb.injective hvEq ▸ hv'⟩
  · rintro (rfl | ⟨u, v, rfl, rfl, hrel⟩)
    · exact Or.inl rfl
    · rcases (DS.rel_iff).mp hrel with rfl | hall
      · exact Or.inl rfl
      · refine Or.inr fun n => ?_
        obtain ⟨T, hT, huT, hvT⟩ := hall (1 + n)
        exact ⟨ι '' T, Finset.mem_image_of_mem _ hT, ⟨u, huT, rfl⟩, ⟨v, hvT, rfl⟩⟩

theorem ambientDefiningSequence_stageIsotopicallyShrinkable (spec : ParallelRamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0)
    (ι : SolidTorus → X) (hι_emb : Topology.IsEmbedding ι)
    (hι_open : IsOpen (ι '' intSolidTorus)) :
    (spec.ambientDefiningSequence ι hι_emb).StageIsotopicallyShrinkable := by
  classical
  let DS := spec.definingSequence
  let ADS := spec.ambientDefiningSequence ι hι_emb
  have hS := spec.parallelRamifiedBW_stageIsotopicallyShrinkable hzero
  intro m ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hι_emb.continuous) (ε / 2) (half_pos hε)
  obtain ⟨p, hs, hisot, hdiam⟩ := hS (1 + m) δ hδ_pos
  have hpres_aux : ∀ (j : ℕ) (hj : j ≤ p), DS.PreservesStage (1 + m) (partialComp hs j hj) := by
    intro j
    induction j with
    | zero => intro _; exact PreservesCollection.refl (DS.stage (1 + m))
    | succ j ih =>
      intro hj
      have hj_le : j ≤ p := Nat.le_of_succ_le hj
      have hG := ih hj_le
      have hdisj := DS.pairwiseDisjoint (1 + m)
      have himg : (DS.stage (1 + m)).image (fun T => partialComp hs j hj_le '' T) =
          DS.stage (1 + m) := by
        ext S
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨T, hT, rfl⟩; rwa [hG.image_eq hdisj hT]
        · intro hS; exact ⟨S, hS, hG.image_eq hdisj hS⟩
      have hstep := (hisot ⟨j, hj⟩).preserves.mono_stage DS (Nat.le_add_right (1 + m) j)
        (partialComp hs j hj_le)
      rw [himg] at hstep
      exact hG.trans hstep
  have hfixB_of_pres : ∀ (j : Fin p) (g : SolidTorus ≃ₜ SolidTorus),
      PreservesCollection
        ((DS.stage ((1 + m) + j.val)).image
          (fun T => partialComp hs j.val (Nat.le_of_lt j.isLt) '' T)) g →
      ∀ x ∈ solidTorusBoundary, g x = x := by
    intro j g hg x hxB
    apply hg.1 x
    intro S hS hxS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    obtain ⟨T1, hT1, hsub⟩ := DS.exists_ancestor (by omega : 1 ≤ (1 + m) + j.val) hT
    obtain ⟨y, hyT, hyEq⟩ := hxS
    have hy1 : y ∈ DS.stageUnion 1 := DS.subset_stageUnion hT1 (hsub hyT)
    have hG_pres1 : DS.PreservesStage 1 (partialComp hs j.val (Nat.le_of_lt j.isLt)) := by
      have hG : PreservesCollection (DS.stage (1 + m))
          (partialComp hs j.val (Nat.le_of_lt j.isLt)) := hpres_aux j.val (Nat.le_of_lt j.isLt)
      have hEq1 : (DS.stage (1 + m)).image (fun T => Homeomorph.refl SolidTorus '' T) =
          DS.stage (1 + m) := by simp
      have hEq2 : (DS.stage 1).image (fun T => Homeomorph.refl SolidTorus '' T) =
          DS.stage 1 := by simp
      have h1 : PreservesCollection
          ((DS.stage (1 + m)).image (fun T => Homeomorph.refl SolidTorus '' T))
          (partialComp hs j.val (Nat.le_of_lt j.isLt)) := by
        rwa [hEq1]
      have h2 := h1.mono_stage DS (by omega : 1 ≤ 1 + m) (Homeomorph.refl SolidTorus)
      rwa [hEq2] at h2
    have hxU1 : x ∈ DS.stageUnion 1 := by
      rcases (DS.mem_stageUnion_iff).mp hy1 with ⟨U, hU, hyU⟩
      rw [← hyEq]
      exact DS.subset_stageUnion hU (hG_pres1.2 U hU y hyU)
    exact spec.boundary_subset_compl_stageUnion_one hxB hxU1
  have hhs_fixB : ∀ (j : Fin p), ∀ x ∈ solidTorusBoundary, hs j x = x :=
    fun j => hfixB_of_pres j (hs j) (hisot j).preserves
  let hsX : Fin p → X ≃ₜ X := fun j =>
    extendBoundaryFixingHomeo ι hι_emb hι_open (hs j) (hhs_fixB j)
  have hpart_apply : ∀ (j : ℕ) (hj : j ≤ p) (u : SolidTorus),
      partialComp hsX j hj (ι u) = ι (partialComp hs j hj u) := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj u
      change hsX ⟨j, hj⟩ (partialComp hsX j (Nat.le_of_succ_le hj) (ι u)) =
        ι (hs ⟨j, hj⟩ (partialComp hs j (Nat.le_of_succ_le hj) u))
      rw [ih (Nat.le_of_succ_le hj) u]
      exact extendBoundaryFixingMap_apply ι hι_emb (hs ⟨j, hj⟩) _
  refine ⟨p, hsX, ?_, ?_⟩
  · intro j
    rcases hisot j with ⟨F, hF_cont, hF_0, hF_1, hF_pres⟩
    have hF_fix : ∀ t, ∀ u ∈ solidTorusBoundary, F t u = u :=
      fun t => hfixB_of_pres j (F t) (hF_pres t)
    let FX : Set.Icc (0 : ℝ) 1 → X ≃ₜ X := fun t =>
      extendBoundaryFixingHomeo ι hι_emb hι_open (F t) (hF_fix t)
    refine ⟨FX, continuous_extendBoundaryFixingIsotopy ι hι_emb hι_open F hF_cont hF_fix, ?_, ?_, ?_⟩
    · apply Homeomorph.ext
      intro x
      change extendBoundaryFixingMap ι hι_emb (F 0) x = x
      by_cases hx : x ∈ Set.range ι
      · rcases hx with ⟨u, rfl⟩
        rw [extendBoundaryFixingMap_apply, hF_0]; rfl
      · exact extendBoundaryFixingMap_of_not_range ι hι_emb (F 0) hx
    · apply Homeomorph.ext
      intro x
      change extendBoundaryFixingMap ι hι_emb (F 1) x = extendBoundaryFixingMap ι hι_emb (hs j) x
      rw [hF_1]
    · intro t
      refine ⟨fun x hx => ?_, fun S hS x hx => ?_⟩
      · by_cases hmem : x ∈ Set.range ι
        · rcases hmem with ⟨u, rfl⟩
          change extendBoundaryFixingMap ι hι_emb (F t) (ι u) = ι u
          rw [extendBoundaryFixingMap_apply]
          congr 1
          apply (hF_pres t).1 u
          intro U hU huU
          rcases Finset.mem_image.mp hU with ⟨T, hT, rfl⟩
          rcases huU with ⟨v, hvT, hvEq⟩
          have hmemS : partialComp hsX j.val (Nat.le_of_lt j.isLt) '' (ι '' T) ∈
              (ADS.stage (m + j.val)).image
                (fun S => partialComp hsX j.val (Nat.le_of_lt j.isLt) '' S) := by
            refine Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ?_)
            simpa [Nat.add_assoc] using hT
          apply hx _ hmemS
          refine ⟨ι v, ⟨v, hvT, rfl⟩, ?_⟩
          rw [hpart_apply, hvEq]
        · exact extendBoundaryFixingMap_of_not_range ι hι_emb (F t) hmem
      · rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
        rcases Finset.mem_image.mp hS' with ⟨T, hT, rfl⟩
        rcases hx with ⟨_, ⟨v, hvT, rfl⟩, rfl⟩
        rw [hpart_apply]
        change extendBoundaryFixingMap ι hι_emb (F t) (ι (partialComp hs j.val _ v)) ∈ _
        rw [extendBoundaryFixingMap_apply]
        have hT' : T ∈ DS.stage ((1 + m) + j.val) := by simpa [Nat.add_assoc] using hT
        have hmem_Ft : F t (partialComp hs j.val (Nat.le_of_lt j.isLt) v) ∈
            partialComp hs j.val (Nat.le_of_lt j.isLt) '' T :=
          (hF_pres t).2 _ (Finset.mem_image_of_mem _ hT') _ ⟨v, hvT, rfl⟩
        rcases hmem_Ft with ⟨w, hwT, hwEq⟩
        refine ⟨ι w, ⟨w, hwT, rfl⟩, ?_⟩
        rw [hpart_apply, hwEq]
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    have hT' : T ∈ DS.stage ((1 + m) + p) := by simpa [Nat.add_assoc] using hT
    have hdiamT : Metric.diam (partialComp hs p le_rfl '' T) < δ := hdiam T hT'
    have hdiam_le : Metric.diam (partialComp hsX p le_rfl '' (ι '' T)) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ _ ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩
      rw [hpart_apply, hpart_apply]
      have hdist_lt : dist (partialComp hs p le_rfl u₁) (partialComp hs p le_rfl u₂) < δ :=
        lt_of_le_of_lt
          (Metric.dist_le_diam_of_mem
            ((DS.compact _ T hT').image (partialComp hs p le_rfl).continuous).isBounded
            ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩)
          hdiamT
      exact le_of_lt (hδ_uc hdist_lt)
    exact lt_of_le_of_lt hdiam_le (half_lt_self hε)

/-- **Ambient BKKPR Scholium 8.13 for `ParallelRamifiedBWSpec`** in ANY compact metric space `X`
(e.g. `S³ = UnitSphere 4`, `B⁴`, `StandardHandleH`): given any embedding `ι : SolidTorus ↪ X`
with `IsOpen (ι '' intSolidTorus)`, produces the staged ambient shrinking isotopies on `X` fixing
`(ι '' intSolidTorus)ᶜ` pointwise, the uniform limit `G_inf : C(X, X)`, and the quotient
homeomorphism `e : (spec.ambientDefiningSequence ι hι_emb).decomp.QuotSpace ≃ₜ X`. -/
theorem parallelRamifiedBW_ambient_scholium_8_13 (spec : ParallelRamifiedBWSpec) {b : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b)
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i))
    (ι : SolidTorus → X) (hι_emb : Topology.IsEmbedding ι)
    (hι_open : IsOpen (ι '' intSolidTorus)) :
    ∃ (h : ℕ → X ≃ₜ X) (G_inf : C(X, X))
      (e : (spec.ambientDefiningSequence ι hι_emb).decomp.QuotSpace ≃ₜ X),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          (((spec.ambientDefiningSequence ι hι_emb).stage n).image (fun T => seqComp h n '' T))
          (h n)) ∧
      Filter.Tendsto
        (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(X, X)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (ι '' intSolidTorus)ᶜ, G_inf x = x) ∧
      (∀ x y : X, G_inf x = G_inf y ↔
        x = y ∨ ∃ u v : SolidTorus, ι u = x ∧ ι v = y ∧ spec.definingSequence.decomp.rel u v) ∧
      (∀ x : X, e ((spec.ambientDefiningSequence ι hι_emb).decomp.proj x) = G_inf x) := by
  have hS := spec.ambientDefiningSequence_stageIsotopicallyShrinkable
    (fun m k => hsched ▸ bwSchedule_hits_zero_of_not_summable hdiv m k) ι hι_emb hι_open
  obtain ⟨h, G_inf, e, hisot, htend, hsurj, hfix0, hfib, hfac⟩ :=
    (spec.ambientDefiningSequence ι hι_emb).definingSequence_scholium_limit hS 0
  refine ⟨h, G_inf, e, by simpa using hisot, htend, hsurj,
    fun x hx => hfix0 x (spec.ambientDefiningSequence_compl_int_subset ι hι_emb hx),
    fun x y => (hfib x y).trans (spec.ambientDefiningSequence_rel_iff ι hι_emb x y), hfac⟩

end AmbientPushforward

end ParallelRamifiedBWSpec

/-! ### Part 6: Exact Backward Compatibility with Legacy `RamifiedBWSpec` -/

/-- Embed any legacy `RamifiedBWSpec` verbatim into `ParallelRamifiedBWSpec`. -/
def RamifiedBWSpec.toParallelSpec (spec : RamifiedBWSpec) : ParallelRamifiedBWSpec where
  sched := spec.sched
  bingNode p := BingNodeSpec.ramified (spec.bingLeftMul p) (spec.bingRightMul p)
    (spec.bingLeftMul_pos p) (spec.bingRightMul_pos p)
  whiteheadNode p := WhiteheadNodeSpec.ramified true (spec.whiteheadMul p) (spec.whiteheadMul_pos p)

lemma RamifiedBWSpec.toParallelSpec_childCount (spec : RamifiedBWSpec) (p : List ℕ) :
    spec.toParallelSpec.childCount p = spec.childCount p := by
  unfold ParallelRamifiedBWSpec.childCount ParallelRamifiedBWSpec.childList
    RamifiedBWSpec.childCount RamifiedBWSpec.toParallelSpec
  cases h : spec.sched p.length <;> simp [h]

private lemma solidTorusEmb_ext {e₁ e₂ : SolidTorusEmb} (h : e₁.toFun = e₂.toFun) : e₁ = e₂ := by
  cases e₁
  cases e₂
  simp only at h
  subst h
  rfl

private lemma list_getElem_congr {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂) {c : ℕ}
    (hc₁ : c < L₁.length) (hc₂ : c < L₂.length) : L₁[c]'hc₁ = L₂[c]'hc₂ := by
  subst hL
  rfl

lemma RamifiedBWSpec.toParallelSpec_childEmb (spec : RamifiedBWSpec) (p : List ℕ) (c : ℕ) :
    spec.toParallelSpec.childEmb p c = spec.childEmb p c := by
  unfold ParallelRamifiedBWSpec.childEmb RamifiedBWSpec.childEmb
  by_cases hc : c < spec.childCount p
  · have hc' : c < spec.toParallelSpec.childCount p := by
      rwa [spec.toParallelSpec_childCount p]
    rw [dite_eq_left hc']
    unfold RamifiedBWSpec.childCount at hc
    cases hsc : spec.sched p.length with
    | bing =>
      rw [hsc] at hc
      dsimp only at hc ⊢
      have hL_eq : spec.toParallelSpec.childList p =
          (BingNodeSpec.ramified (spec.bingLeftMul p) (spec.bingRightMul p)
            (spec.bingLeftMul_pos p) (spec.bingRightMul_pos p)).children := by
        simp [ParallelRamifiedBWSpec.childList, RamifiedBWSpec.toParallelSpec, hsc]
      have hlen : c < (BingNodeSpec.ramified (spec.bingLeftMul p) (spec.bingRightMul p)
          (spec.bingLeftMul_pos p) (spec.bingRightMul_pos p)).children.length := by
        simpa using hc
      rw [list_getElem_congr hL_eq hc' hlen]
      by_cases hL : c < spec.bingLeftMul p
      · rw [dite_eq_left hL]
        simp [BingNodeSpec.children, List.getElem_append_left, hL, BingNodeSpec.bingLParallel]
      · have hR : c - spec.bingLeftMul p < spec.bingRightMul p := by omega
        rw [dite_eq_right hL, dite_eq_left hR]
        simp [BingNodeSpec.children, List.getElem_append_right, Nat.le_of_not_lt hL,
          BingNodeSpec.bingRParallel]
    | whitehead =>
      rw [hsc] at hc
      dsimp only at hc ⊢
      have hL_eq : spec.toParallelSpec.childList p =
          (WhiteheadNodeSpec.ramified true (spec.whiteheadMul p)
            (spec.whiteheadMul_pos p)).children := by
        simp [ParallelRamifiedBWSpec.childList, RamifiedBWSpec.toParallelSpec, hsc]
      have hlen : c < (WhiteheadNodeSpec.ramified true (spec.whiteheadMul p)
          (spec.whiteheadMul_pos p)).children.length := by
        simpa using hc
      rw [list_getElem_congr hL_eq hc' hlen, dite_eq_left hc]
      simp [WhiteheadNodeSpec.children, WhiteheadNodeSpec.whSignedParallel]
  · have hc' : ¬ c < spec.toParallelSpec.childCount p := by
      rwa [spec.toParallelSpec_childCount p]
    rw [dite_eq_right hc']
    unfold RamifiedBWSpec.childCount at hc
    cases hsc : spec.sched p.length with
    | bing =>
      rw [hsc] at hc
      dsimp only at hc ⊢
      have hL : ¬ c < spec.bingLeftMul p := by omega
      have hR : ¬ c - spec.bingLeftMul p < spec.bingRightMul p := by omega
      rw [dite_eq_right hL, dite_eq_right hR]
    | whitehead =>
      rw [hsc] at hc
      dsimp only at hc ⊢
      rw [dite_eq_right hc]

lemma RamifiedBWSpec.toParallelSpec_paths (spec : RamifiedBWSpec) (n : ℕ) :
    spec.toParallelSpec.paths n = spec.paths n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ParallelRamifiedBWSpec.paths, RamifiedBWSpec.paths, ih,
      spec.toParallelSpec_childCount]

lemma RamifiedBWSpec.toParallelSpec_emb (spec : RamifiedBWSpec) (p : List ℕ) :
    spec.toParallelSpec.emb p = spec.emb p := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    unfold ParallelRamifiedBWSpec.emb RamifiedBWSpec.emb
    by_cases hc : c < spec.childCount rest
    · have hc' : c < spec.toParallelSpec.childCount rest := by
        rwa [spec.toParallelSpec_childCount rest]
      rw [dite_eq_left hc', dite_eq_left hc]
      apply solidTorusEmb_ext
      change (spec.toParallelSpec.emb rest).toFun ∘ (spec.toParallelSpec.childEmb rest c).toFun =
        (spec.emb rest).toFun ∘ (spec.childEmb rest c).toFun
      rw [ih, spec.toParallelSpec_childEmb rest c]
    · have hc' : ¬ c < spec.toParallelSpec.childCount rest := by
        rwa [spec.toParallelSpec_childCount rest]
      rw [dite_eq_right hc', dite_eq_right hc, ih]

lemma RamifiedBWSpec.toParallelSpec_definingSequence_stage (spec : RamifiedBWSpec) (n : ℕ) :
    spec.toParallelSpec.definingSequence.stage n = spec.definingSequence.stage n := by
  simp only [ParallelRamifiedBWSpec.definingSequence, RamifiedBWSpec.definingSequence,
    spec.toParallelSpec_paths, spec.toParallelSpec_emb]

end Poincare4DModern.Decomposition
