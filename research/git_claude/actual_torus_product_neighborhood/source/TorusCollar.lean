import TorusNeighborhoodTarget
import TorusEmbedding

/-!
# CL-ACTUAL-TORUS-PRODUCT-NEIGHBORHOOD: exact defect, closed collar, CP1 closed product

- **`requestedFormulaDefect_holds`.** Two facts about the requested full-ball formula:
  - for `s₁ > 0` and `|s₂| < faceRadius − normalRadius` the realization leaves `closedCrossSet`;
  - `childTor` lies in the physical boundary `FiniteKinkBoundary.boundarySet` of the child kinky handle.
- **`collar_holds`.** The collar `(Circle × Circle) × halfSquare → BlockUnion T` is continuous and
  injective from a compact space into a T2 space, so it is a closed embedding.
  - `BlockUnion T` is T2 through the existing `InfiniteCorrected.homeomorph` onto a subspace of the
    compact handle in `ℂ²`.
  - The collar lies in `T₃ − C₁₋₂`: child points off the child core, by `child_mem` and
    `local_not_core`.
  - Its zero edge is literally `childTor`.
- **`innerProduct_holds` (CP1).** The interior Hopf torus at radii `(normalRadius − δ/2, faceRadius)` has a
  closed product embedding of `(Circle × Circle) × closedBall 0 (δ/4)`.
- **`collarHomotopy`.** The explicit inward isotopy `τ ↦ collar at s = τ • (−δ/2, 0)`, from the exact
  `childTor` to the interior torus. Every slice is a closed embedding
  (`collarHomotopy_slice_isClosedEmbedding`) and every point lies in `T₃ − C₁₋₂`. The angular
  coordinates never move; only the first radius moves inward, by `δ/2`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.TorusNeighborhood

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (childTor circlePatch circleAmbient faceRadius threeStagePrefix lowSpine)

theorem radii_num : normalRadius = 1 / 8 ∧ portRadius = 1 / 4 ∧ faceRadius = 3 / 16 ∧ collarWidth = 1 / 32 := by
  have hn : normalRadius = 1 / 8 := by norm_num [normalRadius]
  refine ⟨hn, by norm_num [portRadius], ?_, rfl⟩
  rw [faceRadius, ThreeStageMeridian.gap_val, hn]; norm_num

/-! ### The exact defect of the requested full-ball formula -/

theorem requestedFormulaDefect_holds : requestedFormulaDefect := by
  obtain ⟨hn, hp, hf, -⟩ := radii_num
  refine ⟨fun u s hs1 hs2 hmem => ?_, fun T v j u => ?_⟩
  · rw [hf, hn, abs_lt] at hs2
    have e1 : ‖(collarAmbient u s).1‖ = normalRadius + s.1 := by
      change ‖(normalRadius + s.1) • (u.1 : ℂ)‖ = _
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by rw [hn]; linarith)]
    have e2 : ‖(collarAmbient u s).2‖ = faceRadius + s.2 := by
      change ‖(faceRadius + s.2) • (u.2 : ℂ)‖ = _
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by rw [hf]; linarith)]
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e2, hf, hn] at h2; linarith
    · rw [e1, hn] at h1; linarith
  · rw [FiniteKinkBoundary.localInclusion_mem_iff]
    change ¬ (‖(KinkyPlumbing.closedRealization _ _ (circlePatch (T.sign 1 v j) u)).1‖ < normalRadius ∨
      ‖(KinkyPlumbing.closedRealization _ _ (circlePatch (T.sign 1 v j) u)).2‖ < normalRadius)
    rw [ThreeStageMeridian.realization_circlePatch]
    rintro (h | h)
    · change ‖normalRadius • (u.1 : ℂ)‖ < normalRadius at h
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by rw [hn]; norm_num)] at h
      exact lt_irrefl _ h
    · change ‖faceRadius • (u.2 : ℂ)‖ < normalRadius at h
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by rw [hf]; norm_num), hf, hn] at h
      norm_num at h

/-! ### The collar -/

theorem halfSquare_bounds {s : ℝ × ℝ} (hs : s ∈ halfSquare) :
    0 < normalRadius + s.1 ∧ 0 < faceRadius + s.2 := by
  obtain ⟨hn, -, hf, hw⟩ := radii_num
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedBall hs.1
  rw [abs_le, hw] at h1 h2
  rw [hn, hf]
  constructor <;> linarith

theorem collarPatch_realization (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (p : (Circle × Circle) × halfSquare) :
    KinkyPlumbing.closedRealization (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).symm
        ⟨collarAmbient p.1 p.2.1, collarAmbient_mem p.1 p.2.2⟩) = collarAmbient p.1 p.2.1 :=
  congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)

theorem collarPoint_mem (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (p : (Circle × Circle) × halfSquare) : collarPoint T v j p ∈ threeStagePrefix T \ lowSpine T := by
  obtain ⟨h1, h2⟩ := halfSquare_bounds p.2.2
  apply ThreeStageMeridian.child_mem
  apply ThreeStageMeridian.local_not_core
  · rw [collarPatch_realization]
    exact smul_ne_zero h1.ne' (Circle.coe_ne_zero _)
  · rw [collarPatch_realization]
    exact smul_ne_zero h2.ne' (Circle.coe_ne_zero _)

theorem continuous_collarAmbient : Continuous fun p : (Circle × Circle) × halfSquare => collarAmbient p.1 p.2.1 := by
  unfold collarAmbient
  fun_prop

theorem continuous_collarPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    Continuous (collarPoint T v j) :=
  (blockIn T 1 v).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ j).continuous.comp
    ((KinkyPlumbing.closedPlumbingHomeomorph _ _).symm.continuous.comp
      (continuous_collarAmbient.subtype_mk _)))

theorem collarAmbient_injective {p q : (Circle × Circle) × halfSquare}
    (h : collarAmbient p.1 p.2.1 = collarAmbient q.1 q.2.1) : p = q := by
  obtain ⟨hp1, hp2⟩ := halfSquare_bounds p.2.2
  obtain ⟨hq1, hq2⟩ := halfSquare_bounds q.2.2
  have e1 := congrArg (fun a : KinkyPlumbing.Ambient => ‖a.1‖) h
  have e2 := congrArg (fun a : KinkyPlumbing.Ambient => ‖a.2‖) h
  simp only [collarAmbient, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hp1.le,
    Real.norm_of_nonneg hp2.le, Real.norm_of_nonneg hq1.le, Real.norm_of_nonneg hq2.le] at e1 e2
  have hs1 : p.2.1.1 = q.2.1.1 := by linarith
  have hs2 : p.2.1.2 = q.2.1.2 := by linarith
  have hu1 : (p.1.1 : ℂ) = q.1.1 := by
    have := congrArg Prod.fst h
    simp only [collarAmbient] at this
    rw [hs1] at this
    exact smul_right_injective ℂ hq1.ne' this
  have hu2 : (p.1.2 : ℂ) = q.1.2 := by
    have := congrArg Prod.snd h
    simp only [collarAmbient] at this
    rw [hs2] at this
    exact smul_right_injective ℂ hq2.ne' this
  exact Prod.ext (Prod.ext (Subtype.ext hu1) (Subtype.ext hu2)) (Subtype.ext (Prod.ext hs1 hs2))

theorem collarPoint_injective (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    Injective (collarPoint T v j) := by
  intro p q h
  have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective h
  have h2 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ j).injective h1
  have h3 := (KinkyPlumbing.closedPlumbingHomeomorph _ _).symm.injective h2
  exact collarAmbient_injective (congrArg Subtype.val h3)

instance (T : LevelTree) : T2Space (BlockUnion T) :=
  (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).isEmbedding.t2Space

theorem isCompact_halfSquare : IsCompact halfSquare :=
  (isCompact_closedBall (0 : ℝ × ℝ) collarWidth).inter_right (isClosed_le continuous_fst continuous_const)

instance : CompactSpace halfSquare := isCompact_iff_compactSpace.mp isCompact_halfSquare

/-- **The closed collar.** -/
theorem collar_holds : collarTarget := by
  intro T _ v j
  refine ⟨(continuous_collarPoint T v j).isClosedEmbedding (collarPoint_injective T v j),
    collarPoint_mem T v j, fun u => ?_⟩
  change blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j _) =
    blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j (circlePatch (T.sign 1 v j) u))
  unfold circlePatch
  congr 3
  apply Subtype.ext
  change collarAmbient u 0 = circleAmbient u
  simp [collarAmbient, circleAmbient]

/-! ### CP1: the closed product of the interior torus -/

/-- The domain inclusion of the closed inner product into the collar. -/
def innerClosedDomain (p : (Circle × Circle) × closedBall (0 : ℝ × ℝ) (collarWidth / 4)) :
    (Circle × Circle) × halfSquare :=
  (p.1, ⟨innerCentre + p.2.1, inner_mem_halfSquare (closedBall_quarter_subset p.2.2)⟩)

theorem continuous_innerClosedDomain : Continuous innerClosedDomain :=
  continuous_fst.prodMk ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem injective_innerClosedDomain : Injective innerClosedDomain := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x : (Circle × Circle) × halfSquare => x.2.1) h
  simp only [innerClosedDomain, add_right_inj] at h1 h2
  exact Prod.ext h1 (Subtype.ext h2)

theorem innerClosedPoint_eq (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    innerClosedPoint T v j = collarPoint T v j ∘ innerClosedDomain := rfl

/-- The collar homotopy from `childTor` to the interior torus. -/
def collarHomotopy (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    C(I × (Circle × Circle), BlockUnion T) :=
  ⟨fun p => collarPoint T v j (p.2, ⟨(p.1 : ℝ) • innerCentre, by
      have h := inner_mem_halfSquare (t := ((p.1 : ℝ) - 1) • innerCentre) (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [p.1.2.2])]
        have hc : ‖innerCentre‖ = collarWidth / 2 := by
          simp only [innerCentre, Prod.norm_def, norm_neg, norm_zero, Real.norm_eq_abs]
          norm_num [collarWidth]
        rw [hc]
        nlinarith [p.1.2.1, p.1.2.2, (by norm_num [collarWidth] : (0 : ℝ) < collarWidth)])
      have he : innerCentre + ((p.1 : ℝ) - 1) • innerCentre = (p.1 : ℝ) • innerCentre := by
        rw [sub_smul, one_smul]; abel
      rwa [he] at h⟩),
    (continuous_collarPoint T v j).comp (continuous_snd.prodMk
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).subtype_mk _))⟩

/-- **CP1.** -/
theorem innerProduct_holds : innerProductTarget := by
  intro T hT v j
  refine ⟨?_, fun p => collarPoint_mem T v j _, fun u => ?_, collarHomotopy T v j,
    fun p => collarPoint_mem T v j _, fun u => ?_, fun u => ?_⟩
  · rw [innerClosedPoint_eq]
    exact ((continuous_collarPoint T v j).comp continuous_innerClosedDomain).isClosedEmbedding
      ((collarPoint_injective T v j).comp injective_innerClosedDomain)
  · unfold innerClosedPoint innerTorPoint
    congr 3
    simp
  · change collarPoint T v j (u, ⟨((0 : I) : ℝ) • innerCentre, _⟩) = _
    rw [(collar_holds T hT v j).2.2 u |>.symm]
    congr 3
    simp
  · change collarPoint T v j (u, ⟨((1 : I) : ℝ) • innerCentre, _⟩) = _
    unfold innerTorPoint
    congr 3
    simp

/-- **Every slice of the inward isotopy is an embedding.** -/
theorem collarHomotopy_slice_isClosedEmbedding (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (τ : I) :
    IsClosedEmbedding (fun u => collarHomotopy T v j (τ, u)) :=
  ((collarHomotopy T v j).continuous.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding (by
    intro u u' h
    have := collarPoint_injective T v j h
    exact congrArg Prod.fst this)

end Poincare4D.TorusNeighborhood
