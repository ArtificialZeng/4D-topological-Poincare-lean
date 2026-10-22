import TorusCollar
import Poincare4D.FiniteNormalCharts

/-!
# CL-ACTUAL-TORUS-PRODUCT-NEIGHBORHOOD, CP2: a genuinely open product chart of the interior torus

We prove the frozen `innerChartTarget`. CP1 (a closed product embedding of a compact product) does NOT
imply openness. Openness is proved here separately, through the actual quotient topology.

- **Local chart.** The existing `FiniteNormalGerms.isOpenEmbedding_localChart` is the open chart of the
  open cross set into the child plumbing space. It is proved there from the adjunction quotient, away
  from the ports.
- **Realization coordinates (`annulusHomeomorph`).** The product `(Circle × Circle) × ball 0 (δ/2)` is
  homeomorphic to an OPEN product of two annuli, by `(u, t) ↦ ((r₀ + t₁) u₁, (faceRadius + t₂) u₂)`
  with `r₀ = normalRadius − δ/2`. The inverse is the explicit polar readout `annulusInv`. The annuli lie in
  the open cross set, with `‖z‖ < normalRadius` (`annulus_subset_localSource`).
- **Quotient openness (`isOpen_blockIn_image`).** The `blockIn` image of an open set of child-block points
  off the physical boundary is open in the actual `BlockUnion T`. Through `InfiniteCorrected.homeomorph`
  and `homeomorph_block`, its complement in the root handle is the closed set made of:
  - the root block;
  - the other depth-1 regions;
  - the `nodeBlock` image of the complement;
  - the depth-2 regions under `v`.

  Disjointness uses `root_child_coincidence` (the corrected marks are boundary points),
  `disjoint_regions`, and `node_overlap` (the explicit tubes are boundary points). The cover uses
  `region_layer_cover`, and the root region is the whole handle.
- The chart points have `‖z‖ < normalRadius`, so they are not physical boundary points
  (`chart_not_boundary`).

Hence `innerOpenPoint` is an open embedding into `BlockUnion T`. Its image lies in `T₃ − C₁₋₂` and is
open there, and the chart comes with a homeomorphism onto its image and the explicit inverse readout.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.TorusNeighborhood

open Set Metric Topology unitInterval Function
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding region RootHandle)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (faceRadius)

/-! ### Openness at the quotient level -/

theorem correctedMark_mem_boundary {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.OuterTorus n) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ FiniteKinkBoundary.boundarySet sign := by
  change FiniteKinkPlumbing.outsideInclusion sign _ ∈ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  left
  exact mem_sphere_zero_iff_norm.mp (FiniteCorrectedOuterMark.markingTwist sign a).1.2

theorem region_root_univ (T : LevelTree) (r : Vertex T 0) : region T 0 r = univ := by
  obtain rfl : r = FiniteBranchingPlumbingTower.rootVertex T := rootVertex_unique T r
  exact eq_univ_of_forall fun x => ⟨x, rfl⟩

theorem isClosed_region (T : LevelTree) (d : ℕ) (v : Vertex T d) : IsClosed (region T d v) :=
  (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeEmbedding T d v).isClosed_range

theorem child_not_mem_grandchild_region (T : LevelTree) (w : Vertex T 2)
    (p : FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1))
    (hp : p ∉ FiniteKinkBoundary.boundarySet (T.sign 1 (T.children 1 w).1)) :
    nodeBlock T 1 (T.children 1 w).1 p ∉ region T 2 w := by
  intro h
  obtain ⟨a, rfl⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap T 1 w p).mp h
  exact hp (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)

theorem child_not_mem_grandchild_region' (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v))
    (p : FiniteKinkPlumbing.Space (T.sign 1 v)) (hp : p ∉ FiniteKinkBoundary.boundarySet (T.sign 1 v)) :
    nodeBlock T 1 v p ∉ region T 2 ((T.children 1).symm ⟨v, k⟩) := by
  have h := child_not_mem_grandchild_region T ((T.children 1).symm ⟨v, k⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h p hp

/-- The image of an open set of child-block points off the physical boundary is open in the root handle. -/
theorem isOpen_nodeBlock_image (T : LevelTree) (v : Vertex T 1) (U : Set (FiniteKinkPlumbing.Space (T.sign 1 v)))
    (hU : IsOpen U) (hb : ∀ p ∈ U, p ∉ FiniteKinkBoundary.boundarySet (T.sign 1 v)) :
    IsOpen (nodeBlock T 1 v '' U) := by
  set r := (T.children 0 v).1 with hr
  let C : Set (RootHandle T) :=
    range (nodeBlock T 0 r) ∪
      (⋃ k : Fin (T.kinkCount 0 r), ⋃ (_ : (T.children 0).symm ⟨r, k⟩ ≠ v), region T 1 ((T.children 0).symm ⟨r, k⟩)) ∪
      nodeBlock T 1 v '' Uᶜ ∪
      ⋃ k : Fin (T.kinkCount 1 v), region T 2 ((T.children 1).symm ⟨v, k⟩)
  have hC : IsClosed C := by
    refine ((IsClosed.union ?_ ?_).union ?_).union ?_
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 r).isClosed_range
    · exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => isClosed_region T 1 _
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 v).isClosedMap _ hU.isClosed_compl
    · exact isClosed_iUnion_of_finite fun k => isClosed_region T 2 _
  have hcompl : (nodeBlock T 1 v '' U)ᶜ = C := by
    ext x
    constructor
    · intro hx
      have hxr : x ∈ region T 0 r := by rw [region_root_univ]; trivial
      rw [CassonDesignRealization.ArbitraryTree.region_layer_cover] at hxr
      rcases hxr with hroot | hreg
      · exact Or.inl (Or.inl (Or.inl hroot))
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hreg
        by_cases hw : (T.children 0).symm ⟨r, k⟩ = v
        · rw [hw, CassonDesignRealization.ArbitraryTree.region_layer_cover] at hk
          rcases hk with ⟨p, rfl⟩ | hk2
          · exact Or.inl (Or.inr ⟨p, fun hp => hx ⟨p, hp, rfl⟩, rfl⟩)
          · exact Or.inr hk2
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hw, hk⟩⟩)))
    · rintro hC ⟨p, hp, rfl⟩
      rcases hC with ((hroot | hreg) | hU') | hgr
      · obtain ⟨q, hq⟩ := hroot
        have := (ThreeStageMeridian.root_child_coincidence T r q v p hq).2
        obtain ⟨a, ha⟩ := this
        exact hb p hp (ha ▸ correctedMark_mem_boundary _ a)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hreg
        obtain ⟨hw, hk⟩ := mem_iUnion.mp hk
        exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 (Ne.symm hw))
          ⟨_, rfl⟩ hk
      · obtain ⟨q, hq, he⟩ := hU'
        have := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 v).injective he
        exact hq (this ▸ hp)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hgr
        exact child_not_mem_grandchild_region' T v k p (hb p hp) hk
  rw [← isClosed_compl_iff, hcompl]
  exact hC

/-- **Openness in the actual quotient.** The `blockIn` image of an open set of child-block points off the
physical boundary is open in `BlockUnion T`. -/
theorem isOpen_blockIn_image (T : LevelTree) (v : Vertex T 1) (U : Set (FiniteKinkPlumbing.Space (T.sign 1 v)))
    (hU : IsOpen U) (hb : ∀ p ∈ U, p ∉ FiniteKinkBoundary.boundarySet (T.sign 1 v)) :
    IsOpen (blockIn T 1 v '' U) := by
  let h := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T
  have he : blockIn T 1 v '' U =
      h ⁻¹' ((Subtype.val : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T → RootHandle T) ⁻¹'
        (nodeBlock T 1 v '' U)) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block T 1 v p).symm⟩
    · rintro ⟨p, hp, hyp⟩
      refine ⟨p, hp, h.injective (Subtype.ext ?_)⟩
      rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]
      exact hyp
  rw [he]
  exact (continuous_subtype_val.isOpen_preimage _ (isOpen_nodeBlock_image T v U hU hb)).preimage h.continuous

/-! ### The open annulus product in realization coordinates -/

/-- The radius `normalRadius − δ/2` of the interior torus. -/
def innerRadius : ℝ := normalRadius - collarWidth / 2

theorem innerRadius_num : innerRadius = 7 / 64 := by
  obtain ⟨hn, -, -, hw⟩ := radii_num
  rw [innerRadius, hn, hw]; norm_num

theorem abs_lt_of_mem_ball {t : ℝ × ℝ} {r : ℝ} (ht : t ∈ ball (0 : ℝ × ℝ) r) : |t.1| < r ∧ |t.2| < r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at ht
  exact ht

/-- The open product of two annuli in realization coordinates. -/
def annulusSet : Set KinkyPlumbing.Ambient :=
  {a | ‖a.1‖ ∈ ball innerRadius (collarWidth / 2) ∧ ‖a.2‖ ∈ ball faceRadius (collarWidth / 2)}

theorem isOpen_annulusSet : IsOpen annulusSet :=
  (isOpen_ball.preimage (continuous_norm.comp continuous_fst)).inter
    (isOpen_ball.preimage (continuous_norm.comp continuous_snd))

theorem annulus_bounds {a : KinkyPlumbing.Ambient} (ha : a ∈ annulusSet) :
    6 / 64 < ‖a.1‖ ∧ ‖a.1‖ < normalRadius ∧ 11 / 64 < ‖a.2‖ ∧ ‖a.2‖ < 13 / 64 := by
  obtain ⟨hn, -, hf, hw⟩ := radii_num
  have h1 := ha.1
  have h2 := ha.2
  rw [mem_ball, Real.dist_eq, abs_lt, innerRadius_num, hw] at h1
  rw [mem_ball, Real.dist_eq, abs_lt, hf, hw] at h2
  rw [hn]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem annulus_subset_localSource : annulusSet ⊆ GlobalPlumbingInteriorCharts.localSource := by
  intro a ha
  obtain ⟨-, hp, -, -⟩ := radii_num
  obtain ⟨h1, h2, h3, h4⟩ := annulus_bounds ha
  right
  exact ⟨h2, by rw [hp]; linarith⟩

theorem collarAmbient_inner (u : Circle × Circle) (t : ℝ × ℝ) :
    collarAmbient u (innerCentre + t) = ((innerRadius + t.1) • (u.1 : ℂ), (faceRadius + t.2) • (u.2 : ℂ)) := by
  simp only [collarAmbient, innerCentre, innerRadius, Prod.fst_add, Prod.snd_add, zero_add]
  congr 2
  ring

theorem inner_radii_pos (t : ball (0 : ℝ × ℝ) (collarWidth / 2)) :
    0 < innerRadius + t.1.1 ∧ 0 < faceRadius + t.1.2 := by
  obtain ⟨-, -, hf, hw⟩ := radii_num
  obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball t.2
  rw [abs_lt] at h1 h2
  rw [innerRadius_num, hf]
  constructor <;> linarith [h1.1, h2.1]

theorem norm_inner_fst (u : Circle × Circle) (t : ball (0 : ℝ × ℝ) (collarWidth / 2)) :
    ‖(innerRadius + t.1.1) • (u.1 : ℂ)‖ = innerRadius + t.1.1 := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (inner_radii_pos t).1.le]

theorem norm_inner_snd (u : Circle × Circle) (t : ball (0 : ℝ × ℝ) (collarWidth / 2)) :
    ‖(faceRadius + t.1.2) • (u.2 : ℂ)‖ = faceRadius + t.1.2 := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (inner_radii_pos t).2.le]

theorem collarAmbient_mem_annulus (p : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2)) :
    collarAmbient p.1 (innerCentre + p.2.1) ∈ annulusSet := by
  obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball p.2.2
  rw [collarAmbient_inner]
  constructor
  · rw [mem_ball, Real.dist_eq, norm_inner_fst p.1 p.2, add_sub_cancel_left]; exact h1
  · rw [mem_ball, Real.dist_eq, norm_inner_snd p.1 p.2, add_sub_cancel_left]; exact h2

/-- Unit direction of a nonzero complex number, as a point of `Circle`. -/
def unitDir (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), ThreeStageMeridian.mem_unitSphere_of_norm (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)])⟩

theorem annulus_ne_zero {a : KinkyPlumbing.Ambient} (ha : a ∈ annulusSet) : a.1 ≠ 0 ∧ a.2 ≠ 0 := by
  obtain ⟨h1, -, h3, -⟩ := annulus_bounds ha
  exact ⟨fun h => by rw [h, norm_zero] at h1; norm_num at h1, fun h => by rw [h, norm_zero] at h3; norm_num at h3⟩

/-- The inverse polar readout on the open annulus product. -/
def annulusInv (a : annulusSet) : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2) :=
  ((unitDir a.1.1 (annulus_ne_zero a.2).1, unitDir a.1.2 (annulus_ne_zero a.2).2),
    ⟨(‖a.1.1‖ - innerRadius, ‖a.1.2‖ - faceRadius), by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := a.2.1
      have h2 := a.2.2
      rw [mem_ball, Real.dist_eq] at h1 h2
      exact ⟨h1, h2⟩⟩)

theorem unitDir_smul (r : ℝ) (hr : 0 < r) (u : Circle) (h : (r • (u : ℂ)) ≠ 0) : unitDir (r • (u : ℂ)) h = u := by
  apply Subtype.ext
  change r • (u : ℂ) / ((‖r • (u : ℂ)‖ : ℝ) : ℂ) = u
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, Complex.real_smul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem unitDir_eq (z : ℂ) (h : z ≠ 0) (r : ℝ) (hr : 0 < r) (u : Circle) (hz : z = r • (u : ℂ)) :
    unitDir z h = u := by
  subst hz
  exact unitDir_smul r hr u h

/-- The open product chart in realization coordinates: an explicit homeomorphism. -/
def annulusHomeomorph : ((Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2)) ≃ₜ annulusSet where
  toFun p := ⟨collarAmbient p.1 (innerCentre + p.2.1), collarAmbient_mem_annulus p⟩
  invFun := annulusInv
  left_inv p := by
    have hp1 := (inner_radii_pos p.2).1
    have hp2 := (inner_radii_pos p.2).2
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext (Prod.ext ?_ ?_))
    · show unitDir (collarAmbient p.1 (innerCentre + p.2.1)).1
        (annulus_ne_zero (collarAmbient_mem_annulus p)).1 = p.1.1
      exact unitDir_eq _ _ _ hp1 _ (by rw [collarAmbient_inner])
    · show unitDir (collarAmbient p.1 (innerCentre + p.2.1)).2
        (annulus_ne_zero (collarAmbient_mem_annulus p)).2 = p.1.2
      exact unitDir_eq _ _ _ hp2 _ (by rw [collarAmbient_inner])
    · change ‖(collarAmbient p.1 (innerCentre + p.2.1)).1‖ - innerRadius = p.2.1.1
      rw [collarAmbient_inner]
      change ‖(innerRadius + p.2.1.1) • (p.1.1 : ℂ)‖ - innerRadius = _
      rw [norm_inner_fst p.1 p.2]; ring
    · change ‖(collarAmbient p.1 (innerCentre + p.2.1)).2‖ - faceRadius = p.2.1.2
      rw [collarAmbient_inner]
      change ‖(faceRadius + p.2.1.2) • (p.1.2 : ℂ)‖ - faceRadius = _
      rw [norm_inner_snd p.1 p.2]; ring
  right_inv a := by
    apply Subtype.ext
    change collarAmbient (annulusInv a).1 (innerCentre + (annulusInv a).2.1) = a.1
    rw [collarAmbient_inner]
    have h1 : ‖a.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (annulus_ne_zero a.2).1
    have h2 : ‖a.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (annulus_ne_zero a.2).2
    refine Prod.ext ?_ ?_
    · change (innerRadius + (‖a.1.1‖ - innerRadius)) • (a.1.1 / (‖a.1.1‖ : ℂ)) = a.1.1
      rw [add_sub_cancel, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h1)]
    · change (faceRadius + (‖a.1.2‖ - faceRadius)) • (a.1.2 / (‖a.1.2‖ : ℂ)) = a.1.2
      rw [add_sub_cancel, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h2)]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have : Continuous fun p : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2) =>
        collarAmbient p.1 (innerCentre + p.2.1) := by unfold collarAmbient; fun_prop
    exact this
  continuous_invFun := by
    have hz : Continuous fun a : annulusSet => a.1.1 := continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun a : annulusSet => a.1.2 := continuous_snd.comp continuous_subtype_val
    refine (((hz.div (Complex.continuous_ofReal.comp (continuous_norm.comp hz))
      (fun a => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (annulus_ne_zero a.2).1))).subtype_mk _).prodMk
      ((hw.div (Complex.continuous_ofReal.comp (continuous_norm.comp hw))
      (fun a => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (annulus_ne_zero a.2).2))).subtype_mk _)).prodMk
      ((((continuous_norm.comp hz).sub continuous_const).prodMk
        ((continuous_norm.comp hw).sub continuous_const)).subtype_mk _)

/-! ### CP2: the open product chart in the actual complement -/

/-- The chart source point of the open product. -/
def chartSrc (p : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2)) : GlobalPlumbingInteriorCharts.localSource :=
  ⟨collarAmbient p.1 (innerCentre + p.2.1), annulus_subset_localSource (collarAmbient_mem_annulus p)⟩

theorem isOpenEmbedding_chartSrc : IsOpenEmbedding chartSrc := by
  apply IsOpenEmbedding.of_comp _ GlobalPlumbingInteriorCharts.isOpen_localSource.isOpenEmbedding_subtypeVal
  exact isOpen_annulusSet.isOpenEmbedding_subtypeVal.comp annulusHomeomorph.isOpenEmbedding

theorem innerOpenPoint_eq (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    innerOpenPoint T v j = blockIn T 1 v ∘ FiniteNormalGerms.localChart (T.sign 1 v) j ∘ chartSrc := rfl

theorem chart_not_boundary (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (p : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2)) :
    FiniteNormalGerms.localChart (T.sign 1 v) j (chartSrc p) ∉ FiniteKinkBoundary.boundarySet (T.sign 1 v) := by
  change FiniteKinkPlumbing.localInclusion (T.sign 1 v) j _ ∉ _
  rw [FiniteKinkBoundary.localInclusion_mem_iff]
  change ¬ ¬ (‖(KinkyPlumbing.closedRealization _ _ _).1‖ < normalRadius ∨
    ‖(KinkyPlumbing.closedRealization _ _ _).2‖ < normalRadius)
  rw [not_not]
  left
  have hr : KinkyPlumbing.closedRealization (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingInteriorCharts.localLift (T.sign 1 v j) (chartSrc p)) = collarAmbient p.1 (innerCentre + p.2.1) :=
    congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)
  rw [hr]
  exact (annulus_bounds (collarAmbient_mem_annulus p)).2.1

/-- **CP2.** -/
theorem innerChart_holds : innerChartTarget := by
  intro T hT v j
  have hF := (FiniteNormalGerms.isOpenEmbedding_localChart (T.sign 1 v) j).comp isOpenEmbedding_chartSrc
  have hopen : IsOpenEmbedding (innerOpenPoint T v j) := by
    refine ⟨?_, ?_⟩
    · rw [innerOpenPoint_eq]
      exact (DistinguishedTorus.isEmbedding_blockIn T 1 v).comp hF.isEmbedding
    · rw [innerOpenPoint_eq, range_comp]
      exact isOpen_blockIn_image T v _ hF.isOpen_range (by
        rintro _ ⟨p, rfl⟩
        exact chart_not_boundary T v j p)
  refine ⟨hopen, fun p => collarPoint_mem T v j _, continuous_subtype_val.isOpen_preimage _ hopen.isOpen_range,
    ⟨hopen.isEmbedding.toHomeomorph, fun p => rfl⟩, fun u => ?_, fun p => ?_⟩
  · unfold innerOpenPoint innerTorPoint
    congr 3
    simp
  · have hp1 := (inner_radii_pos p.2).1
    have hp2 := (inner_radii_pos p.2).2
    rw [collarAmbient_inner]
    simp only [innerReadout]
    rw [norm_inner_fst p.1 p.2, norm_inner_snd p.1 p.2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change (innerRadius + p.2.1.1) • (p.1.1 : ℂ) / ((innerRadius + p.2.1.1 : ℝ) : ℂ) = p.1.1
      rw [Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp1.ne')]
    · change (faceRadius + p.2.1.2) • (p.1.2 : ℂ) / ((faceRadius + p.2.1.2 : ℝ) : ℂ) = p.1.2
      rw [Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp2.ne')]
    · change innerRadius + p.2.1.1 - (normalRadius - collarWidth / 2) = p.2.1.1
      rw [innerRadius]; ring
    · change faceRadius + p.2.1.2 - faceRadius = p.2.1.2
      ring

end Poincare4D.TorusNeighborhood
