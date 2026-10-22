import JunctionChart

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: the junction chart is an open embedding

**Off the junction slice the junction chart IS an old chart.**
- Outside side (`s_j X < 0`): it is the ORIGINAL outside-arc seam chart at the lifted parameter
  (`jChart_eq_seamChart`). The lift is `x + 1` at `0 ≡ 1`, where `eArg` is periodic.
- Local side, in the exact-collar cone (`s_j X > 0`, `−Im x ≤ 2 s_j X`): it is the ORIGINAL crossing chart of any
  centre whose source contains the point (`jChart_eq_crossChart`). The closed-cross-set membership of the original
  collar puts the point inside the port disk.

**Openness** (`isOpenMap_jChart`), point by point:
- child interior: `isOpen_outside_set` and the original quotient criterion;
- parent interior: `isOpen_cdisk_image` and the IFT image of `jPolar`;
- seam off the slice: the old open embeddings `isOpenEmbedding_seamChart` and `isOpenEmbedding_crossChart`;
- junction slice (`jNhd_slice`): the half-ball surjectivity of `jPolarC` gives a parent open set
  `cdisk '' {p | jDiskInv p ∈ ball ∩ admissible}`. The matching child set comes from the child coordinates whose seam
  projection lands in the same ball. The two sets are glued by the ORIGINAL criterion `isOpen_seam_blockUnion`, whose
  boundary conditions are exactly `eam_jPoint`/`cm_jPoint`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

theorem eArg_add_one (τ : ℝ) : eArg (τ + 1) = eArg τ := by
  unfold eArg
  rw [show 2 * Real.pi * (τ + 1) = 2 * Real.pi * τ + 2 * Real.pi by ring, Circle.exp_add_two_pi]

theorem childCoord_lift (nC : ℕ) (m : ℤ) (δ : ℝ) (j : Bool) (q : ℂ × ℂ) :
    childCoord nC m δ (q + jLift j) = childCoord nC m δ q := by
  cases j
  · unfold childCoord
    simp [jLift, eArg_add_one]
  · have : q + jLift true = q := by ext <;> simp [jLift]
    rw [this]

section chart

variable (T : LevelTree) (w : Vertex T 2) (j : Bool)

/-! ### Off the junction slice the junction chart IS an old chart -/

theorem jLift_mem_seamSrc {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (hX : jSide j * (q.1.re - jTau j) < 0) :
    q + jLift j ∈ seamSrc (seamDelta T w) seamEps := by
  have hf := jSW_facts T w j hq
  have h1 := abs_lt.mp hf.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases j <;> simp [jLift, jSide, jTau] at hX h1 ⊢ <;> linarith
  · cases j <;> simp [jLift, jSide, jTau] at hX h1 ⊢ <;> linarith
  · have h2 := hf.2.1
    have : (q + jLift j).1.im = q.1.im := by cases j <;> simp [jLift]
    rw [this]; unfold seamEps; linarith
  · have : (q + jLift j).2 = q.2 := by simp [jLift]
    rw [this]; exact hf.2.2.1

/-- On the outside side the junction chart is the ORIGINAL outside-arc seam chart at the lifted parameter. -/
theorem jChart_eq_seamChart (q : jSW T w j) (hX : jSide j * ((q : ℂ × ℂ).1.re - jTau j) < 0) :
    jChart T w j q = seamChart T w ⟨_, jLift_mem_seamSrc T w j q.2 hX⟩ := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · have h0' : 0 ≤ ((q : ℂ × ℂ) + jLift j).1.im := by cases j <;> simpa [jLift] using h0
    rw [jChart_child T w j q h0, seamChart_child T w _ h0']
    congr 2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (congrArg Prod.fst (childCoord_lift (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
        (seamDelta T w) j (q : ℂ × ℂ))).symm
    · exact (congrArg Prod.snd (childCoord_lift (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
        (seamDelta T w) j (q : ℂ × ℂ))).symm
  · have him : (q : ℂ × ℂ).1.im ≤ 0 := (not_le.mp h0).le
    have him' : ((q : ℂ × ℂ) + jLift j).1.im ≤ 0 := by cases j <;> simpa [jLift] using him
    rw [jChart_parent T w j q him, seamChart_parent T w _ him']
    have hpol : jPolarC (jNeg T w) j q = jOut (jNeg T w) j q := by
      unfold jPolarC; rw [jWC_out j hX.le, one_smul, add_sub_cancel]
    have hf := jSW_facts T w j q.2
    have ht : jOutT j q ∈ Ioo (0 : ℝ) 1 := by
      have := abs_lt.mp hf.1
      cases j <;> simp [jOutT, jSide, jTau] at hX this ⊢ <;> constructor <;> linarith
    have hfree := (parent_base_free (T.children 1 w).2 ht
      ((Complex.abs_re_le_norm _).trans_lt (hf.2.2.1.trans (seamDelta_lt_outsideWidth T w))) hf.2.2.2.le).2.2
      (jLab T w j)
    have hdist : portRadius ≤ dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1
        (center (jLab T w j)) := by
      rw [jDist_PP T w j q.2, hpol]
      rw [center_eq, dist_eq_norm] at hfree
      unfold jOut
      simp only
      convert hfree.le using 2
      ring
    rw [cdisk_out _ _ _ hdist]
    have hpc := jDisk_jOut (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j q
    congr 2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1 = _
      rw [hpol, hpc]; rfl
    · change (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).2 = _
      rw [hpol, hpc]; rfl

/-- On the local side, inside the exact-collar cone, the junction chart IS the ORIGINAL crossing chart. -/
theorem jChart_eq_crossChart (D : HalfCollarData T w) (q : jSW T w j) (hq : (q : ℂ × ℂ) ∈ crossSrc D.V (crossEps D))
    (hX : 0 < jSide j * ((q : ℂ × ℂ).1.re - jTau j)) (hc : -(q : ℂ × ℂ).1.im ≤ 2 * (jSide j * ((q : ℂ × ℂ).1.re - jTau j))) :
    jChart T w j q = crossChart D ⟨q, hq⟩ := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [jChart_child T w j q h0, crossChart_child D ⟨q, hq⟩ h0]
    rfl
  · have him : (q : ℂ × ℂ).1.im ≤ 0 := (not_le.mp h0).le
    rw [jChart_parent T w j q him, crossChart_parent D ⟨q, hq⟩ him]
    obtain ⟨hmem, hC⟩ := D.form ⟨_, parent_mem D hq him⟩
    rw [hC]
    have hpol : jPolarC (jNeg T w) j q = jLocal (jNeg T w) j q := by
      unfold jPolarC; rw [jWC_loc j hX hc, zero_smul, add_zero]
    have hpatch : patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j)
        (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)) =
        collarReal (jNeg T w) (((q : ℂ × ℂ).1.re, (q : ℂ × ℂ).2), -(q : ℂ × ℂ).1.im) := by
      rw [hpol, patchCoord_jLocal]; rfl
    have hdist : dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1 (center (jLab T w j)) ≤
        portRadius := by
      have hb := cross_bound hmem
      rw [← hpatch] at hb
      rcases patchCoord_norms_reg (T.sign 1 (T.children 1 w).1) (jLab T w j)
        (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)) with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [← h1]; exact hb.1
      · rw [← h1]; exact hb.2
    rw [cdisk_le _ _ _ hdist]
    simp only [hpatch]


/-! ### Openness helpers -/

theorem jR_lt {q : ℂ × ℂ} (hq : q ∈ jSW T w j) : q.1.im < outerRadius (T.kinkCount 2 w) := by
  have hf := jSW_facts T w j hq
  have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
    unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
  linarith [(abs_lt.mp hf.2.1).2]

theorem jWin {q : ℂ × ℂ} (hq : q ∈ jSW T w j) : |2 * Real.pi * q.1.re - 2 * Real.pi * jTau j| < Real.pi / 2 := by
  have := (jSW_facts T w j hq).1
  rw [show 2 * Real.pi * q.1.re - 2 * Real.pi * jTau j = 2 * Real.pi * (q.1.re - jTau j) by ring,
    abs_mul, abs_of_pos (by positivity)]
  nlinarith [Real.pi_pos]

/-- The child image of an open part of the junction source is open. -/
theorem childCoord_image_eqJ {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) :
    childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) '' W' =
      childDomJ (2 * Real.pi * jTau j) ∩ childInvJ (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
        (seamDelta T w) (2 * Real.pi * jTau j) ⁻¹' W' := by
  have hδ := seamDelta_pos T w
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨childCoord_mem_domJ _ _ _ (jWin T w j (hW hq)) (jR_lt T w j (hW hq)), ?_⟩
    rw [mem_preimage, childInvJ_childCoord _ _ hδ (by linarith [jWin T w j (hW hq), Real.pi_pos]) (jR_lt T w j (hW hq))]
    exact hq
  · rintro ⟨-, hy⟩
    exact ⟨_, hy, childCoord_childInvJ _ _ hδ _ y⟩

theorem isOpen_childCoord_imageJ {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') :
    IsOpen (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) '' W') := by
  rw [childCoord_image_eqJ T w j hW]
  exact (contDiffOn_childInvJ _ _ _ _).continuousOn.isOpen_inter_preimage (isOpen_childDomJ _) hWo

theorem jChildOut_ne_cell {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : 0 ≤ q.1.im)
    (i : Fin (T.kinkCount 2 w)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 2 w i)) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (jChildOut T w j hq him) ≠
      FiniteKinkPlumbing.localInclusion (T.sign 2 w) i p := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell _ i p _ h
  have hf := jSW_facts T w j hq
  have hR : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
    unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
  have hn : ‖(outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re‖ = outerRadius (T.kinkCount 2 w) - q.1.im := by
    rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [(abs_lt.mp hf.2.1).2])]
  have hc := FiniteKinkPorts.norm_center_le (i, b)
  have := norm_sub_norm_le ((outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re) (center (i, b))
  rw [hn, ← dist_eq_norm] at this
  change dist ((outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re) (center (i, b)) = portRadius at hb
  rw [hb] at this
  have hRv : outerRadius (T.kinkCount 2 w) = 4 * ((T.kinkCount 2 w : ℝ) + 1) := rfl
  have hpr : portRadius = 1 / 4 := rfl
  rw [hpr] at this
  linarith [(abs_lt.mp hf.2.1).2]

theorem jChildOut_not_boundary {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : 0 < q.1.im) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (jChildOut T w j hq him.le) ∉ FiniteKinkBoundary.boundarySet _ := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hf := jSW_facts T w j hq
  have hfree := (child_base_mem (T.kinkCount 2 w) him.le (by linarith [(abs_lt.mp hf.2.1).2]) (re := q.1.re)).2 him
  rintro (h | h)
  · exact absurd h (ne_of_lt hfree.1)
  · change ‖eArg q.1.re ^ _ * ((normalRadius / seamDelta T w) • q.2)‖ = normalRadius at h
    rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le] at h
    have : normalRadius / seamDelta T w * ‖q.2‖ < normalRadius / seamDelta T w * seamDelta T w :=
      mul_lt_mul_of_pos_left hf.2.2.1 (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w))
    rw [div_mul_cancel₀ _ (seamDelta_pos T w).ne'] at this
    linarith

/-- Every outside point whose coordinates are child coordinates of the junction source is a `jChildOut` point. -/
theorem jChild_char {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (o : FiniteKinkPorts.Outside (T.kinkCount 2 w))
    (ho : ((o.1 : ℂ), (o.2 : ℂ)) ∈ childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w) '' W') :
    ∃ q, ∃ hq : q ∈ W', ∃ him : 0 ≤ q.1.im, o = jChildOut T w j (hW hq) him := by
  obtain ⟨q, hq, hc⟩ := ho
  have hf := jSW_facts T w j (hW hq)
  have hnorm : ‖(o.1 : ℂ)‖ = outerRadius (T.kinkCount 2 w) - q.1.im := by
    have h1 : (o.1 : ℂ) = (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
        (seamDelta T w) q).1 := (congrArg Prod.fst hc).symm
    rw [h1]
    change ‖(outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re‖ = _
    rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [jR_lt T w j (hW hq)])]
  have him : 0 ≤ q.1.im := by have := mem_closedBall_zero_iff.mp o.1.2.1; linarith
  exact ⟨q, hq, him, Prod.ext (Subtype.ext (congrArg Prod.fst hc).symm) (Subtype.ext (congrArg Prod.snd hc).symm)⟩

theorem jPolar_image_open {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') :
    IsOpen (jParent T w j '' (W' ∩ {q | q.1.im < 0})) := by
  have hsub : W' ∩ {q | q.1.im < 0} ⊆ jPar (seamDelta T w) (jEta T w j) j := fun q hq => ⟨hW hq.1, hq.2⟩
  have hO : IsOpen (jPolar (jNeg T w) j '' (W' ∩ {q | q.1.im < 0})) :=
    isOpenMap_jPolar (jNeg T w) j (jBox T w j).1 hsub
      (hWo.inter (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const))
  have heq : jParent T w j '' (W' ∩ {q | q.1.im < 0}) = jDiskDom (center (jLab T w j)) ∩
      jDiskInv (jNeg T w) (center (jLab T w j)) ⁻¹' (jPolar (jNeg T w) j '' (W' ∩ {q | q.1.im < 0})) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hok := jPolar_OK T w j (hsub hq)
      exact ⟨jDisk_mem_dom _ _ hok, q, hq, (jDiskInv_jDisk _ _ hok).symm⟩
    · rintro ⟨-, q, hq, he⟩
      exact ⟨q, hq, by rw [jParent_eq, he, jDisk_jDiskInv]⟩
  rw [heq]
  exact (contDiffOn_jDiskInv' T w j).continuousOn.isOpen_inter_preimage (isOpen_jDiskDom _) hO


/-! ### Open neighbourhoods of chart values -/

/-- The neighbourhood property needed for openness. -/
def JNhd (W' : Set (ℂ × ℂ)) (q₀ : jSW T w j) : Prop :=
  ∃ N : Set (BlockUnion T), IsOpen N ∧ jChart T w j q₀ ∈ N ∧ N ⊆ jChart T w j '' (Subtype.val ⁻¹' W')

theorem jNhd_child {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') (q₀ : jSW T w j)
    (hq₀ : (q₀ : ℂ × ℂ) ∈ W') (him : 0 < (q₀ : ℂ × ℂ).1.im) : JNhd T w j W' q₀ := by
  set W'' := W' ∩ {q : ℂ × ℂ | 0 < q.1.im} with hW''
  have hW''s : W'' ⊆ jSW T w j := fun q hq => hW hq.1
  have hW''o : IsOpen W'' := hWo.inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst))
  have hcoords : ∀ {n : ℕ}, Continuous fun o : FiniteKinkPorts.Outside n => ((o.1 : ℂ), (o.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  set XB : Set (FiniteKinkPorts.Outside (T.kinkCount 2 w)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w) '' W''} with hXB
  have hXBo : IsOpen XB := hcoords.isOpen_preimage _ (isOpen_childCoord_imageJ T w j hW''s hW''o)
  have hchar : ∀ o ∈ XB, ∃ q, ∃ hq : q ∈ W'', ∃ him : 0 ≤ q.1.im, o = jChildOut T w j (hW''s hq) him :=
    fun o ho => jChild_char T w j hW''s o ho
  set B := FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) '' XB with hB
  have hBo : IsOpen B := isOpen_outside_set _ XB hXBo fun i p o ho => by
    obtain ⟨q, hq, him, rfl⟩ := hchar o ho
    exact jChildOut_ne_cell T w j (hW''s hq) him i p
  have hN := isOpen_seam_blockUnion T w ∅ B isOpen_empty hBo (fun x hx => absurd hx (notMem_empty x)) (by
    rintro y ⟨o, ho, rfl⟩
    obtain ⟨q, hq, him, rfl⟩ := hchar o ho
    exact Or.inl (jChildOut_not_boundary T w j (hW''s hq) hq.2))
  rw [image_empty, empty_union] at hN
  refine ⟨_, hN, ?_, ?_⟩
  · rw [jChart_child T w j q₀ him.le]
    exact ⟨_, ⟨_, ⟨q₀, ⟨hq₀, him⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    obtain ⟨q, hq, him', rfl⟩ := hchar o ho
    exact ⟨⟨q, hW''s hq⟩, hq.1, jChart_child T w j ⟨q, hW''s hq⟩ him'⟩

theorem jNhd_parent {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') (q₀ : jSW T w j)
    (hq₀ : (q₀ : ℂ × ℂ) ∈ W') (him : (q₀ : ℂ × ℂ).1.im < 0) : JNhd T w j W' q₀ := by
  set S' := jParent T w j '' (W' ∩ {q | q.1.im < 0}) with hS'
  have hS'o : IsOpen S' := jPolar_image_open T w j hW hWo
  set A := cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) '' {p : cReg (jLab T w j) | (p : Ambient) ∈ S'} with hA
  have hAo : IsOpen A := isOpen_cdisk_image _ _ hS'o
  have hchar : ∀ p : cReg (jLab T w j), (p : Ambient) ∈ S' →
      ∃ q : jSW T w j, (q : ℂ × ℂ) ∈ W' ∧ ∃ hq : (q : ℂ × ℂ).1.im < 0,
        cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) p =
          cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, jPP_mem T w j q.2 hq.le⟩ := by
    rintro p ⟨q, ⟨hqW, hqi⟩, hpq⟩
    refine ⟨⟨q, hW hqW⟩, hqW, hqi, congrArg _ (Subtype.ext ?_)⟩
    change (p : Ambient) = jDisk _ _ (jPolarC _ _ q)
    rw [← hpq, jPolarC_of_neg _ _ hqi]; rfl
  have hN := isOpen_seam_blockUnion T w A ∅ hAo isOpen_empty (by
    rintro x ⟨p, hp, rfl⟩
    obtain ⟨q, -, hq, he⟩ := hchar p hp
    rw [he]
    exact Or.inl (jPP_interior T w j q hq)) (fun y hy => absurd hy (notMem_empty y))
  rw [image_empty, union_empty] at hN
  refine ⟨_, hN, ?_, ?_⟩
  · rw [jChart_parent T w j q₀ him.le]
    refine ⟨_, ⟨⟨_, jPP_mem T w j q₀.2 him.le⟩, ?_, rfl⟩, rfl⟩
    change jDisk _ _ (jPolarC _ _ (q₀ : ℂ × ℂ)) ∈ S'
    rw [jPolarC_of_neg _ _ him]
    exact ⟨q₀, ⟨hq₀, him⟩, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hqW, hq, he⟩ := hchar p hp
    exact ⟨q, hqW, by rw [jChart_parent T w j q hq.le, he]⟩

theorem jNhd_out {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') (q₀ : jSW T w j)
    (hq₀ : (q₀ : ℂ × ℂ) ∈ W') (hX : jSide j * ((q₀ : ℂ × ℂ).1.re - jTau j) < 0) : JNhd T w j W' q₀ := by
  set V₀ : Set (seamSrc (seamDelta T w) seamEps) :=
    {p | (p : ℂ × ℂ) - jLift j ∈ W' ∧ jSide j * (((p : ℂ × ℂ) - jLift j).1.re - jTau j) < 0} with hV₀
  have hV₀o : IsOpen V₀ := by
    have h1 : Continuous fun p : seamSrc (seamDelta T w) seamEps => (p : ℂ × ℂ) - jLift j :=
      continuous_subtype_val.sub continuous_const
    exact (hWo.preimage h1).inter (isOpen_lt (continuous_const.mul
      ((Complex.continuous_re.comp (continuous_fst.comp h1)).sub continuous_const)) continuous_const)
  refine ⟨seamChart T w '' V₀, (isOpenEmbedding_seamChart T w).isOpenMap _ hV₀o, ?_, ?_⟩
  · refine ⟨⟨_, jLift_mem_seamSrc T w j q₀.2 hX⟩, ⟨by simpa using hq₀, by simpa using hX⟩, ?_⟩
    exact (jChart_eq_seamChart T w j q₀ hX).symm
  · rintro _ ⟨p, ⟨hpW, hpX⟩, rfl⟩
    refine ⟨⟨_, hW hpW⟩, hpW, ?_⟩
    rw [jChart_eq_seamChart T w j ⟨_, hW hpW⟩ hpX]
    congr 1
    exact Subtype.ext (sub_add_cancel _ _)

theorem jNhd_loc {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') (q₀ : jSW T w j)
    (hq₀ : (q₀ : ℂ × ℂ) ∈ W') (him : (q₀ : ℂ × ℂ).1.im = 0) (hX : 0 < jSide j * ((q₀ : ℂ × ℂ).1.re - jTau j)) :
    JNhd T w j W' q₀ := by
  have hf := jSW_facts T w j q₀.2
  have hre : (q₀ : ℂ × ℂ).1.re ∈ Ioo (0 : ℝ) (1 / 2) := by
    have := abs_lt.mp hf.1
    cases j <;> simp [jSide, jTau] at hX this ⊢ <;> constructor <;> linarith
  set c : LCentre T w := ⟨((q₀ : ℂ × ℂ).1.re, (q₀ : ℂ × ℂ).2), hre, hf.2.2.1⟩ with hc
  set D := lcData c with hD
  have hq₀D : (q₀ : ℂ × ℂ) ∈ crossSrc D.V (crossEps D) := by
    refine ⟨lcData_centre c, ?_⟩
    rw [him, abs_zero]; exact crossEps_pos D
  have hXc : Continuous fun p : crossSrc D.V (crossEps D) => jSide j * ((p : ℂ × ℂ).1.re - jTau j) :=
    continuous_const.mul ((Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const)
  set V₀ : Set (crossSrc D.V (crossEps D)) :=
    {p | (p : ℂ × ℂ) ∈ W' ∧ 0 < jSide j * ((p : ℂ × ℂ).1.re - jTau j) ∧
      -(p : ℂ × ℂ).1.im < 2 * (jSide j * ((p : ℂ × ℂ).1.re - jTau j))} with hV₀
  have hV₀o : IsOpen V₀ :=
    (hWo.preimage continuous_subtype_val).inter ((isOpen_lt continuous_const hXc).inter
      (isOpen_lt (Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)).neg
        (continuous_const.mul hXc)))
  refine ⟨crossChart D '' V₀, (isOpenEmbedding_crossChart D).isOpenMap _ hV₀o, ?_, ?_⟩
  · refine ⟨⟨_, hq₀D⟩, ⟨hq₀, hX, by rw [him, neg_zero]; linarith⟩, ?_⟩
    exact (jChart_eq_crossChart T w j D q₀ hq₀D hX (by rw [him]; linarith)).symm
  · rintro _ ⟨p, ⟨hpW, hpX, hpc⟩, rfl⟩
    refine ⟨⟨_, hW hpW⟩, hpW, ?_⟩
    exact jChart_eq_crossChart T w j D ⟨_, hW hpW⟩ p.2 hpX hpc.le


/-- The seam projection of a junction parameter. -/
def seamProj (q : ℂ × ℂ) : ℂ × ℂ := ((q.1.re : ℂ), q.2)

theorem seamProj_mem {q : ℂ × ℂ} (hq : q ∈ jSW T w j) : seamProj q ∈ jParC (seamDelta T w) (jEta T w j) j :=
  ⟨⟨by simpa [seamProj] using hq.1, by simpa [seamProj] using jEta_pos T w j, hq.2.2⟩, by simp [seamProj]⟩

theorem seamProj_of_im {q : ℂ × ℂ} (h : q.1.im = 0) : seamProj q = q := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [seamProj, h]

theorem continuousOn_seamPolar {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) :
    ContinuousOn (fun q => jPolarC (jNeg T w) j (seamProj q)) W' := by
  intro q hq
  have hm := seamProj_mem T w j (hW hq)
  obtain ⟨g1, g2, -, -, -⟩ := (jBox T w j).1 _ hm.1
  have hc := continuousAt_jPolarC (jNeg T w) j g1 g2 hm.2
    ((Complex.abs_re_le_norm _).trans_lt (hm.1.2.2.trans (seamDelta_lt T w)))
  have hp : Continuous seamProj := by unfold seamProj; fun_prop
  exact (hc.comp hp.continuousAt).continuousWithinAt

theorem jDiskInv_rho (negative : Bool) (c : ℂ) (x : Ambient) : (jDiskInv negative c x).1.im = ‖x.2‖ := rfl

theorem jNhd_slice {W' : Set (ℂ × ℂ)} (hW : W' ⊆ jSW T w j) (hWo : IsOpen W') (q₀ : jSW T w j)
    (hq₀ : (q₀ : ℂ × ℂ) ∈ W') (him : (q₀ : ℂ × ℂ).1.im = 0) (hX : (q₀ : ℂ × ℂ).1.re - jTau j = 0) :
    JNhd T w j W' q₀ := by
  set ζ₀ := (q₀ : ℂ × ℂ).2 with hζ₀
  have hq₀e : (q₀ : ℂ × ℂ) = ((jTau j : ℂ), ζ₀) := slice_eq him hX
  have hζ₀δ : ‖ζ₀‖ < seamDelta T w := q₀.2.2.2
  obtain ⟨r, hr, hball⟩ := halfball (jNeg T w) j (seamDelta_lt T w) (jBox T w j) hζ₀δ hWo (hq₀e ▸ hq₀) hW
  set y₀ := jPolarC (jNeg T w) j ((jTau j : ℂ), ζ₀) with hy₀
  set c := center (jLab T w j) with hc
  set Hpol : Set (ℂ × ℂ) := {y | ‖y - y₀‖ < r ∧ jPolarOK (jNeg T w) y} with hHpol
  have hHo : IsOpen Hpol := (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (isOpen_jPolarOK (jNeg T w))
  set S' := jDiskDom c ∩ jDiskInv (jNeg T w) c ⁻¹' Hpol with hS'
  have hS'o : IsOpen S' := (contDiffOn_jDiskInv' T w j).continuousOn.isOpen_inter_preimage (isOpen_jDiskDom _) hHo
  set A := cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) '' {p : cReg (jLab T w j) | (p : Ambient) ∈ S'} with hA
  have hAo : IsOpen A := isOpen_cdisk_image _ _ hS'o
  -- the child part
  set V' := W' ∩ (fun q => jPolarC (jNeg T w) j (seamProj q)) ⁻¹' ball y₀ r with hV'
  have hV'o : IsOpen V' := (continuousOn_seamPolar T w j hW).isOpen_inter_preimage hWo isOpen_ball
  have hV's : V' ⊆ jSW T w j := fun q hq => hW hq.1
  have hcoords : ∀ {n : ℕ}, Continuous fun o : FiniteKinkPorts.Outside n => ((o.1 : ℂ), (o.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  set XB : Set (FiniteKinkPorts.Outside (T.kinkCount 2 w)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w) '' V'} with hXB
  have hXBo : IsOpen XB := hcoords.isOpen_preimage _ (isOpen_childCoord_imageJ T w j hV's hV'o)
  have hchar : ∀ o ∈ XB, ∃ q, ∃ hq : q ∈ V', ∃ him : 0 ≤ q.1.im, o = jChildOut T w j (hV's hq) him :=
    fun o ho => jChild_char T w j hV's o ho
  set B := FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) '' XB with hB
  have hBo : IsOpen B := isOpen_outside_set _ XB hXBo fun i p o ho => by
    obtain ⟨q, hq, him, rfl⟩ := hchar o ho
    exact jChildOut_ne_cell T w j (hV's hq) him i p
  -- every point of the parent part is a parent value
  have hApt : ∀ p : cReg (jLab T w j), (p : Ambient) ∈ S' → ∃ q : jSW T w j, (q : ℂ × ℂ) ∈ W' ∧
      ∃ hq : (q : ℂ × ℂ).1.im ≤ 0, jPolarC (jNeg T w) j q = jDiskInv (jNeg T w) c p ∧
        cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) p =
          cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, jPP_mem T w j q.2 hq⟩ := by
    intro p hp
    have hρ : (jDiskInv (jNeg T w) c p).1.im ≤ normalRadius := by rw [jDiskInv_rho]; exact p.2.2.2
    obtain ⟨q, hqW, hqi, hqe⟩ := hball _ hp.2.1 hρ
    refine ⟨⟨q, hW hqW⟩, hqW, hqi, hqe, congrArg _ (Subtype.ext ?_)⟩
    change (p : Ambient) = jDisk _ _ (jPolarC _ _ q)
    rw [hqe, jDisk_jDiskInv]
  have hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B := by
    rintro x ⟨p, hp, rfl⟩
    by_cases hbd : cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) p ∈ FiniteKinkBoundary.boundarySet _
    · right
      have hnot : ¬ ‖(p : Ambient).2‖ < normalRadius := fun h =>
        ((cdisk_interior_iff _ _ p).mpr h) hbd
      obtain ⟨q, hqW, hqi, hqe, hpe⟩ := hApt p hp
      have hρq : (jPolarC (jNeg T w) j q).1.im = normalRadius := by
        rw [hqe, jDiskInv_rho]; exact le_antisymm p.2.2.2 (not_lt.mp hnot)
      have hq0 : (q : ℂ × ℂ).1.im = 0 := by
        rcases hqi.lt_or_eq with h | h
        · exact absurd hρq (jPolarC_rho_lt (jNeg T w) j (jBox T w j) q.2 h).ne
        · exact h
      refine ⟨jPoint T w j q q.2, by rw [hpe, eam_jPoint T w j q.2 hq0], ?_⟩
      rw [cm_jPoint T w j q.2 hq0]
      refine ⟨_, ⟨q, ⟨hqW, ?_⟩, rfl⟩, rfl⟩
      change jPolarC (jNeg T w) j (seamProj q) ∈ ball y₀ r
      rw [seamProj_of_im hq0, hqe, mem_ball, dist_eq_norm]
      exact hp.2.1
    · exact Or.inl hbd
  have hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A := by
    rintro y ⟨o, ho, rfl⟩
    obtain ⟨q, hq, hqi, rfl⟩ := hchar o ho
    rcases hqi.lt_or_eq with hlt | heq
    · exact Or.inl (jChildOut_not_boundary T w j (hV's hq) hlt)
    · right
      refine ⟨jPoint T w j q (hV's hq), (cm_jPoint T w j (hV's hq) heq.symm).symm, ?_⟩
      rw [eam_jPoint T w j (hV's hq) heq.symm]
      refine ⟨_, ⟨jDisk_mem_dom _ _ (jPolarC_OK (jNeg T w) j (jBox T w j) (hV's hq)), ?_⟩, rfl⟩
      rw [mem_preimage, jDiskInv_jDisk _ _ (jPolarC_OK (jNeg T w) j (jBox T w j) (hV's hq))]
      refine ⟨?_, jPolarC_OK (jNeg T w) j (jBox T w j) (hV's hq)⟩
      have h2 := hq.2
      simp only [mem_preimage, mem_ball, dist_eq_norm] at h2
      rwa [seamProj_of_im heq.symm] at h2
  have hN := isOpen_seam_blockUnion T w A B hAo hBo hAb hBb
  refine ⟨_, hN, ?_, ?_⟩
  · right
    rw [jChart_child T w j q₀ him.ge]
    refine ⟨_, ⟨_, ⟨q₀, ⟨hq₀, ?_⟩, rfl⟩, rfl⟩, rfl⟩
    change jPolarC (jNeg T w) j (seamProj q₀) ∈ ball y₀ r
    rw [seamProj_of_im him, hq₀e]
    exact mem_ball_self hr
  · rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨o, ho, rfl⟩, rfl⟩)
    · obtain ⟨q, hqW, hqi, -, hpe⟩ := hApt p hp
      exact ⟨q, hqW, by rw [jChart_parent T w j q hqi, hpe]⟩
    · obtain ⟨q, hq, hqi, rfl⟩ := hchar o ho
      exact ⟨⟨q, hV's hq⟩, hq.1, jChart_child T w j ⟨q, hV's hq⟩ hqi⟩


/-! ### The open embedding -/

theorem isOpenMap_jChart : IsOpenMap (jChart T w j) := by
  intro U hU
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
  set W' := U' ∩ jSW T w j with hW'
  have hWs : W' ⊆ jSW T w j := inter_subset_right
  have hWo : IsOpen W' := hU'.inter (isOpen_jSrc _ _ j)
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨q₀, hq₀, rfl⟩
  have hq₀W : (q₀ : ℂ × ℂ) ∈ W' := ⟨hq₀, q₀.2⟩
  have hnhd : JNhd T w j W' q₀ := by
    rcases lt_trichotomy (q₀ : ℂ × ℂ).1.im 0 with h | h | h
    · exact jNhd_parent T w j hWs hWo q₀ hq₀W h
    · rcases lt_trichotomy (jSide j * ((q₀ : ℂ × ℂ).1.re - jTau j)) 0 with hX | hX | hX
      · exact jNhd_out T w j hWs hWo q₀ hq₀W hX
      · have hX0 : (q₀ : ℂ × ℂ).1.re - jTau j = 0 := by
          have hs := jSide_sq j
          have : jSide j * (jSide j * ((q₀ : ℂ × ℂ).1.re - jTau j)) = 0 := by rw [hX, mul_zero]
          rwa [← mul_assoc, hs, one_mul] at this
        exact jNhd_slice T w j hWs hWo q₀ hq₀W h hX0
      · exact jNhd_loc T w j hWs hWo q₀ hq₀W h hX
    · exact jNhd_child T w j hWs hWo q₀ hq₀W h
  obtain ⟨N, hNo, hN₀, hNsub⟩ := hnhd
  exact ⟨N, hNsub.trans (image_mono fun q hq => hq.1), hNo, hN₀⟩

/-- **The junction chart is an open embedding into the ORIGINAL quotient.** -/
theorem isOpenEmbedding_jChart : IsOpenEmbedding (jChart T w j) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_jChart T w j) (injective_jChart T w j)
    (isOpenMap_jChart T w j)

end chart

end Poincare4D.ThreeStageSmoothAtlas
