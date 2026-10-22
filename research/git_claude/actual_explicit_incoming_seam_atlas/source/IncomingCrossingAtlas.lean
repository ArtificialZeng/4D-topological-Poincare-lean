import IncomingCrossing

/-!
# CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS: overlaps of the depth-0↔1 crossing charts

These are the ORIGINAL crossing-chart overlap lemmas of `LocalArcCrossingAtlas.lean`, with depth indices lowered: the
negative half (`negImage`, `crossChart_local`), the root-block separation, and the overlaps with root CP3 charts
(`par_cross`), child CP3 charts of `w` (`childcp3_cross`), the depth-0↔1 outside-arc seam chart
(`seam_cross_empty`), and other crossing charts of `w` (`cross_cross_same`, the IDENTITY). Generic lemmas
(`blockMap_eq_local`, `patchCoordInv`, `localSource_norms`, ...) are the old ones. Only the depth-0 family of
`IncomingAtlas` uses these; no integrated old family is copied.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas.Incoming

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock region)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth)

/-! ### The negative half of one crossing chart -/

section dfacts

variable {T : LevelTree} {w : Vertex T 1} (D : HalfCollarData T w)

theorem neg_param_mem {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : q.1.im < 0) :
    ((q.1.re, q.2), -q.1.im) ∈ D.V ×ˢ Ioo (0 : ℝ) D.ε :=
  ⟨hq.1, by linarith, (parent_mem D hq h.le).2.2⟩

theorem crossParentInv_crossParent {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : q.1.im ≤ 0) :
    crossParentInv (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) D.c₁ D.c₂
      (crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) q) = q := by
  rw [crossParentInv_eq, crossParent_eq, D.left _ (parent_mem D hq h), toQ_parent]

/-- The open negative-half image of the parent coordinates. -/
def negImage : Set Ambient :=
  crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) '' (crossSrc D.V (crossEps D) ∩ {q | q.1.im < 0})

theorem negImage_eq : negImage D =
    collarReal (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) '' (D.V ×ˢ Ioo (0 : ℝ) D.ε) ∩
      crossParentInv (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) D.c₁ D.c₂ ⁻¹'
        (crossSrc D.V (crossEps D) ∩ {q | q.1.im < 0}) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨_, neg_param_mem D hq.1 hq.2, rfl⟩, by rw [mem_preimage, crossParentInv_crossParent D hq.1 hq.2.out.le]; exact hq⟩
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    refine ⟨_, hq, ?_⟩
    rw [crossParentInv_eq, D.left p ⟨hp.1, hp.2.1.le, hp.2.2⟩, crossParent_eq]
    exact congrArg _ (Prod.ext rfl (neg_neg _))

theorem isOpen_negImage : IsOpen (negImage D) := by
  rw [negImage_eq]
  exact (continuous_toQ.comp_continuousOn (D.cont.mono (image_mono (prod_mono subset_rfl Ioo_subset_Ico_self)))).isOpen_inter_preimage
    D.openJ ((isOpen_crossSrc D.hV _).inter (isOpen_lt contDiff_im_fst.continuous continuous_const))

theorem contDiffOn_crossParentInvD : ContDiffOn ℝ ∞ (crossParentInv (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) D.c₁ D.c₂)
    (negImage D) := by
  refine (contDiff_toQ.comp_contDiffOn D.smoothG).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, neg_param_mem D hq.1 hq.2, rfl⟩

/-- A strictly negative crossing point is the ORIGINAL patch point of `crossParent`, in the open cross. -/
theorem crossChart_local (q : crossSrc D.V (crossEps D)) (h : (q : ℂ × ℂ).1.im < 0) :
    ∃ hx : crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) q ∈ GlobalPlumbingInteriorCharts.localSource,
      crossChart D q = blockIn T 0 (T.children 0 w).1
        (FiniteKinkPlumbing.localInclusion (T.sign 0 (T.children 0 w).1) (T.children 0 w).2
          ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 0 (T.children 0 w).1 (T.children 0 w).2)
            (by norm_num : normalRadius ≤ portRadius)).symm
              ⟨_, GlobalPlumbingInteriorCharts.localSource_subset_closedCross hx⟩)) := by
  obtain ⟨-, hx, hC⟩ := D.pos ⟨_, parent_mem D q.2 h.le⟩ (show 0 < -(q : ℂ × ℂ).1.im by linarith)
  exact ⟨hx, (crossChart_parent D q h.le).trans (congrArg (blockIn T 0 _) hC)⟩

end dfacts

/-! ### Separation of patch points -/

section separation

variable (T : LevelTree)

theorem blockIn_one_vertex {u u' : Vertex T 0} {x : FiniteKinkPlumbing.Space (T.sign 0 u)}
    {x' : FiniteKinkPlumbing.Space (T.sign 0 u')} (h : blockIn T 0 u x = blockIn T 0 u' x') : u = u' := by
  by_contra hne
  have h2 := (blockIn_eq_iff T u u' x x').mp h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 0 hne)
    (nodeBlock_mem_region T 0 u x) (by rw [h2]; exact nodeBlock_mem_region T 0 u' x')

/-- A depth-1 outside point is never a non-port patch point. -/
theorem outside_ne_local {u u' : Vertex T 0} (o : FiniteKinkPorts.Outside (T.kinkCount 0 u))
    (k : Fin (T.kinkCount 0 u')) (x : Ambient) (hx : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (h1 : ‖x.1‖ < portRadius) (h2 : ‖x.2‖ < portRadius) :
    blockIn T 0 u (FiniteKinkPlumbing.outsideInclusion (T.sign 0 u) o) ≠
      blockIn T 0 u' (FiniteKinkPlumbing.localInclusion (T.sign 0 u') k
        ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 0 u' k) (by norm_num : normalRadius ≤ portRadius)).symm
          ⟨x, hx⟩)) := by
  intro h
  have hu := blockIn_one_vertex T h
  subst hu
  have h' := (DistinguishedTorus.isEmbedding_blockIn T 0 u).injective h
  refine cell_ne_lower (T.sign 0 u) k _ ?_ ?_ o h'.symm
  · rw [realization_symm]; exact h1
  · rw [realization_symm]; exact h2

/-- Patch points of two depth-2 attaching generators agree only for the same generator. -/
theorem sigma_eq_of_local (c c' : Σ u : Vertex T 0, Fin (T.kinkCount 0 u))
    (P : GlobalSelfPlumbing.LocalPatch (T.sign 0 c.1 c.2)) (P' : GlobalSelfPlumbing.LocalPatch (T.sign 0 c'.1 c'.2))
    (h : blockIn T 0 c.1 (FiniteKinkPlumbing.localInclusion (T.sign 0 c.1) c.2 P) =
      blockIn T 0 c'.1 (FiniteKinkPlumbing.localInclusion (T.sign 0 c'.1) c'.2 P')) : c = c' := by
  obtain ⟨u, k⟩ := c
  obtain ⟨u', k'⟩ := c'
  have hu := blockIn_one_vertex T h
  subst hu
  have h1 := (DistinguishedTorus.isEmbedding_blockIn T 0 u).injective h
  obtain ⟨hk, -⟩ := localInclusion_eq _ _ _ h1
  subst hk
  rfl

end separation

/-! ### CP3 disk charts in patch coordinates -/

section disk

variable {n : ℕ}

end disk

/-! ### Overlaps of a crossing chart with every other chart -/

/-- Distinct depth-one blocks never meet. -/
theorem child_ne_child (T : LevelTree) {w w' : Vertex T 1} (hww : w ≠ w') (y : FiniteKinkPlumbing.Space (T.sign 1 w))
    (y' : FiniteKinkPlumbing.Space (T.sign 1 w')) : blockIn T 1 w y ≠ blockIn T 1 w' y' := by
  intro h
  have h2 := (blockIn_eq_iff T w w' y y').mp h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hww)
    (nodeBlock_mem_region T 1 w y) (by rw [h2]; exact nodeBlock_mem_region T 1 w' y')

section overlaps

variable {T : LevelTree}

variable {w : Vertex T 1} (D : HalfCollarData T w)

theorem childCoord_mem_outsideSource (q : crossSrc D.V (crossEps D)) (h : 0 < (q : ℂ × ℂ).1.im) :
    childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q ∈
      FiniteNormalGerms.outsideSource (T.kinkCount 1 w) := by
  have hf := cross_facts D q.2
  have hδ := seamDelta_pos T w
  refine ⟨(child_base_mem (T.kinkCount 1 w) h.le (abs_lt.mp hf.2.2.1).2 (re := (q : ℂ × ℂ).1.re)).2 h, ?_⟩
  change ‖eArg (q : ℂ × ℂ).1.re ^ _ * ((normalRadius / seamDelta T w) • (q : ℂ × ℂ).2)‖ < normalRadius
  rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
    Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]
  have : normalRadius / seamDelta T w * ‖(q : ℂ × ℂ).2‖ < normalRadius / seamDelta T w * seamDelta T w :=
    mul_lt_mul_of_pos_left hf.2.1 (div_pos (by norm_num [normalRadius]) hδ)
  rwa [div_mul_cancel₀ _ hδ.ne'] at this

/-- Parent CP3 chart and crossing chart: only through a disk chart, in patch coordinates, on the negative half. -/
theorem par_cross {u : Vertex T 0} (hu : (T.children 0 w).1 = u) {i : Option (Label (T.kinkCount 0 u))}
    (p : blockSrc i) (q : crossSrc D.V (crossEps D))
    (h : blockIn T 0 u (blockMap (T.sign 0 u) i p).val = crossChart D q) :
    (q : ℂ × ℂ).1.im < 0 ∧ ∃ a : Label (T.kinkCount 0 u), i = some a ∧
      patchCoord (T.sign 0 u) a p = crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) q := by
  subst hu
  by_cases him : (q : ℂ × ℂ).1.im < 0
  · obtain ⟨hx, hC⟩ := crossChart_local D q him
    rw [hC] at h
    have h' := (DistinguishedTorus.isEmbedding_blockIn T 0 _).injective h
    obtain ⟨n1, n2⟩ := localSource_norms hx
    exact ⟨him, blockMap_eq_local _ i p _ _ _ n1 n2 h'⟩
  · rw [crossChart_child D q (not_lt.mp him)] at h
    exact absurd h.symm (child_ne_parent T w rfl _ _ (blockMap _ i p).2)

/-- Child CP3 chart of the same child and crossing chart: only on the positive half, at `childCoord`. -/
theorem childcp3_cross {b : Option (Label (T.kinkCount 1 w))} (p : blockSrc b) (q : crossSrc D.V (crossEps D))
    (h : blockIn T 1 w (blockMap (T.sign 1 w) b p).val = crossChart D q) :
    0 < (q : ℂ × ℂ).1.im ∧ (p : Ambient) =
      childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · rw [crossChart_parent D q hlt.le] at h
    exact absurd h (child_ne_parent T w rfl _ _ (parent_interior D q.2 hlt))
  · rw [crossChart_child D q heq.ge, ← cm_seamA D q.2 heq] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h
    exact absurd (h1 ▸ (blockMap _ b p).2) (fun hi => hi (TorusNeighborhood.correctedMark_mem_boundary _ _))
  · rw [crossChart_child D q hgt.le] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h
    exact ⟨hgt, blockMap_eq_outsideChart _ b p ⟨_, childCoord_mem_outsideSource D q hgt⟩ h1⟩

/-- Outside-arc seam charts and local-arc crossing charts never meet. -/
theorem seam_cross_empty {w' : Vertex T 1} (hpar : (T.children 0 w').1 = (T.children 0 w).1)
    (q' : seamSrc (seamDelta T w') seamEps) (q : crossSrc D.V (crossEps D)) (h : seamChart T w' q' = crossChart D q) :
    False := by
  by_cases him' : (q' : ℂ × ℂ).1.im < 0 <;> by_cases him : (q : ℂ × ℂ).1.im < 0
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w' q' him'
    obtain ⟨hx, hC⟩ := crossChart_local D q him
    rw [hv, hC] at h
    obtain ⟨n1, n2⟩ := localSource_norms hx
    exact outside_ne_local T (FiniteNormalGerms.outsideLift ⟨_, h'⟩) _ _ _ n1 n2 h
  · rw [seamChart_parent T w' q' him'.le, crossChart_child D q (not_lt.mp him)] at h
    exact child_ne_parent T w hpar.symm _ _ (parentOut_not_boundary T w' q'.2 him') h.symm
  · rw [seamChart_child T w' q' (not_lt.mp him'), crossChart_parent D q him.le] at h
    exact child_ne_parent T w' hpar _ _ (parent_interior D q.2 him) h
  · rw [seamChart_child T w' q' (not_lt.mp him'), crossChart_child D q (not_lt.mp him)] at h
    by_cases hww : w' = w
    · subst hww
      have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w').injective h
      have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1
      have hc := congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 1 w') => (o.1 : ℂ).im) h2
      have hR := outerRadius_gt (T.kinkCount 1 w')
      have hf := cross_facts D q.2
      have hf' := seamSrc_facts (seamDelta_lt T w') q'.2
      have hneg := childCoord_im_neg (T.kinkCount 1 w') (FiniteCorrectedOuterMark.correction (T.sign 1 w'))
        (seamDelta T w') (q := q') hf'.2.1 (by linarith [(abs_lt.mp hf'.2.2.1).2])
      have hpos := childCoord_im_pos (T.kinkCount 1 w') (FiniteCorrectedOuterMark.correction (T.sign 1 w'))
        (seamDelta T w') (q := q) hf.1 (by linarith [(abs_lt.mp hf.2.2.1).2])
      change (childCoord (T.kinkCount 1 w') (FiniteCorrectedOuterMark.correction (T.sign 1 w')) (seamDelta T w') q').1.im =
        (childCoord (T.kinkCount 1 w') (FiniteCorrectedOuterMark.correction (T.sign 1 w')) (seamDelta T w') q).1.im at hc
      linarith
    · exact child_ne_child T hww _ _ h

/-- Two crossing charts of the SAME child: the transition is the identity (exact `τ`, `ζ`, depth). -/
theorem cross_cross_same (D' : HalfCollarData T w) (q : crossSrc D.V (crossEps D)) (q' : crossSrc D'.V (crossEps D'))
    (h : crossChart D q = crossChart D' q') : (q : ℂ × ℂ) = q' := by
  have hδ := seamDelta_pos T w
  have hδ16 := seamDelta_lt T w
  have hf := cross_facts D q.2
  have hf' := cross_facts D' q'.2
  have hR := outerRadius_gt (T.kinkCount 1 w)
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im <;> by_cases him' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [crossChart_child D q him, crossChart_child D' q' him'] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h
    have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1
    have hc : childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q =
        childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q' :=
      Prod.ext (congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 1 w) => (o.1 : ℂ)) h2)
        (congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 1 w) => (o.2 : ℂ)) h2)
    rw [← childInvL_childCoord _ _ hδ hf.1 (by linarith [(abs_lt.mp hf.2.2.1).2]), hc,
      childInvL_childCoord _ _ hδ hf'.1 (by linarith [(abs_lt.mp hf'.2.2.1).2])]
  · rw [crossChart_child D q him, crossChart_parent D' q' (not_le.mp him').le] at h
    exact absurd h (child_ne_parent T w rfl _ _ (parent_interior D' q'.2 (not_le.mp him')))
  · rw [crossChart_parent D q (not_le.mp him).le, crossChart_child D' q' him'] at h
    exact absurd h.symm (child_ne_parent T w rfl _ _ (parent_interior D q.2 (not_le.mp him)))
  · have hlt := not_le.mp him
    have hlt' := not_le.mp him'
    obtain ⟨hx, hC⟩ := crossChart_local D q hlt
    obtain ⟨hx', hC'⟩ := crossChart_local D' q' hlt'
    rw [hC, hC'] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 0 _).injective h
    have h2 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ _).injective h1
    have h3 := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph _ _).symm.injective h2)
    have hn : ∀ {z : ℂ}, ‖z‖ < seamDelta T w → |z.re| < 1 / 16 ∧ |z.im| < 1 / 16 := fun hz =>
      ⟨(Complex.abs_re_le_norm _).trans_lt (hz.trans hδ16), (Complex.abs_im_le_norm _).trans_lt (hz.trans hδ16)⟩
    have hp := localArcCollarInj_holds (T.sign 0 (T.children 0 w).1 (T.children 0 w).2)
      (((q : ℂ × ℂ).1.re, (q : ℂ × ℂ).2), -(q : ℂ × ℂ).1.im) (((q' : ℂ × ℂ).1.re, (q' : ℂ × ℂ).2), -(q' : ℂ × ℂ).1.im)
      hf.1 hf'.1 (hn hf.2.1).1 (hn hf.2.1).2 (hn hf'.2.1).1 (hn hf'.2.1).2 (by linarith) (by linarith [(abs_lt.mp hf.2.2.1).1])
      (by linarith) (by linarith [(abs_lt.mp hf'.2.2.1).1]) h3
    rw [← toQ_parent (q : ℂ × ℂ), ← toQ_parent (q' : ℂ × ℂ), hp]

end overlaps

/-! ### The integrated chart family -/

/-- Local-arc centres of a child. -/
abbrev LCentre (T : LevelTree) (w : Vertex T 1) := {c : ℝ × ℂ // c.1 ∈ Ioo (0 : ℝ) (1 / 2) ∧ ‖c.2‖ < seamDelta T w}

/-- The half-collar data chosen at a centre (from the proved half-collar). -/
def lcData {T : LevelTree} {w : Vertex T 1} (c : LCentre T w) : HalfCollarData T w :=
  (halfCollarData_exists T w c.1.1 c.1.2 c.2.1 c.2.2).choose

theorem lcData_centre {T : LevelTree} {w : Vertex T 1} (c : LCentre T w) : (c.1.1, c.1.2) ∈ (lcData c).V :=
  (halfCollarData_exists T w c.1.1 c.1.2 c.2.1 c.2.2).choose_spec

theorem centre_mem {T : LevelTree} {w : Vertex T 1} (c : LCentre T w) :
    ((c.1.1 : ℂ), c.1.2) ∈ crossSrc (lcData c).V (crossEps (lcData c)) :=
  ⟨lcData_centre c, by rw [Complex.ofReal_im, abs_zero]; exact crossEps_pos _⟩

end Poincare4D.ThreeStageSmoothAtlas.Incoming
