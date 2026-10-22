import LocalArcCrossingInj

/-!
# CL-ACTUAL-LOCAL-ARC-CROSSING-CHART, checkpoint 2: compatibility and one integrated atlas

`localArcAtlas_holds : localArcAtlasTarget`.

**Charts (`lasFamily`).**
- The outside-seam family `osFamily`: parent CP3 charts off the spine, child CP3 charts, outside-arc seam charts.
- For every child `w` of `v` and every local-arc centre `c`, the crossing chart `crossChart (lcData c)`. Its data
  are chosen from the proved half-collar (`halfCollarData_exists`).

The footprint `lasSet` is the outside-seam footprint together with all crossing ranges. It is open and contains
every corrected seam point over the open local arc (`localArcSeamSet_sub`).

**Transitions on the actual overlaps.** They are built pointwise (`transL_of_pointwise`).
- Old–old: the proved `osFamily` transitions.
- Parent CP3 and crossing (`par_cross`): they meet only on the negative half, and only through a disk chart of the
  same kink. There the CP3 patch coordinates are `crossParent` (`blockMap_eq_local`). The transitions are
  `crossParentInv ∘ patchCoord`, smooth on the open negative image, and `patchCoordInv ∘ crossParent`. The
  outside chart never meets, since a non-port patch point is never an outside point.
- Child CP3 and crossing (`childcp3_cross`): they meet only on the positive half of the same child, at
  `childCoord`. The seam point is a boundary corrected mark, so it is absent from interior charts. The transitions
  are `childInvL` and `childCoord`. Siblings are disjoint.
- Outside-arc seam chart and crossing (`seam_cross_empty`): disjoint.
  - Child bases have imaginary parts of opposite signs (`childCoord_im_pos/neg`).
  - Child points are never non-boundary parent points.
  - Outside parent points are never non-port patch points.
- Crossing and crossing:
  - same child: the IDENTITY, with exact `τ`, `ζ` and depth (`cross_cross_same`). The child side goes through
    `childInvL`; the parent side through the global injectivity `localArcCollarInj_holds`.
  - siblings: disjoint (`cross_cross_ne`). Parent sides would force equal generators (`sigma_eq_of_local`).

**Marked chart (`lasMarkedChart`).** The CP4 marking is placed in the same parent disk chart, with value literally
`innerOpenPoint T v j (annulusMark p)`.

The path junctions `τ = 1/2` and `τ = 0 ≡ 1` are NOT covered; `seamAtlasTarget` is not claimed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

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

variable {T : LevelTree} {w : Vertex T 2} (D : HalfCollarData T w)

theorem neg_param_mem {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : q.1.im < 0) :
    ((q.1.re, q.2), -q.1.im) ∈ D.V ×ˢ Ioo (0 : ℝ) D.ε :=
  ⟨hq.1, by linarith, (parent_mem D hq h.le).2.2⟩

theorem crossParentInv_crossParent {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : q.1.im ≤ 0) :
    crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) D.c₁ D.c₂
      (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q) = q := by
  rw [crossParentInv_eq, crossParent_eq, D.left _ (parent_mem D hq h), toQ_parent]

/-- The open negative-half image of the parent coordinates. -/
def negImage : Set Ambient :=
  crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (crossSrc D.V (crossEps D) ∩ {q | q.1.im < 0})

theorem negImage_eq : negImage D =
    collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (D.V ×ˢ Ioo (0 : ℝ) D.ε) ∩
      crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) D.c₁ D.c₂ ⁻¹'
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

theorem contDiffOn_crossParentInvD : ContDiffOn ℝ ∞ (crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) D.c₁ D.c₂)
    (negImage D) := by
  refine (contDiff_toQ.comp_contDiffOn D.smoothG).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, neg_param_mem D hq.1 hq.2, rfl⟩

theorem cda_crossParent (negative : Bool) {q : ℂ × ℂ} (h : q.1.im ≠ 0) : ContDiffAt ℝ ∞ (crossParent negative) q := by
  have hm : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((q.1.re, q.2), -q.1.im)) q :=
    ((contDiff_re_fst.prodMk contDiff_snd).prodMk contDiff_im_fst.neg).contDiffAt
  exact (cda_collarReal negative (p := ((q.1.re, q.2), -q.1.im)) (neg_ne_zero.mpr h)).comp q hm

/-- A strictly negative crossing point is the ORIGINAL patch point of `crossParent`, in the open cross. -/
theorem crossChart_local (q : crossSrc D.V (crossEps D)) (h : (q : ℂ × ℂ).1.im < 0) :
    ∃ hx : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q ∈ GlobalPlumbingInteriorCharts.localSource,
      crossChart D q = blockIn T 1 (T.children 1 w).1
        (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
          ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
            (by norm_num : normalRadius ≤ portRadius)).symm
              ⟨_, GlobalPlumbingInteriorCharts.localSource_subset_closedCross hx⟩)) := by
  obtain ⟨-, hx, hC⟩ := D.pos ⟨_, parent_mem D q.2 h.le⟩ (show 0 < -(q : ℂ × ℂ).1.im by linarith)
  exact ⟨hx, (crossChart_parent D q h.le).trans (congrArg (blockIn T 1 _) hC)⟩

end dfacts

theorem localSource_norms {x : Ambient} (hx : x ∈ GlobalPlumbingInteriorCharts.localSource) :
    ‖x.1‖ < portRadius ∧ ‖x.2‖ < portRadius := by
  have hnp : normalRadius < portRadius := by norm_num [normalRadius, portRadius]
  rcases hx with h | h
  · exact ⟨h.1, h.2.trans hnp⟩
  · exact ⟨h.1.trans hnp, h.2⟩

/-! ### Separation of patch points -/

section separation

variable (T : LevelTree)

theorem localInclusion_eq {n : ℕ} (sign : Fin n → Bool) {k k' : Fin n} (P : GlobalSelfPlumbing.LocalPatch (sign k))
    (P' : GlobalSelfPlumbing.LocalPatch (sign k'))
    (h : FiniteKinkPlumbing.localInclusion sign k P = FiniteKinkPlumbing.localInclusion sign k' P') :
    k = k' ∧ HEq P P' := by
  have := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
  exact ⟨congrArg Sigma.fst this, (Sigma.mk.inj this).2⟩

theorem blockIn_one_vertex {u u' : Vertex T 1} {x : FiniteKinkPlumbing.Space (T.sign 1 u)}
    {x' : FiniteKinkPlumbing.Space (T.sign 1 u')} (h : blockIn T 1 u x = blockIn T 1 u' x') : u = u' := by
  by_contra hne
  have h2 := (blockIn_eq_iff T u u' x x').mp h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hne)
    (nodeBlock_mem_region T 1 u x) (by rw [h2]; exact nodeBlock_mem_region T 1 u' x')

/-- A depth-1 outside point is never a non-port patch point. -/
theorem outside_ne_local {u u' : Vertex T 1} (o : FiniteKinkPorts.Outside (T.kinkCount 1 u))
    (k : Fin (T.kinkCount 1 u')) (x : Ambient) (hx : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (h1 : ‖x.1‖ < portRadius) (h2 : ‖x.2‖ < portRadius) :
    blockIn T 1 u (FiniteKinkPlumbing.outsideInclusion (T.sign 1 u) o) ≠
      blockIn T 1 u' (FiniteKinkPlumbing.localInclusion (T.sign 1 u') k
        ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 u' k) (by norm_num : normalRadius ≤ portRadius)).symm
          ⟨x, hx⟩)) := by
  intro h
  have hu := blockIn_one_vertex T h
  subst hu
  have h' := (DistinguishedTorus.isEmbedding_blockIn T 1 u).injective h
  refine cell_ne_lower (T.sign 1 u) k _ ?_ ?_ o h'.symm
  · rw [realization_symm]; exact h1
  · rw [realization_symm]; exact h2

/-- Patch points of two depth-2 attaching generators agree only for the same generator. -/
theorem sigma_eq_of_local (c c' : Σ u : Vertex T 1, Fin (T.kinkCount 1 u))
    (P : GlobalSelfPlumbing.LocalPatch (T.sign 1 c.1 c.2)) (P' : GlobalSelfPlumbing.LocalPatch (T.sign 1 c'.1 c'.2))
    (h : blockIn T 1 c.1 (FiniteKinkPlumbing.localInclusion (T.sign 1 c.1) c.2 P) =
      blockIn T 1 c'.1 (FiniteKinkPlumbing.localInclusion (T.sign 1 c'.1) c'.2 P')) : c = c' := by
  obtain ⟨u, k⟩ := c
  obtain ⟨u', k'⟩ := c'
  have hu := blockIn_one_vertex T h
  subst hu
  have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 u).injective h
  obtain ⟨hk, -⟩ := localInclusion_eq _ _ _ h1
  subst hk
  rfl

end separation

/-! ### CP3 disk charts in patch coordinates -/

section disk

variable {n : ℕ}

/-- The affine inverse of the disk-chart patch coordinates. -/
def patchCoordInv (sign : Fin n → Bool) (a : Label n) (x : Ambient) : Ambient := portMap sign a x + (center a, 0)

theorem patchCoordInv_patchCoord (sign : Fin n → Bool) (a : Label n) (p : Ambient) :
    patchCoordInv sign a (patchCoord sign a p) = p := diskPoint_patchCoord sign a p

theorem contDiff_patchCoord (sign : Fin n → Bool) (a : Label n) : ContDiff ℝ ∞ (patchCoord sign a) := by
  unfold patchCoord
  exact (portMap sign a).contDiff.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

theorem contDiff_patchCoordInv (sign : Fin n → Bool) (a : Label n) : ContDiff ℝ ∞ (patchCoordInv sign a) :=
  (portMap sign a).contDiff.add contDiff_const

/-- A CP3 block-chart value equal to a non-port patch point is a disk chart of that kink, in patch coordinates. -/
theorem blockMap_eq_local (sign : Fin n → Bool) (i : Option (Label n)) (p : blockSrc i) (k : Fin n) (x : Ambient)
    (hx : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius) (h1 : ‖x.1‖ < portRadius) (h2 : ‖x.2‖ < portRadius)
    (h : (blockMap sign i p).val = FiniteKinkPlumbing.localInclusion sign k
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨x, hx⟩)) :
    ∃ a : Label n, i = some a ∧ patchCoord sign a p = x := by
  have hne : ∀ o : FiniteKinkPorts.Outside n, FiniteKinkPlumbing.outsideInclusion sign o ≠
      FiniteKinkPlumbing.localInclusion sign k
        ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨x, hx⟩) :=
    fun o he => cell_ne_lower sign k _ (by rw [realization_symm]; exact h1) (by rw [realization_symm]; exact h2) o he.symm
  cases i with
  | none => exact (hne _ h).elim
  | some a =>
    refine ⟨a, rfl, ?_⟩
    change diskChart sign a p = _ at h
    by_cases hd : portRadius ≤ dist (p : Ambient).1 (center a)
    · rw [diskChart_out sign a p hd] at h
      exact (hne _ h).elim
    · rw [diskChart_in sign a p (not_le.mp hd)] at h
      obtain ⟨hk, hP⟩ := localInclusion_eq sign _ _ h
      obtain ⟨j, b⟩ := a
      simp only at hk
      subst hk
      have := (KinkyPlumbing.closedPlumbingHomeomorph (sign j) _).symm.injective (eq_of_heq hP)
      exact congrArg Subtype.val this

end disk

/-! ### Overlaps of a crossing chart with every other chart -/

section overlaps

variable {T : LevelTree}

theorem childCoord_im_pos (nC : ℕ) (m : ℤ) (δ : ℝ) {q : ℂ × ℂ} (hre : q.1.re ∈ Ioo (0 : ℝ) (1 / 2))
    (hR : q.1.im < outerRadius nC) : 0 < (childCoord nC m δ q).1.im := by
  have hpos : 0 < outerRadius nC - q.1.im := by linarith
  rw [childCoord_fst_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, eArg_eq,
    Complex.exp_ofReal_mul_I_im]
  have hs : 0 < Real.sin (2 * Real.pi * q.1.re) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; nlinarith [hre.1]
    · have := Real.pi_pos; nlinarith [hre.2]
  exact mul_pos hpos hs

theorem childCoord_im_neg (nC : ℕ) (m : ℤ) (δ : ℝ) {q : ℂ × ℂ} (hre : q.1.re ∈ Ioo (1 / 2 : ℝ) 1)
    (hR : q.1.im < outerRadius nC) : (childCoord nC m δ q).1.im < 0 := by
  have hpos : 0 < outerRadius nC - q.1.im := by linarith
  rw [childCoord_fst_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, eArg_eq,
    Complex.exp_ofReal_mul_I_im]
  have hs : Real.sin (2 * Real.pi * q.1.re) < 0 := by
    have h1 : Real.sin (2 * Real.pi * q.1.re) = -Real.sin (2 * Real.pi - 2 * Real.pi * q.1.re) := by
      rw [Real.sin_two_pi_sub]; ring
    rw [h1, neg_lt_zero]
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; nlinarith [hre.2]
    · have := Real.pi_pos; nlinarith [hre.1]
  exact mul_neg_of_pos_of_neg hpos hs

variable {w : Vertex T 2} (D : HalfCollarData T w)

theorem childCoord_mem_outsideSource (q : crossSrc D.V (crossEps D)) (h : 0 < (q : ℂ × ℂ).1.im) :
    childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q ∈
      FiniteNormalGerms.outsideSource (T.kinkCount 2 w) := by
  have hf := cross_facts D q.2
  have hδ := seamDelta_pos T w
  refine ⟨(child_base_mem (T.kinkCount 2 w) h.le (abs_lt.mp hf.2.2.1).2 (re := (q : ℂ × ℂ).1.re)).2 h, ?_⟩
  change ‖eArg (q : ℂ × ℂ).1.re ^ _ * ((normalRadius / seamDelta T w) • (q : ℂ × ℂ).2)‖ < normalRadius
  rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
    Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]
  have : normalRadius / seamDelta T w * ‖(q : ℂ × ℂ).2‖ < normalRadius / seamDelta T w * seamDelta T w :=
    mul_lt_mul_of_pos_left hf.2.1 (div_pos (by norm_num [normalRadius]) hδ)
  rwa [div_mul_cancel₀ _ hδ.ne'] at this

/-- Parent CP3 chart and crossing chart: only through a disk chart, in patch coordinates, on the negative half. -/
theorem par_cross {u : Vertex T 1} (hu : (T.children 1 w).1 = u) {i : Option (Label (T.kinkCount 1 u))}
    (p : blockSrc i) (q : crossSrc D.V (crossEps D))
    (h : blockIn T 1 u (blockMap (T.sign 1 u) i p).val = crossChart D q) :
    (q : ℂ × ℂ).1.im < 0 ∧ ∃ a : Label (T.kinkCount 1 u), i = some a ∧
      patchCoord (T.sign 1 u) a p = crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q := by
  subst hu
  by_cases him : (q : ℂ × ℂ).1.im < 0
  · obtain ⟨hx, hC⟩ := crossChart_local D q him
    rw [hC] at h
    have h' := (DistinguishedTorus.isEmbedding_blockIn T 1 _).injective h
    obtain ⟨n1, n2⟩ := localSource_norms hx
    exact ⟨him, blockMap_eq_local _ i p _ _ _ n1 n2 h'⟩
  · rw [crossChart_child D q (not_lt.mp him)] at h
    exact absurd h.symm (child_ne_parent T w rfl _ _ (blockMap _ i p).2)

/-- Child CP3 chart of the same child and crossing chart: only on the positive half, at `childCoord`. -/
theorem childcp3_cross {b : Option (Label (T.kinkCount 2 w))} (p : blockSrc b) (q : crossSrc D.V (crossEps D))
    (h : blockIn T 2 w (blockMap (T.sign 2 w) b p).val = crossChart D q) :
    0 < (q : ℂ × ℂ).1.im ∧ (p : Ambient) =
      childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · rw [crossChart_parent D q hlt.le] at h
    exact absurd h (child_ne_parent T w rfl _ _ (parent_interior D q.2 hlt))
  · rw [crossChart_child D q heq.ge, ← cm_seamA D q.2 heq] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h
    exact absurd (h1 ▸ (blockMap _ b p).2) (fun hi => hi (TorusNeighborhood.correctedMark_mem_boundary _ _))
  · rw [crossChart_child D q hgt.le] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h
    exact ⟨hgt, blockMap_eq_outsideChart _ b p ⟨_, childCoord_mem_outsideSource D q hgt⟩ h1⟩

/-- A depth-2 point of a sibling is never a crossing point. -/
theorem childcp3_cross_ne {w' : Vertex T 2} (hpar : (T.children 1 w').1 = (T.children 1 w).1) (hww : w' ≠ w)
    (y : FiniteKinkPlumbing.Space (T.sign 2 w')) (q : crossSrc D.V (crossEps D))
    (h : blockIn T 2 w' y = crossChart D q) : False := by
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [crossChart_child D q him] at h
    exact child_ne_child T hww _ _ h
  · rw [crossChart_parent D q (not_le.mp him).le] at h
    exact child_ne_parent T w' hpar _ _ (parent_interior D q.2 (not_le.mp him)) h

/-- Outside-arc seam charts and local-arc crossing charts never meet. -/
theorem seam_cross_empty {w' : Vertex T 2} (hpar : (T.children 1 w').1 = (T.children 1 w).1)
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
      have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w').injective h
      have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1
      have hc := congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 2 w') => (o.1 : ℂ).im) h2
      have hR := outerRadius_gt (T.kinkCount 2 w')
      have hf := cross_facts D q.2
      have hf' := seamSrc_facts (seamDelta_lt T w') q'.2
      have hneg := childCoord_im_neg (T.kinkCount 2 w') (FiniteCorrectedOuterMark.correction (T.sign 2 w'))
        (seamDelta T w') (q := q') hf'.2.1 (by linarith [(abs_lt.mp hf'.2.2.1).2])
      have hpos := childCoord_im_pos (T.kinkCount 2 w') (FiniteCorrectedOuterMark.correction (T.sign 2 w'))
        (seamDelta T w') (q := q) hf.1 (by linarith [(abs_lt.mp hf.2.2.1).2])
      change (childCoord (T.kinkCount 2 w') (FiniteCorrectedOuterMark.correction (T.sign 2 w')) (seamDelta T w') q').1.im =
        (childCoord (T.kinkCount 2 w') (FiniteCorrectedOuterMark.correction (T.sign 2 w')) (seamDelta T w') q).1.im at hc
      linarith
    · exact child_ne_child T hww _ _ h

/-- Two crossing charts of the SAME child: the transition is the identity (exact `τ`, `ζ`, depth). -/
theorem cross_cross_same (D' : HalfCollarData T w) (q : crossSrc D.V (crossEps D)) (q' : crossSrc D'.V (crossEps D'))
    (h : crossChart D q = crossChart D' q') : (q : ℂ × ℂ) = q' := by
  have hδ := seamDelta_pos T w
  have hδ16 := seamDelta_lt T w
  have hf := cross_facts D q.2
  have hf' := cross_facts D' q'.2
  have hR := outerRadius_gt (T.kinkCount 2 w)
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im <;> by_cases him' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [crossChart_child D q him, crossChart_child D' q' him'] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h
    have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1
    have hc : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q =
        childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q' :=
      Prod.ext (congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 2 w) => (o.1 : ℂ)) h2)
        (congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 2 w) => (o.2 : ℂ)) h2)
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
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 _).injective h
    have h2 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ _).injective h1
    have h3 := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph _ _).symm.injective h2)
    have hn : ∀ {z : ℂ}, ‖z‖ < seamDelta T w → |z.re| < 1 / 16 ∧ |z.im| < 1 / 16 := fun hz =>
      ⟨(Complex.abs_re_le_norm _).trans_lt (hz.trans hδ16), (Complex.abs_im_le_norm _).trans_lt (hz.trans hδ16)⟩
    have hp := localArcCollarInj_holds (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (((q : ℂ × ℂ).1.re, (q : ℂ × ℂ).2), -(q : ℂ × ℂ).1.im) (((q' : ℂ × ℂ).1.re, (q' : ℂ × ℂ).2), -(q' : ℂ × ℂ).1.im)
      hf.1 hf'.1 (hn hf.2.1).1 (hn hf.2.1).2 (hn hf'.2.1).1 (hn hf'.2.1).2 (by linarith) (by linarith [(abs_lt.mp hf.2.2.1).1])
      (by linarith) (by linarith [(abs_lt.mp hf'.2.2.1).1]) h3
    rw [← toQ_parent (q : ℂ × ℂ), ← toQ_parent (q' : ℂ × ℂ), hp]

/-- Crossing charts of two different siblings never meet. -/
theorem cross_cross_ne {w' : Vertex T 2} (D' : HalfCollarData T w') (hpar : (T.children 1 w).1 = (T.children 1 w').1)
    (hww : w ≠ w') (q : crossSrc D.V (crossEps D)) (q' : crossSrc D'.V (crossEps D')) (h : crossChart D q = crossChart D' q') :
    False := by
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im <;> by_cases him' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [crossChart_child D q him, crossChart_child D' q' him'] at h
    exact child_ne_child T hww _ _ h
  · rw [crossChart_child D q him, crossChart_parent D' q' (not_le.mp him').le] at h
    exact child_ne_parent T w hpar _ _ (parent_interior D' q'.2 (not_le.mp him')) h
  · rw [crossChart_parent D q (not_le.mp him).le, crossChart_child D' q' him'] at h
    exact child_ne_parent T w' hpar.symm _ _ (parent_interior D q.2 (not_le.mp him)) h.symm
  · obtain ⟨hx, hC⟩ := crossChart_local D q (not_le.mp him)
    obtain ⟨hx', hC'⟩ := crossChart_local D' q' (not_le.mp him')
    rw [hC, hC'] at h
    exact hww ((T.children 1).injective (sigma_eq_of_local T (T.children 1 w) (T.children 1 w') _ _ h))

end overlaps

/-! ### The integrated chart family -/

/-- Local-arc centres of a child. -/
abbrev LCentre (T : LevelTree) (w : Vertex T 2) := {c : ℝ × ℂ // c.1 ∈ Ioo (0 : ℝ) (1 / 2) ∧ ‖c.2‖ < seamDelta T w}

/-- The half-collar data chosen at a centre (from the proved half-collar). -/
def lcData {T : LevelTree} {w : Vertex T 2} (c : LCentre T w) : HalfCollarData T w :=
  (halfCollarData_exists T w c.1.1 c.1.2 c.2.1 c.2.2).choose

theorem lcData_centre {T : LevelTree} {w : Vertex T 2} (c : LCentre T w) : (c.1.1, c.1.2) ∈ (lcData c).V :=
  (halfCollarData_exists T w c.1.1 c.1.2 c.2.1 c.2.2).choose_spec

theorem centre_mem {T : LevelTree} {w : Vertex T 2} (c : LCentre T w) :
    ((c.1.1 : ℂ), c.1.2) ∈ crossSrc (lcData c).V (crossEps (lcData c)) :=
  ⟨lcData_centre c, by rw [Complex.ofReal_im, abs_zero]; exact crossEps_pos _⟩

section family

variable (T : LevelTree) (v : Vertex T 1)

/-- The footprint: the outside-seam footprint and every local-arc crossing range. -/
def lasSet : Set (ThreeStageLowSpineComplement T) :=
  outsideSeamSet T v ∪ {x | ∃ w : ChildOf T v, ∃ c : LCentre T w.1, x.val ∈ range (crossChart (lcData c))}

abbrev LIndex := OSIndex T v ⊕ (Σ w : ChildOf T v, LCentre T w.1)

def lasSrc : LIndex T v → Set Ambient
  | Sum.inl i => osSrc T v i
  | Sum.inr k => crossSrc (lcData k.2).V (crossEps (lcData k.2))

def lasMap : ∀ i : LIndex T v, lasSrc T v i → lasSet T v
  | Sum.inl i, p => ⟨(osMap T v i p : ThreeStageLowSpineComplement T), Or.inl (osMap T v i p).2⟩
  | Sum.inr k, q => ⟨⟨crossChart (lcData k.2) q, crossChart_mem _ q⟩, Or.inr ⟨k.1, k.2, q, rfl⟩⟩

abbrev lasVal (x : lasSet T v) : BlockUnion T := ((x : ThreeStageLowSpineComplement T) : BlockUnion T)

theorem isOpen_lasSet : IsOpen (lasSet T v) := by
  refine (isOpen_outsideSeamSet T v).union ?_
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨w, c, hx⟩
  exact ⟨Subtype.val ⁻¹' range (crossChart (lcData c)), fun y hy => ⟨w, c, hy⟩,
    (isOpenEmbedding_crossChart _).isOpen_range.preimage continuous_subtype_val, hx⟩

theorem localArcSeamSet_sub : localArcSeamSet T v ⊆ lasSet T v := by
  rintro x ⟨w, hw, a, ha, ⟨τ, hτ, ha1⟩, hx⟩
  have hδ := seamDelta_pos T w
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hn : ‖(seamDelta T w / normalRadius) • (a.2 : ℂ)‖ < seamDelta T w := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hδ hnR).le]
    calc seamDelta T w / normalRadius * ‖(a.2 : ℂ)‖ < seamDelta T w / normalRadius * normalRadius :=
          mul_lt_mul_of_pos_left ha (div_pos hδ hnR)
      _ = seamDelta T w := div_mul_cancel₀ _ hnR.ne'
  let c : LCentre T w := ⟨(τ, (seamDelta T w / normalRadius) • (a.2 : ℂ)), hτ, hn⟩
  have hq := centre_mem c
  have him : (((c.1.1 : ℂ), c.1.2) : ℂ × ℂ).1.im = 0 := Complex.ofReal_im _
  have hA : seamA (lcData c) hq = a := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (FiniteOuterCoordinates.circleCoordinate _).symm ((((τ : ℂ)).re : ℝ) : loopCircle) = a.1
      rw [Complex.ofReal_re, ha1]
    · change (normalRadius / seamDelta T w) • ((seamDelta T w / normalRadius) • (a.2 : ℂ)) = a.2
      rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul]
  refine Or.inr ⟨⟨w, hw⟩, c, ⟨_, hq⟩, ?_⟩
  rw [hx, crossChart_child (lcData c) ⟨_, hq⟩ him.ge, ← cm_seamA (lcData c) hq him, hA]

theorem isOpenEmbedding_liftS {X : Type*} [TopologicalSpace X] (S : Set (ThreeStageLowSpineComplement T))
    (f : X → S) (g : X → BlockUnion T) (hg : IsOpenEmbedding g)
    (hfg : ∀ x, (((f x : ThreeStageLowSpineComplement T)) : BlockUnion T) = g x) : IsOpenEmbedding f := by
  let ι : S → BlockUnion T := fun y => ((y : ThreeStageLowSpineComplement T) : BlockUnion T)
  have hι : IsInducing ι := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hcomp : ι ∘ f = g := funext hfg
  have hfc : Continuous f := hι.continuous_iff.mpr (hcomp ▸ hg.continuous)
  refine ⟨IsEmbedding.of_comp hfc hι.continuous (hcomp ▸ hg.isEmbedding), ?_⟩
  have hr : range f = ι ⁻¹' range g := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, (hfg x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext (Subtype.ext ((hfg x).trans hx))⟩
  rw [hr]
  exact hg.isOpen_range.preimage hι.continuous

theorem isOpenEmbedding_osVal (i : OSIndex T v) : IsOpenEmbedding (fun p : osSrc T v i => osVal T v (osMap T v i p)) := by
  rcases i with i | k | w
  · exact isOpenEmbedding_wGMap T v i
  · exact isOpenEmbedding_blockIn_two_comp T k.1.1 ((isOpen_blockInterior _).isOpenEmbedding_subtypeVal.comp
      ((blockFamily (T.sign 2 k.1.1)).emb k.2)) (by rintro _ ⟨x, rfl⟩; exact (blockMap _ k.2 x).2)
  · exact isOpenEmbedding_seamChart T w.1

/-- The local-overlap transition condition. -/
def TransL (i j : LIndex T v) : Prop :=
  ∃ τ : Ambient → Ambient, ContDiffOn ℝ ∞ τ (overlapDom (lasMap T v) i j) ∧
    ∀ (p : lasSrc T v i) (q : lasSrc T v j), lasMap T v i p = lasMap T v j q → (q : Ambient) = τ p

theorem transL_of_empty {i j : LIndex T v}
    (h : ∀ (p : lasSrc T v i) (q : lasSrc T v j), lasVal T v (lasMap T v i p) = lasVal T v (lasMap T v j q) → False) :
    TransL T v i j :=
  ⟨id, contDiffOn_id, fun p q hpq => (h p q (congrArg (lasVal T v) hpq)).elim⟩

/-- A transition smooth at every actual overlap point. -/
theorem transL_of_pointwise {i j : LIndex T v} (τ : Ambient → Ambient)
    (h : ∀ (p : lasSrc T v i) (q : lasSrc T v j), lasVal T v (lasMap T v i p) = lasVal T v (lasMap T v j q) →
      ContDiffAt ℝ ∞ τ p ∧ (q : Ambient) = τ p) : TransL T v i j := by
  refine ⟨τ, fun p hp => ?_, fun p q hpq => (h p q (congrArg (lasVal T v) hpq)).2⟩
  obtain ⟨hp, q, hq⟩ := hp
  exact (h ⟨p, hp⟩ q (congrArg (lasVal T v) hq).symm).1.contDiffWithinAt

theorem las_trans_oo (i j : OSIndex T v) : TransL T v (Sum.inl i) (Sum.inl j) := by
  obtain ⟨τ, hτ, he⟩ := (osFamily T v).trans i j
  have hrel : ∀ (p : lasSrc T v (Sum.inl i)) (q : lasSrc T v (Sum.inl j)),
      lasVal T v (lasMap T v _ p) = lasVal T v (lasMap T v _ q) → osMap T v i p = osMap T v j q :=
    fun p q h => Subtype.ext (Subtype.ext h)
  refine ⟨τ, hτ.mono ?_, fun p q h => he p q (hrel p q (congrArg (lasVal T v) h))⟩
  rintro p ⟨hp, q, hq⟩
  exact ⟨hp, q, (hrel ⟨p, hp⟩ q (congrArg (lasVal T v) hq).symm).symm⟩

theorem las_trans_oc (i : OSIndex T v) (k : Σ w : ChildOf T v, LCentre T w.1) :
    TransL T v (Sum.inl i) (Sum.inr k) := by
  obtain ⟨w, c⟩ := k
  set D := lcData c with hD
  rcases i with ⟨i, hi⟩ | ⟨w', b⟩ | ws
  · cases i with
    | none =>
      refine transL_of_empty T v fun p q h => ?_
      obtain ⟨-, a, ha, -⟩ := par_cross D w.2 _ q h
      exact absurd ha.symm (Option.some_ne_none a)
    | some a =>
      refine transL_of_pointwise T v (fun p => crossParentInv (T.sign 1 (T.children 1 w.1).1 (T.children 1 w.1).2)
        D.c₁ D.c₂ (patchCoord (T.sign 1 v) a p)) fun p q h => ?_
      obtain ⟨him, a', ha, hpc⟩ := par_cross D w.2 _ q h
      obtain rfl := Option.some.inj ha
      have hmem : patchCoord (T.sign 1 v) a p ∈ negImage D := ⟨q.1, ⟨q.2, him⟩, hpc.symm⟩
      refine ⟨((contDiffOn_crossParentInvD D).contDiffAt ((isOpen_negImage D).mem_nhds hmem)).comp _
        (contDiff_patchCoord _ _).contDiffAt, ?_⟩
      rw [hpc, crossParentInv_crossParent D q.2 him.le]
  · by_cases hww : w' = w
    · subst hww
      refine transL_of_pointwise T v (childInvL (T.kinkCount 2 w'.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w'.1))
        (seamDelta T w'.1)) fun p q h => ?_
      obtain ⟨hpos, hp⟩ := childcp3_cross D _ q h
      have hf := cross_facts D q.2
      have hR := outerRadius_gt (T.kinkCount 2 w'.1)
      have hdom := childCoord_mem_childDom (T.kinkCount 2 w'.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w'.1))
        (seamDelta T w'.1) hf.1 (by linarith [(abs_lt.mp hf.2.2.1).2])
      refine ⟨by rw [hp]; exact (contDiffOn_childInvL _ _ _).contDiffAt (isOpen_childDom.mem_nhds hdom), ?_⟩
      rw [hp, childInvL_childCoord _ _ (seamDelta_pos T w'.1) hf.1 (by linarith [(abs_lt.mp hf.2.2.1).2])]
    · exact transL_of_empty T v fun p q h =>
        childcp3_cross_ne D (w'.2.trans w.2.symm) (fun e => hww (Subtype.ext e)) _ q h
  · exact transL_of_empty T v fun p q h => seam_cross_empty D (ws.2.trans w.2.symm) p q h

theorem las_trans_co (k : Σ w : ChildOf T v, LCentre T w.1) (i : OSIndex T v) :
    TransL T v (Sum.inr k) (Sum.inl i) := by
  obtain ⟨w, c⟩ := k
  set D := lcData c with hD
  rcases i with ⟨i, hi⟩ | ⟨w', b⟩ | ws
  · cases i with
    | none =>
      refine transL_of_empty T v fun q p h => ?_
      obtain ⟨-, a, ha, -⟩ := par_cross D w.2 _ q h.symm
      exact absurd ha.symm (Option.some_ne_none a)
    | some a =>
      refine transL_of_pointwise T v (fun q => patchCoordInv (T.sign 1 v) a
        (crossParent (T.sign 1 (T.children 1 w.1).1 (T.children 1 w.1).2) q)) fun q p h => ?_
      obtain ⟨him, a', ha, hpc⟩ := par_cross D w.2 _ q h.symm
      obtain rfl := Option.some.inj ha
      refine ⟨(contDiff_patchCoordInv _ _).contDiffAt.comp _ (cda_crossParent _ him.ne), ?_⟩
      rw [← hpc, patchCoordInv_patchCoord]
  · by_cases hww : w' = w
    · subst hww
      refine transL_of_pointwise T v (childCoord (T.kinkCount 2 w'.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w'.1))
        (seamDelta T w'.1)) fun q p h => ⟨(contDiff_childCoord _ _ _).contDiffAt, (childcp3_cross D _ q h.symm).2⟩
    · exact transL_of_empty T v fun q p h =>
        childcp3_cross_ne D (w'.2.trans w.2.symm) (fun e => hww (Subtype.ext e)) _ q h.symm
  · exact transL_of_empty T v fun q p h => seam_cross_empty D (ws.2.trans w.2.symm) p q h.symm

theorem las_trans_cc (k k' : Σ w : ChildOf T v, LCentre T w.1) : TransL T v (Sum.inr k) (Sum.inr k') := by
  obtain ⟨w, c⟩ := k
  obtain ⟨w', c'⟩ := k'
  by_cases hww : w = w'
  · subst hww
    exact transL_of_pointwise T v id fun q q' h => ⟨contDiffAt_id, (cross_cross_same _ _ q q' h).symm⟩
  · exact transL_of_empty T v fun q q' h =>
      cross_cross_ne _ _ (w.2.trans w'.2.symm) (fun e => hww (Subtype.ext e)) q q' h

/-- **The integrated family: old outside-seam charts and every local-arc crossing chart.** -/
theorem lasFamily : LocalFamily (lasSrc T v) (lasMap T v) where
  isOpen_src i := by
    rcases i with i | k
    · exact (osFamily T v).isOpen_src i
    · exact isOpen_crossSrc (lcData k.2).hV _
  nonempty i := by
    rcases i with i | k
    · exact (osFamily T v).nonempty i
    · exact ⟨⟨_, centre_mem k.2⟩⟩
  emb i := by
    rcases i with i | k
    · exact isOpenEmbedding_liftS T _ _ _ (isOpenEmbedding_osVal T v i) (fun p => rfl)
    · exact isOpenEmbedding_liftS T _ _ (crossChart (lcData k.2)) (isOpenEmbedding_crossChart _) (fun q => rfl)
  cover x := by
    obtain ⟨y, hy⟩ := x
    rcases hy with ho | ⟨w, c, q, hq⟩
    · obtain ⟨i, p, hp⟩ := (osFamily T v).cover ⟨y, ho⟩
      refine ⟨Sum.inl i, p, Subtype.ext ?_⟩
      exact congrArg (fun z : outsideSeamSet T v => (z : ThreeStageLowSpineComplement T)) hp
    · exact ⟨Sum.inr ⟨w, c⟩, q, Subtype.ext (Subtype.ext hq)⟩
  trans i j := by
    rcases i with i | k <;> rcases j with j | k'
    · exact las_trans_oo T v i j
    · exact las_trans_oc T v i k'
    · exact las_trans_co T v k j
    · exact las_trans_cc T v k k'

end family

/-! ### The marked chart and the frozen atlas target -/

section final

variable (T : LevelTree) (v : Vertex T 1)

/-- The CP4 marking in the right-port disk chart, now a chart of the integrated atlas. -/
def lasMarkedChart (hT : CoreCassonTarget.NoTerminalVertices T) (j : Fin (T.kinkCount 1 v)) :
    @PartialDiffeomorph ℝ _ Ambient _ _ InteriorHalfSpace.E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient)
      (𝓡∂ 4) Ambient _ _ (lasSet T v) _ (lChartedSpace (lasFamily T v)) ∞ :=
  letI := lChartedSpace (lasFamily T v)
  haveI := lIsManifold (lasFamily T v)
  { toPartialEquiv := (markPE (T.sign 1 v j) (center ((j, true) : Label _))).trans
      (lChartDiffeo (lasFamily T v) (Sum.inl (Sum.inl (markIndex T v hT j)))).toPartialEquiv
    open_source := by
      rw [PartialEquiv.trans_source]
      exact (contDiffOn_markFwd _ _).continuousOn.isOpen_inter_preimage (isOpen_annulus _)
        (lChartDiffeo (lasFamily T v) (Sum.inl (Sum.inl (markIndex T v hT j)))).open_source
    open_target := by
      rw [PartialEquiv.trans_target]
      exact (lChartDiffeo (lasFamily T v)
        (Sum.inl (Sum.inl (markIndex T v hT j)))).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
        (lChartDiffeo (lasFamily T v) (Sum.inl (Sum.inl (markIndex T v hT j)))).open_target (isOpen_markTarget _ _)
    contMDiffOn_toFun := by
      have hμ : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markFwd (T.sign 1 v j) (center ((j, true) : Label _)))
          (annulus (collarWidth / 2)) := (contDiffOn_markFwd _ _).contMDiffOn
      exact (lChartDiffeo (lasFamily T v) (Sum.inl (Sum.inl (markIndex T v hT j)))).contMDiffOn_toFun.comp
        (hμ.mono inter_subset_left) (fun p hp => hp.2)
    contMDiffOn_invFun := by
      have hν : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markInv (T.sign 1 v j) (center ((j, true) : Label _)))
          (markTarget (T.sign 1 v j) (center ((j, true) : Label _))) :=
        ((contDiffOn_markInv _ _).mono (fun q hq => ⟨hq.1, hq.2.1⟩)).contMDiffOn
      exact hν.comp ((lChartDiffeo (lasFamily T v) (Sum.inl (Sum.inl (markIndex T v hT j)))).contMDiffOn_invFun.mono
        inter_subset_left) (fun q hq => hq.2) }

end final

/-- **One atlas across the outside-seam footprint and every local-arc crossing chart (frozen
`localArcAtlasTarget`).** -/
theorem localArcAtlas_holds : localArcAtlasTarget := by
  intro T hT v
  let h := lasFamily T v
  let := lChartedSpace h
  refine ⟨lasSet T v, isOpen_lasSet T v, subset_union_left, localArcSeamSet_sub T v, lChartedSpace h, lIsManifold h,
    lIsInteriorPoint h, fun j => ⟨lasMarkedChart T v hT j, ?_, ?_⟩,
    fun w hw => ⟨lChartDiffeo h (Sum.inl (Sum.inr (Sum.inr ⟨w, hw⟩))),
      lChartDiffeo_source h (Sum.inl (Sum.inr (Sum.inr ⟨w, hw⟩))), fun q hq => ?_⟩,
    fun i hi => ⟨lChartDiffeo h (Sum.inl (Sum.inl ⟨i, hi⟩)), lChartDiffeo_source h (Sum.inl (Sum.inl ⟨i, hi⟩)),
      fun p hp => ?_⟩,
    fun w hw i => ⟨lChartDiffeo h (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩))),
      lChartDiffeo_source h (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩))), fun p hp => ?_⟩,
    fun w hw τ₀ ζ₀ hτ hζ => ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    change markFwd _ _ p ∈ (lChartDiffeo h (Sum.inl (Sum.inl (markIndex T v hT j)))).toPartialEquiv.source
    rw [lChartDiffeo_source]
    exact markFwd_wSrc T v hT j hp
  · intro p hp
    change lasVal T v ((lChartDiffeo h (Sum.inl (Sum.inl (markIndex T v hT j)))).toPartialEquiv (markFwd _ _ p)) = _
    rw [lChartDiffeo_apply h (Sum.inl (Sum.inl (markIndex T v hT j))) _ (markFwd_wSrc T v hT j hp)]
    exact gMap_markFwd T v j hp
  · change lasVal T v ((lChartDiffeo h (Sum.inl (Sum.inr (Sum.inr ⟨w, hw⟩)))).toPartialEquiv q) = _
    rw [lChartDiffeo_apply h (Sum.inl (Sum.inr (Sum.inr ⟨w, hw⟩))) q hq]
    rfl
  · change lasVal T v ((lChartDiffeo h (Sum.inl (Sum.inl ⟨i, hi⟩))).toPartialEquiv p) = _
    rw [lChartDiffeo_apply h (Sum.inl (Sum.inl ⟨i, hi⟩)) p hp]
    rfl
  · change lasVal T v ((lChartDiffeo h (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩)))).toPartialEquiv p) = _
    rw [lChartDiffeo_apply h (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩))) p hp]
    rfl
  · -- the crossing chart at the centre
    let c : LCentre T w := ⟨(τ₀, ζ₀), hτ, hζ⟩
    let D := lcData c
    have hval : ∀ (q : Ambient) (hq : q ∈ crossSrc D.V (crossEps D)),
        lasVal T v ((lChartDiffeo h (Sum.inr ⟨⟨w, hw⟩, c⟩)).toPartialEquiv q) = crossChart D ⟨q, hq⟩ := by
      intro q hq
      rw [lChartDiffeo_apply h (Sum.inr ⟨⟨w, hw⟩, c⟩) q hq]
      rfl
    refine ⟨crossEps D, crossEps_pos D, D.V, D.hV, lcData_centre c, D.hVsub, lChartDiffeo h (Sum.inr ⟨⟨w, hw⟩, c⟩),
      lChartDiffeo_source h (Sum.inr ⟨⟨w, hw⟩, c⟩), fun q hq h0 => ?_, fun q hq hpos => ?_, fun q hq hle => ?_,
      fun q hq hlt => ?_⟩
    · refine ⟨seamA D hq, rfl, rfl, ?_, ?_⟩
      · exact (hval q hq).trans ((crossChart_child D ⟨q, hq⟩ h0.ge).trans
          (congrArg (blockIn T 2 w) (cm_seamA D hq h0).symm))
      · exact (hval q hq).trans ((crossChart_parent D ⟨q, hq⟩ h0.le).trans (congrArg _ (eam_seamA D hq h0)))
    · exact ⟨childCoord_mem_outsideSource D ⟨q, hq⟩ hpos, (hval q hq).trans (crossChart_child D ⟨q, hq⟩ hpos.le)⟩
    · obtain ⟨hx, hC⟩ := D.form ⟨_, parent_mem D hq hle⟩
      exact ⟨hx, (hval q hq).trans ((crossChart_parent D ⟨q, hq⟩ hle).trans (congrArg (blockIn T 1 _) hC))⟩
    · obtain ⟨-, hx, hC⟩ := D.pos ⟨_, parent_mem D hq hlt.le⟩ (show 0 < -q.1.im by linarith)
      exact ⟨hx, (hval q hq).trans ((crossChart_parent D ⟨q, hq⟩ hlt.le).trans (congrArg (blockIn T 1 _) hC))⟩

end Poincare4D.ThreeStageSmoothAtlas
