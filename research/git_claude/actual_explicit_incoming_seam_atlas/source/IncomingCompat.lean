import IncomingJunctionOpen

/-!
# CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS: transitions among the depth-0↔1 charts

These are the ORIGINAL overlap and transition lemmas, with depth indices lowered:
- from `OutsideSeamAtlas`: the outside-arc seam chart against the root CP3 charts (`par_seam`, `parentQ`) and
  against the CP3 charts of `w` (`child_seam`);
- from `JunctionCompat`: each junction chart against the root CP3 charts (`compat_par`), the CP3 charts of `w`
  (`compat_child`), the outside-arc seam chart (`compat_js`, `compat_sj`) and the crossing charts (`compat_jx`,
  `compat_xj`);
- the two junction charts of `w` among themselves (`compat_jj`). Since there is a single child `w`, the sibling cases
  of the depth-1↔2 version do not occur.

The generic helpers (`compatOn_of_local`, window arithmetic) are the old ones.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas.Incoming

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)


section overlaps

variable (T : LevelTree)

/-- A parent block-chart point equal to a seam-chart point: the seam point lies in the open parent half, and
the block coordinates are `parentCoord`. -/
theorem par_seam (w : Vertex T 1) {u : Vertex T 0} (hu : (T.children 0 w).1 = u)
    {i : Option (Label (T.kinkCount 0 u))} (p : blockSrc i) (q : seamSrc (seamDelta T w) seamEps)
    (h : blockIn T 0 u (blockMap (T.sign 0 u) i p).val = seamChart T w q) :
    (q : ℂ × ℂ).1.im < 0 ∧ (p : Ambient) = parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q := by
  subst hu
  by_cases him : (q : ℂ × ℂ).1.im < 0
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w q him
    rw [hv] at h
    exact ⟨him, blockMap_eq_outsideChart _ i p ⟨_, h'⟩ ((DistinguishedTorus.isEmbedding_blockIn T 0 _).injective h)⟩
  · rw [seamChart_child T w q (not_lt.mp him)] at h
    exact absurd h.symm (child_ne_parent T w rfl _ _ (blockMap _ i p).2)

/-- A child block-chart point equal to a seam-chart point of the same child: the seam point lies in the open
child half, and the block coordinates are `childCoord`. Seam points themselves are boundary points. -/
theorem child_seam (w : Vertex T 1) {b : Option (Label (T.kinkCount 1 w))} (p : blockSrc b)
    (q : seamSrc (seamDelta T w) seamEps)
    (h : blockIn T 1 w (blockMap (T.sign 1 w) b p).val = seamChart T w q) :
    0 < (q : ℂ × ℂ).1.im ∧ (p : Ambient) = childCoord (T.kinkCount 1 w)
      (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w q hlt
    rw [hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ (outsideChart_mem _ _))
  · obtain ⟨a, -, -, hv⟩ := seamChart_seam_value T w q heq
    rw [hv] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h
    exact absurd (h1 ▸ (blockMap _ b p).2) (fun hi => hi (TorusNeighborhood.correctedMark_mem_boundary _ a))
  · obtain ⟨h', hv⟩ := seamChart_child_value T w q hgt
    rw [hv] at h
    exact ⟨hgt, blockMap_eq_outsideChart _ b p ⟨_, h'⟩ ((DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h)⟩

/-- The parent-half inverse supplied by the inverse function theorem: smooth on the image only. -/
theorem parentQ (w : Vertex T 1) : ∃ Q : ℂ × ℂ → ℂ × ℂ,
    ContDiffOn ℝ ∞ Q (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 ''
      (seamSrc (seamDelta T w) seamEps ∩ {q | q.1.im < 0})) ∧
    ∀ q ∈ seamSrc (seamDelta T w) seamEps ∩ {q | q.1.im < 0},
      Q (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q) = q := by
  set U := seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im < 0} with hU
  have hUo : IsOpen U := (isOpen_seamSrc _ _).inter (isOpen_lt contDiff_im_fst.continuous continuous_const)
  have hpk := ift_package (contDiff_parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2) (U := U)
    (fun a ha => parentCoord_invertible_on T w ha.1)
  have hinj : InjOn (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2) U :=
    (parentCoord_injOn _ _ (ε := seamEps) (by norm_num [seamEps, normalRadius])).mono
      (fun q (hq : q ∈ U) =>
        (⟨hq.1, show q.1.im ≤ 0 from le_of_lt hq.2⟩ : q ∈ seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im ≤ 0}))
  exact hpk.2 hinj hUo

theorem childR_lt (w : Vertex T 1) {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) :
    q.1.im < outerRadius (T.kinkCount 1 w) := by
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have : (4 : ℝ) ≤ outerRadius (T.kinkCount 1 w) := by
    unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 1 w : ℝ) := Nat.cast_nonneg _; linarith
  linarith [(abs_lt.mp hf.2.2.1).2]

end overlaps

section chart

variable (T : LevelTree) (w : Vertex T 1) (j : Bool)

/-! ### The two kinds of junction-chart values -/

/-- At negative depth the junction value is an INTERIOR parent block chart point. -/
theorem jChart_parent_block (q : jSW T w j) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ hs : jParent T w j q ∈ blockSrc (some (jLab T w j)),
      jChart T w j q = blockIn T 0 (T.children 0 w).1
        (blockMap (T.sign 0 (T.children 0 w).1) (some (jLab T w j)) ⟨_, hs⟩).val := by
  obtain ⟨hs, hv⟩ := jChart_parent_value T w j q him
  exact ⟨hs, hv⟩

theorem jChart_parent_interior (q : jSW T w j) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ x ∈ blockInterior (T.sign 0 (T.children 0 w).1), jChart T w j q = blockIn T 0 (T.children 0 w).1 x := by
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q him
  exact ⟨_, (blockMap _ _ ⟨_, hs⟩).2, hv⟩

/-- A junction value equal to an interior point of the parent block has negative depth. -/
theorem jChart_eq_parent_interior {u : Vertex T 0} (hu : (T.children 0 w).1 = u) (q : jSW T w j)
    (x : FiniteKinkPlumbing.Space (T.sign 0 u)) (hx : x ∈ blockInterior (T.sign 0 u))
    (h : blockIn T 0 u x = jChart T w j q) : (q : ℂ × ℂ).1.im < 0 := by
  by_contra hn
  rw [jChart_child T w j q (not_lt.mp hn)] at h
  exact child_ne_parent T w hu _ _ hx h.symm

/-! ### Parent CP3 charts -/

theorem par_j {i : Option (Label (T.kinkCount 0 (T.children 0 w).1))} (p : blockSrc i) (q : jSW T w j)
    (h : blockIn T 0 (T.children 0 w).1 (blockMap (T.sign 0 (T.children 0 w).1) i p).val = jChart T w j q) :
    (q : ℂ × ℂ).1.im < 0 ∧ ∃ hs : jParent T w j q ∈ blockSrc (some (jLab T w j)),
      blockMap (T.sign 0 (T.children 0 w).1) i p = blockMap (T.sign 0 (T.children 0 w).1) (some (jLab T w j)) ⟨_, hs⟩ := by
  have him := jChart_eq_parent_interior T w j rfl q _ (blockMap _ i p).2 h
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q him
  rw [hv] at h
  exact ⟨him, hs, Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T 0 _).injective h)⟩

theorem cda_jParent {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : q.1.im < 0) : ContDiffAt ℝ ∞ (jParent T w j) q :=
  (contDiffOn_jParent T w j).contDiffAt ((isOpen_jPar _ _ j).mem_nhds ⟨hq, him⟩)

/-- Smoothness of the junction parent inverse at junction parent values. -/
theorem jParentQ : ∃ Q : Ambient → ℂ × ℂ, (∀ q ∈ jSW T w j ∩ {q | q.1.im < 0}, ContDiffAt ℝ ∞ Q (jParent T w j q)) ∧
    ∀ q ∈ jSW T w j ∩ {q | q.1.im < 0}, Q (jParent T w j q) = q := by
  obtain ⟨Q, hQo, hQ, hQl⟩ := jParent_inverse T w j
  exact ⟨Q, fun q hq => hQ.contDiffAt (hQo.mem_nhds ⟨q, hq, rfl⟩), hQl⟩

/-- **Transitions with the parent CP3 charts.** -/
theorem compat_par (i : Option (Label (T.kinkCount 0 (T.children 0 w).1))) (S : Set Ambient) (hS : S ⊆ blockSrc i) :
    compatOn (fun p : S => blockIn T 0 (T.children 0 w).1
        (blockMap (T.sign 0 (T.children 0 w).1) i ⟨p, hS p.2⟩).val) (jChart T w j) ∧
      compatOn (jChart T w j) (fun p : S => blockIn T 0 (T.children 0 w).1
        (blockMap (T.sign 0 (T.children 0 w).1) i ⟨p, hS p.2⟩).val) := by
  obtain ⟨Q, hQ, hQl⟩ := jParentQ T w j
  obtain ⟨τ₁, hτ₁, he₁⟩ := (blockFamily (T.sign 0 (T.children 0 w).1)).trans i (some (jLab T w j))
  obtain ⟨τ₂, hτ₂, he₂⟩ := (blockFamily (T.sign 0 (T.children 0 w).1)).trans (some (jLab T w j)) i
  constructor
  · refine compatOn_of_pointwise (Q ∘ τ₁) fun p q hpq => ?_
    obtain ⟨him, hs, hb⟩ := par_j T w j _ q hpq
    have hjp : jParent T w j q = τ₁ p := he₁ ⟨p, hS p.2⟩ ⟨_, hs⟩ hb
    refine ⟨?_, ?_⟩
    · have := hQ q ⟨q.2, him⟩
      rw [hjp] at this
      exact this.comp _ hτ₁.contDiffAt
    · change (q : Ambient) = Q (τ₁ p)
      rw [← hjp, hQl q ⟨q.2, him⟩]
  · refine compatOn_of_pointwise (τ₂ ∘ jParent T w j) fun q p hqp => ?_
    obtain ⟨him, hs, hb⟩ := par_j T w j _ q hqp.symm
    refine ⟨hτ₂.contDiffAt.comp _ (cda_jParent T w j q.2 him), ?_⟩
    exact he₂ ⟨_, hs⟩ ⟨p, hS p.2⟩ hb.symm


theorem jSW_win_pi {q : ℂ × ℂ} (hq : q ∈ jSW T w j) :
    |2 * Real.pi * q.1.re - 2 * Real.pi * jTau j| < Real.pi := by
  have := jWin T w j hq; linarith [Real.pi_pos]

/-! ### Child CP3 charts -/

theorem child_j {b : Option (Label (T.kinkCount 1 w))} (p : blockSrc b) (q : jSW T w j)
    (h : blockIn T 1 w (blockMap (T.sign 1 w) b p).val = jChart T w j q) :
    0 < (q : ℂ × ℂ).1.im ∧ (p : Ambient) =
      childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q hlt
    rw [hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ hx)
  · obtain ⟨a, -, -, hv⟩ := jChart_seam_value T w j q heq
    rw [hv] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h
    exact absurd (h1 ▸ (blockMap _ b p).2) (fun hi => hi (TorusNeighborhood.correctedMark_mem_boundary _ a))
  · obtain ⟨h', hv⟩ := jChart_child_value T w j q hgt
    rw [hv] at h
    exact ⟨hgt, blockMap_eq_outsideChart _ b p ⟨_, h'⟩ ((DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h)⟩

/-- **Transitions with the child CP3 charts of the same child.** -/
theorem compat_child (b : Option (Label (T.kinkCount 1 w))) :
    compatOn (fun p : blockSrc b => blockIn T 1 w (blockMap (T.sign 1 w) b p).val) (jChart T w j) ∧
      compatOn (jChart T w j) (fun p : blockSrc b => blockIn T 1 w (blockMap (T.sign 1 w) b p).val) := by
  have hδ := seamDelta_pos T w
  constructor
  · refine compatOn_of_pointwise (childInvJ (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w))
      (seamDelta T w) (2 * Real.pi * jTau j)) fun p q h => ?_
    obtain ⟨-, hp⟩ := child_j T w j p q h
    have hdom := childCoord_mem_domJ (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w))
      (seamDelta T w) (jWin T w j q.2) (jR_lt T w j q.2)
    refine ⟨by rw [hp]; exact (contDiffOn_childInvJ _ _ _ _).contDiffAt ((isOpen_childDomJ _).mem_nhds hdom), ?_⟩
    rw [hp, childInvJ_childCoord _ _ hδ (jSW_win_pi T w j q.2) (jR_lt T w j q.2)]
  · exact compatOn_of_pointwise (childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w))
      (seamDelta T w)) fun q p h => ⟨(contDiff_childCoord _ _ _).contDiffAt, (child_j T w j p q h.symm).2⟩

/-! ### Outside-arc seam charts -/

theorem jChart_child_coord (q : jSW T w j) (hq : 0 ≤ (q : ℂ × ℂ).1.im) (o : FiniteKinkPorts.Outside (T.kinkCount 1 w))
    (h : blockIn T 1 w (FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) o) = jChart T w j q) :
    ((o.1 : ℂ), (o.2 : ℂ)) =
      childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q := by
  rw [jChart_child T w j q hq] at h
  have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective
    ((DistinguishedTorus.isEmbedding_blockIn T 1 w).injective h)
  rw [h2]
  rfl

/-- Off the parent half, an outside-arc seam point of the same child is the LIFTED junction point. -/
theorem seam_j_child (q : jSW T w j) (q' : seamSrc (seamDelta T w) seamEps) (h : seamChart T w q' = jChart T w j q)
    (hc : 0 ≤ (q : ℂ × ℂ).1.im ∨ 0 ≤ (q' : ℂ × ℂ).1.im) : (q' : ℂ × ℂ) = (q : ℂ × ℂ) + jLift j := by
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
    · rw [seamChart_child T w q' hq'] at h
      have he := jChart_child_coord T w j q hq _ h
      have he' : childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q' =
          childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w)
            ((q : ℂ × ℂ) + jLift j) := by
        rw [childCoord_lift]; exact he
      have hf := seamSrc_facts (seamDelta_lt T w) q'.2
      refine childCoord_inj_win (seamDelta_pos T w) (win_seam j hf.2.1) ?_ (childR_lt T w q'.2) ?_ he'
      · rw [lift_re, show 2 * Real.pi * ((q : ℂ × ℂ).1.re + (jLift j).1.re) - 2 * Real.pi * (jTau j + (jLift j).1.re) =
          2 * Real.pi * (q : ℂ × ℂ).1.re - 2 * Real.pi * jTau j by ring]
        exact jSW_win_pi T w j q.2
      · rw [lift_im]; exact jR_lt T w j q.2
    · rw [seamChart_parent T w q' (not_le.mp hq').le, jChart_child T w j q hq] at h
      exact absurd h.symm (child_ne_parent T w rfl _ _ (parentOut_not_boundary T w q'.2 (not_le.mp hq')))
  · have hq' := hc.resolve_left hq
    obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q (not_le.mp hq)
    rw [seamChart_child T w q' hq', hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ hx)

theorem seam_j_par (q : jSW T w j) (q' : seamSrc (seamDelta T w) seamEps) (h : seamChart T w q' = jChart T w j q)
    (hq : (q : ℂ × ℂ).1.im < 0) :
    (q' : ℂ × ℂ).1.im < 0 ∧ jParent T w j q = parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q' := by
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q hq
  rw [hv] at h
  exact par_seam T w rfl ⟨_, hs⟩ q' h.symm

theorem seam_j_neg (q : jSW T w j) (q' : seamSrc (seamDelta T w) seamEps) (h : seamChart T w q' = jChart T w j q)
    (hq' : (q' : ℂ × ℂ).1.im < 0) : (q : ℂ × ℂ).1.im < 0 := by
  by_contra hn
  have he := seam_j_child T w j q q' h (Or.inl (not_lt.mp hn))
  rw [he, lift_im] at hq'
  exact hn hq'

theorem parentCoord_image_open : IsOpen (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 ''
    (seamSrc (seamDelta T w) seamEps ∩ {q | q.1.im < 0})) :=
  (ift_package (contDiff_parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2)
    (U := seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im < 0})
    (fun _ ha => parentCoord_invertible_on T w ha.1)).1 _ subset_rfl ((isOpen_seamSrc _ _).inter isOpen_imneg)

/-- **Junction to outside-arc seam chart of the same child.** -/
theorem compat_js : compatOn (jChart T w j) (fun q' : seamSrc (seamDelta T w) seamEps => seamChart T w q') := by
  obtain ⟨Q, hQ, hQl⟩ := parentQ T w
  have hO := parentCoord_image_open T w
  refine compatOn_of_local fun q q' h => ?_
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨him', hpc⟩ := seam_j_par T w j q q' h.symm hlt
    refine ⟨Q ∘ jParent T w j, ?_, ?_⟩
    · have hQa : ContDiffAt ℝ ∞ Q (jParent T w j q) := by
        rw [hpc]; exact hQ.contDiffAt (hO.mem_nhds ⟨q', ⟨q'.2, him'⟩, rfl⟩)
      exact hQa.comp _ (cda_jParent T w j q.2 hlt)
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y he
      obtain ⟨hy, hpc'⟩ := seam_j_par T w j ⟨x, hxs⟩ y he.symm hx
      change _ = Q (jParent T w j x)
      rw [show jParent T w j x = _ from hpc']
      exact (hQl _ ⟨y.2, hy⟩).symm
  · have hq' := seam_j_child T w j q q' h.symm (Or.inl heq.ge)
    have hX : jSide j * ((q : ℂ × ℂ).1.re - jTau j) < 0 := by
      refine sX_neg_of_seam j ?_
      rw [← lift_re, ← hq']
      exact (seamSrc_facts (seamDelta_lt T w) q'.2).2.1
    refine ⟨fun x => x + jLift j, contDiffAt_id.add contDiffAt_const, ?_⟩
    filter_upwards [(isOpen_sXneg j).mem_nhds hX] with x hx hxs y he
    rw [jChart_eq_seamChart T w j ⟨x, hxs⟩ hx] at he
    exact (congrArg Subtype.val (injective_seamChart T w he)).symm
  · refine ⟨fun x => x + jLift j, contDiffAt_id.add contDiffAt_const, ?_⟩
    filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs y he
    exact seam_j_child T w j ⟨x, hxs⟩ y he.symm (Or.inl (le_of_lt hx))

/-- **Outside-arc seam chart of the same child to the junction.** -/
theorem compat_sj : compatOn (fun q' : seamSrc (seamDelta T w) seamEps => seamChart T w q') (jChart T w j) := by
  obtain ⟨Q, hQ, hQl⟩ := jParentQ T w j
  refine compatOn_of_local fun q' q h => ?_
  rcases lt_trichotomy (q' : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · have him := seam_j_neg T w j q q' h hlt
    obtain ⟨-, hpc⟩ := seam_j_par T w j q q' h him
    refine ⟨Q ∘ parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2, ?_, ?_⟩
    · have hQa := hQ q ⟨q.2, him⟩
      rw [hpc] at hQa
      exact hQa.comp _ (contDiff_parentCoord _ _).contDiffAt
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs r he
      have hr := seam_j_neg T w j r ⟨x, hxs⟩ he hx
      obtain ⟨-, hpc'⟩ := seam_j_par T w j r ⟨x, hxs⟩ he hr
      change _ = Q (parentCoord _ _ x)
      rw [show parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 x = jParent T w j r from hpc'.symm]
      exact (hQl _ ⟨r.2, hr⟩).symm
  · have hq := seam_j_child T w j q q' h (Or.inr heq.ge)
    have hX : jSide j * ((q : ℂ × ℂ).1.re - jTau j) < 0 := by
      refine sX_neg_of_seam j ?_
      rw [← lift_re, ← hq]
      exact (seamSrc_facts (seamDelta_lt T w) q'.2).2.1
    refine ⟨fun x => x - jLift j, contDiffAt_id.sub contDiffAt_const, ?_⟩
    have hN : IsOpen ((fun x : ℂ × ℂ => x - jLift j) ⁻¹' (jSW T w j ∩ {x | jSide j * (x.1.re - jTau j) < 0})) :=
      ((isOpen_jSrc _ _ j).inter (isOpen_sXneg j)).preimage (continuous_id.sub continuous_const)
    have hmem : (q' : ℂ × ℂ) ∈ (fun x : ℂ × ℂ => x - jLift j) ⁻¹' (jSW T w j ∩ {x | jSide j * (x.1.re - jTau j) < 0}) := by
      change (q' : ℂ × ℂ) - jLift j ∈ jSW T w j ∩ {x : ℂ × ℂ | jSide j * (x.1.re - jTau j) < 0}
      rw [hq, add_sub_cancel_right]
      exact ⟨q.2, hX⟩
    filter_upwards [hN.mem_nhds hmem] with x hx hxs r he
    obtain ⟨hr, hrX⟩ := hx
    have h1 := jChart_eq_seamChart T w j ⟨_, hr⟩ hrX
    have h2 : seamChart T w ⟨x - jLift j + jLift j, jLift_mem_seamSrc T w j hr hrX⟩ = seamChart T w ⟨x, hxs⟩ :=
      congrArg (seamChart T w) (Subtype.ext (sub_add_cancel _ _))
    exact congrArg Subtype.val (injective_jChart T w j (he.symm.trans (h1.trans h2).symm))
  · refine ⟨fun x => x - jLift j, contDiffAt_id.sub contDiffAt_const, ?_⟩
    filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs r he
    have := seam_j_child T w j r ⟨x, hxs⟩ he (Or.inr (le_of_lt hx))
    change x = _ at this
    change _ = x - jLift j
    rw [this, add_sub_cancel_right]

/-! ### Local-arc crossing charts -/

/-- Off the parent half, a crossing point of the same child IS the junction point. -/
theorem cross_j_child (D : HalfCollarData T w) (q : jSW T w j) (q' : crossSrc D.V (crossEps D))
    (h : crossChart D q' = jChart T w j q) (hc : 0 ≤ (q : ℂ × ℂ).1.im ∨ 0 ≤ (q' : ℂ × ℂ).1.im) :
    (q' : ℂ × ℂ) = q := by
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
    · rw [crossChart_child D q' hq'] at h
      have he := jChart_child_coord T w j q hq _ h
      have hf := cross_facts D q'.2
      exact childCoord_inj_win (seamDelta_pos T w) (win_cross j hf.1) (jSW_win_pi T w j q.2)
        (by linarith [(abs_lt.mp hf.2.2.1).2, outerRadius_gt (T.kinkCount 1 w)]) (jR_lt T w j q.2) he
    · rw [crossChart_parent D q' (not_le.mp hq').le, jChart_child T w j q hq] at h
      exact absurd h.symm (child_ne_parent T w rfl _ _ (parent_interior D q'.2 (not_le.mp hq')))
  · have hq' := hc.resolve_left hq
    obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q (not_le.mp hq)
    rw [crossChart_child D q' hq', hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ hx)

theorem cross_j_par (D : HalfCollarData T w) (q : jSW T w j) (q' : crossSrc D.V (crossEps D))
    (h : crossChart D q' = jChart T w j q) (hq : (q : ℂ × ℂ).1.im < 0) :
    (q' : ℂ × ℂ).1.im < 0 ∧ patchCoord (T.sign 0 (T.children 0 w).1) (jLab T w j) (jParent T w j q) =
      crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) q' := by
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q hq
  rw [hv] at h
  obtain ⟨him, a, ha, hpc⟩ := par_cross D rfl ⟨_, hs⟩ q' h.symm
  obtain rfl := Option.some.inj ha
  exact ⟨him, hpc⟩

theorem cross_j_neg (D : HalfCollarData T w) (q : jSW T w j) (q' : crossSrc D.V (crossEps D))
    (h : crossChart D q' = jChart T w j q) (hq' : (q' : ℂ × ℂ).1.im < 0) : (q : ℂ × ℂ).1.im < 0 := by
  by_contra hn
  have he := cross_j_child T w j D q q' h (Or.inl (not_lt.mp hn))
  rw [he] at hq'
  exact hn hq'

/-- **Junction to crossing chart of the same child.** -/
theorem compat_jx (D : HalfCollarData T w) : compatOn (jChart T w j) (crossChart D) := by
  refine compatOn_of_local fun q q' h => ?_
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨him', hpc⟩ := cross_j_par T w j D q q' h.symm hlt
    refine ⟨fun x => crossParentInv (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) D.c₁ D.c₂
      (patchCoord (T.sign 0 (T.children 0 w).1) (jLab T w j) (jParent T w j x)), ?_, ?_⟩
    · have hmem : patchCoord (T.sign 0 (T.children 0 w).1) (jLab T w j) (jParent T w j q) ∈ negImage D :=
        ⟨q'.1, ⟨q'.2, him'⟩, hpc.symm⟩
      have h1 : ContDiffAt ℝ ∞ (fun x => patchCoord (T.sign 0 (T.children 0 w).1) (jLab T w j) (jParent T w j x)) q :=
        (contDiff_patchCoord _ _).contDiffAt.comp (q : Ambient) (cda_jParent T w j q.2 hlt)
      exact ((contDiffOn_crossParentInvD D).contDiffAt ((isOpen_negImage D).mem_nhds hmem)).comp (q : Ambient) h1
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y he
      obtain ⟨hy, hpc'⟩ := cross_j_par T w j D ⟨x, hxs⟩ y he.symm hx
      change _ = crossParentInv _ _ _ (patchCoord _ _ (jParent T w j x))
      rw [show patchCoord (T.sign 0 (T.children 0 w).1) (jLab T w j) (jParent T w j x) = _ from hpc',
        crossParentInv_crossParent D y.2 hy.le]
  · have hq' := cross_j_child T w j D q q' h.symm (Or.inl heq.ge)
    have hqc : (q : ℂ × ℂ) ∈ crossSrc D.V (crossEps D) := by rw [← hq']; exact q'.2
    have hX : 0 < jSide j * ((q : ℂ × ℂ).1.re - jTau j) := sX_pos_of_cross j (cross_facts D hqc).1
    refine ⟨id, contDiffAt_id, ?_⟩
    have hN : IsOpen (crossSrc D.V (crossEps D) ∩ ({x : ℂ × ℂ | 0 < jSide j * (x.1.re - jTau j)} ∩
        {x : ℂ × ℂ | -x.1.im < 2 * (jSide j * (x.1.re - jTau j))})) :=
      (isOpen_crossSrc D.hV _).inter (isOpen_cone j)
    have hmem : (q : ℂ × ℂ) ∈ crossSrc D.V (crossEps D) ∩ ({x : ℂ × ℂ | 0 < jSide j * (x.1.re - jTau j)} ∩
        {x : ℂ × ℂ | -x.1.im < 2 * (jSide j * (x.1.re - jTau j))}) :=
      ⟨hqc, hX, show -(q : ℂ × ℂ).1.im < _ by rw [heq]; linarith⟩
    filter_upwards [hN.mem_nhds hmem] with x hx hxs y he
    obtain ⟨hc, hX', hcone⟩ := hx
    rw [jChart_eq_crossChart T w j D ⟨x, hxs⟩ hc hX' hcone.le] at he
    exact (congrArg Subtype.val ((isOpenEmbedding_crossChart D).injective he)).symm
  · refine ⟨id, contDiffAt_id, ?_⟩
    filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs y he
    exact cross_j_child T w j D ⟨x, hxs⟩ y he.symm (Or.inl (le_of_lt hx))

/-- **Crossing chart of the same child to the junction.** -/
theorem compat_xj (D : HalfCollarData T w) : compatOn (crossChart D) (jChart T w j) := by
  obtain ⟨Q, hQ, hQl⟩ := jParentQ T w j
  refine compatOn_of_local fun q' q h => ?_
  rcases lt_trichotomy (q' : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · have him := cross_j_neg T w j D q q' h hlt
    obtain ⟨-, hpc⟩ := cross_j_par T w j D q q' h him
    refine ⟨fun x => Q (patchCoordInv (T.sign 0 (T.children 0 w).1) (jLab T w j)
      (crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) x)), ?_, ?_⟩
    · have hQa := hQ q ⟨q.2, him⟩
      rw [← patchCoordInv_patchCoord (T.sign 0 (T.children 0 w).1) (jLab T w j) (jParent T w j q), hpc] at hQa
      have h1 : ContDiffAt ℝ ∞ (fun x => patchCoordInv (T.sign 0 (T.children 0 w).1) (jLab T w j)
          (crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) x)) q' :=
        (contDiff_patchCoordInv _ _).contDiffAt.comp (q' : Ambient) (cda_crossParent _ hlt.ne)
      exact hQa.comp (q' : Ambient) h1
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs r he
      have hr := cross_j_neg T w j D r ⟨x, hxs⟩ he hx
      obtain ⟨-, hpc'⟩ := cross_j_par T w j D r ⟨x, hxs⟩ he hr
      change _ = Q (patchCoordInv _ _ (crossParent _ x))
      rw [show crossParent (T.sign 0 (T.children 0 w).1 (T.children 0 w).2) x = _ from hpc'.symm,
        patchCoordInv_patchCoord]
      exact (hQl _ ⟨r.2, hr⟩).symm
  · have hq := cross_j_child T w j D q q' h (Or.inr heq.ge)
    have hX : 0 < jSide j * ((q : ℂ × ℂ).1.re - jTau j) := by
      rw [← hq]; exact sX_pos_of_cross j (cross_facts D q'.2).1
    refine ⟨id, contDiffAt_id, ?_⟩
    have hN : IsOpen (jSW T w j ∩ ({x : ℂ × ℂ | 0 < jSide j * (x.1.re - jTau j)} ∩
        {x : ℂ × ℂ | -x.1.im < 2 * (jSide j * (x.1.re - jTau j))})) :=
      (isOpen_jSrc _ _ j).inter (isOpen_cone j)
    have hmem : (q' : ℂ × ℂ) ∈ jSW T w j ∩ ({x : ℂ × ℂ | 0 < jSide j * (x.1.re - jTau j)} ∩
        {x : ℂ × ℂ | -x.1.im < 2 * (jSide j * (x.1.re - jTau j))}) := by
      rw [hq]
      refine ⟨q.2, hX, show -(q : ℂ × ℂ).1.im < _ by rw [← hq, heq, neg_zero]; rw [← hq] at hX; linarith⟩
    filter_upwards [hN.mem_nhds hmem] with x hx hxs r he
    obtain ⟨hr, hX', hcone⟩ := hx
    have h1 := jChart_eq_crossChart T w j D ⟨x, hr⟩ hxs hX' hcone.le
    exact congrArg Subtype.val (injective_jChart T w j (he.symm.trans h1.symm))
  · refine ⟨id, contDiffAt_id, ?_⟩
    filter_upwards [isOpen_impos.mem_nhds hgt] with x hx hxs r he
    exact (cross_j_child T w j D r ⟨x, hxs⟩ he (Or.inr (le_of_lt hx))).symm

end chart

/-! ### The two junction charts of `w` among themselves -/

section jj

variable (T : LevelTree) (w : Vertex T 1)

theorem jSW_win_quarter (j : Bool) {q : ℂ × ℂ} (hq : q ∈ jSW T w j) :
    |2 * Real.pi * q.1.re - Real.pi / 2| < Real.pi := by
  have h := abs_lt.mp (jSW_facts T w j hq).1
  have hπ := Real.pi_pos
  rw [abs_lt]
  cases j
  · rw [show jTau false = 0 from rfl] at h
    constructor <;> nlinarith [h.1, h.2]
  · rw [show jTau true = 1 / 2 from rfl] at h
    constructor <;> nlinarith [h.1, h.2]

theorem jSW_disj {j j' : Bool} (hjj : j ≠ j') {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (hq' : q ∈ jSW T w j') : False := by
  have h := abs_lt.mp (jSW_facts T w j hq).1
  have h' := abs_lt.mp (jSW_facts T w j' hq').1
  cases j <;> cases j'
  · exact hjj rfl
  · rw [show jTau false = 0 from rfl] at h
    rw [show jTau true = 1 / 2 from rfl] at h'
    linarith [h.2, h'.1]
  · rw [show jTau true = 1 / 2 from rfl] at h
    rw [show jTau false = 0 from rfl] at h'
    linarith [h.1, h'.2]
  · exact hjj rfl

/-- Off the parent half, the two junction charts of `w` meet only at equal parameters. -/
theorem jj_child (j j' : Bool) (q : jSW T w j) (q' : jSW T w j') (h : jChart T w j q = jChart T w j' q')
    (hc : 0 ≤ (q : ℂ × ℂ).1.im ∨ 0 ≤ (q' : ℂ × ℂ).1.im) : (q : ℂ × ℂ) = q' := by
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
    · rw [jChart_child T w j q hq] at h
      have he := jChart_child_coord T w j' q' hq' _ h
      exact childCoord_inj_win (seamDelta_pos T w) (jSW_win_quarter T w j q.2) (jSW_win_quarter T w j' q'.2)
        (jR_lt T w j q.2) (jR_lt T w j' q'.2) he
    · obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j' q' (not_le.mp hq')
      rw [jChart_child T w j q hq, hv] at h
      exact absurd h (child_ne_parent T w rfl _ _ hx)
  · have hq' := hc.resolve_left hq
    obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q (not_le.mp hq)
    rw [hv, jChart_child T w j' q' hq'] at h
    exact absurd h.symm (child_ne_parent T w rfl _ _ hx)

/-- **The two junction charts of `w`.** The identity on one chart. Two different junction charts meet only on the
parent half, where the transition is the ORIGINAL root `blockFamily` transition between the two port disk charts. -/
theorem compat_jj (j j' : Bool) : compatOn (jChart T w j) (jChart T w j') := by
  by_cases hjj : j = j'
  · subst hjj
    exact compatOn_of_pointwise id fun q q' h => ⟨contDiffAt_id, congrArg Subtype.val (injective_jChart T w j h).symm⟩
  obtain ⟨Q, hQ, hQl⟩ := jParentQ T w j'
  obtain ⟨τ, hτ, he⟩ :=
    (blockFamily (T.sign 0 (T.children 0 w).1)).trans (some (jLab T w j)) (some (jLab T w j'))
  have hchild : ∀ (q : jSW T w j) (q' : jSW T w j'), jChart T w j q = jChart T w j' q' →
      0 ≤ (q : ℂ × ℂ).1.im ∨ 0 ≤ (q' : ℂ × ℂ).1.im → False := fun q q' h hc =>
    jSW_disj T w hjj q.2 (by rw [jj_child T w j j' q q' h hc]; exact q'.2)
  have hneg : ∀ (q : jSW T w j) (q' : jSW T w j'), jChart T w j q = jChart T w j' q' →
      (q : ℂ × ℂ).1.im < 0 → jParent T w j' q' = τ (jParent T w j q) ∧ (q' : ℂ × ℂ).1.im < 0 := by
    intro q q' h hq
    have hq' : (q' : ℂ × ℂ).1.im < 0 := not_le.mp fun h' => hchild q q' h (Or.inr h')
    obtain ⟨hs, hv⟩ := jChart_parent_block T w j q hq
    obtain ⟨hs', hv'⟩ := jChart_parent_block T w j' q' hq'
    have hb : blockMap (T.sign 0 (T.children 0 w).1) (some (jLab T w j)) ⟨_, hs⟩ =
        blockMap (T.sign 0 (T.children 0 w).1) (some (jLab T w j')) ⟨_, hs'⟩ :=
      Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T 0 _).injective (hv.symm.trans (h.trans hv')))
    exact ⟨he ⟨_, hs⟩ ⟨_, hs'⟩ hb, hq'⟩
  refine compatOn_of_local fun q q' h => ?_
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · exact (hchild q q' h (Or.inl hq)).elim
  have hlt := not_le.mp hq
  obtain ⟨hpq, hlt'⟩ := hneg q q' h hlt
  refine ⟨Q ∘ τ ∘ jParent T w j, ?_, ?_⟩
  · have hQa := hQ q' ⟨q'.2, hlt'⟩
    rw [hpq] at hQa
    have h1 : ContDiffAt ℝ ∞ (fun x => τ (jParent T w j x)) q :=
      hτ.contDiffAt.comp (q : Ambient) (cda_jParent T w j q.2 hlt)
    exact hQa.comp (q : Ambient) h1
  · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y hxy
    obtain ⟨hpq', hy⟩ := hneg ⟨x, hxs⟩ y hxy hx
    change _ = Q (τ (jParent T w j x))
    rw [← show jParent T w j' y = τ (jParent T w j x) from hpq']
    exact (hQl _ ⟨y.2, hy⟩).symm

end jj

end Poincare4D.ThreeStageSmoothAtlas.Incoming
