import JunctionChartOpen

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS CP1: transitions of the junction chart with every old chart

The frozen `seamJunctionTarget` (`JunctionTarget.lean`) is proved here (`seamJunction_holds`), with
`Ψ := jChart T w j` and `η := jEta T w j`.

**Transitions on ACTUAL overlaps (`compat_las`)**, chart by chart of `lasFamily`:
- parent CP3 charts: the ORIGINAL `blockFamily` transition composed with `jParent` or its IFT inverse
  (`compat_par`);
- child CP3 charts of the same child: `childCoord` and the windowed inverse `childInvJ` (`compat_child`);
- outside-arc seam chart of the same child (`compat_js`, `compat_sj`): on the parent half the IFT inverses of
  `parentCoord` and `jParent`; off the parent half the overlap partner is the LIFTED point `q + jLift j`
  (`seam_j_child`). At seam points the overlap lies on the outside side `s_j X < 0`, where the junction chart IS the
  old seam chart (`jChart_eq_seamChart`), so the transition is the translation on a whole neighbourhood;
- crossing charts of the same child (`compat_jx`, `compat_xj`): on the parent half `crossParentInv ∘ patchCoord ∘
  jParent` and `Q ∘ patchCoordInv ∘ crossParent`; off it the partner is the SAME point (`cross_j_child`), and at seam
  points the overlap lies in the exact-collar cone, where the junction chart IS the crossing chart
  (`jChart_eq_crossChart`);
- charts of a sibling child: no overlap (`jChart_ne_child`, `seam_j_ne` with the base separation `jBase_sep`,
  `cross_j_ne`).

The transitions are assembled by `compatOn_of_local`: a transition is smooth on the actual overlap as soon as, near each
overlap point, every overlap partner is given by one function smooth at that point.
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

/-! ### Generic transition helpers -/

theorem compatOn_of_pointwise {S₁ S₂ : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X} (τ : Ambient → Ambient)
    (h : ∀ (p : S₁) (q : S₂), f p = g q → ContDiffAt ℝ ∞ τ p ∧ (q : Ambient) = τ p) : compatOn f g := by
  refine ⟨τ, fun p hp => ?_, fun p q hpq => (h p q hpq).2⟩
  obtain ⟨hp, q, hq⟩ := hp
  exact (h ⟨p, hp⟩ q hq.symm).1.contDiffWithinAt

theorem compatOn_of_empty {S₁ S₂ : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X}
    (h : ∀ (p : S₁) (q : S₂), f p = g q → False) : compatOn f g :=
  ⟨id, contDiffOn_id, fun p q hpq => (h p q hpq).elim⟩


/-- Transitions from LOCAL formulas: near each actual overlap point, every overlap partner is given by one function
smooth at that point. -/
theorem compatOn_of_local {S₁ S₂ : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X}
    (h : ∀ (p : S₁) (q : S₂), f p = g q → ∃ φ : Ambient → Ambient, ContDiffAt ℝ ∞ φ p ∧
      ∀ᶠ p' in 𝓝 (p : Ambient), ∀ (hp' : p' ∈ S₁) (q' : S₂), f ⟨p', hp'⟩ = g q' → (q' : Ambient) = φ p') :
    compatOn f g := by
  let P : Ambient → Ambient → Prop := fun p q => ∃ hp : p ∈ S₁, ∃ hq : q ∈ S₂, f ⟨p, hp⟩ = g ⟨q, hq⟩
  let τ : Ambient → Ambient := fun p => Classical.epsilon (P p)
  have hτ : ∀ (p : S₁) (q : S₂), f p = g q → (q : Ambient) = τ p := by
    intro p q hpq
    obtain ⟨φ, -, hev⟩ := h p q hpq
    have h0 := hev.self_of_nhds
    obtain ⟨hp, hq, he⟩ := Classical.epsilon_spec (p := P p) ⟨q, p.2, q.2, hpq⟩
    exact (h0 p.2 q hpq).trans (h0 hp ⟨_, hq⟩ he).symm
  refine ⟨τ, fun p hp => ?_, hτ⟩
  obtain ⟨hp, q, hq⟩ := hp
  obtain ⟨φ, hφ, hev⟩ := h ⟨p, hp⟩ q hq.symm
  have heq : τ =ᶠ[𝓝[{p | ∃ hp : p ∈ S₁, f ⟨p, hp⟩ ∈ range g}] p] φ := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p' h1 h2
    obtain ⟨hp', q', hq'⟩ := h2
    exact (hτ ⟨p', hp'⟩ q' hq'.symm).symm.trans (h1 hp' q' hq'.symm)
  exact hφ.contDiffWithinAt.congr_of_eventuallyEq heq
    ((hτ ⟨p, hp⟩ q hq.symm).symm.trans (hev.self_of_nhds hp q hq.symm))

/-! ### Window arithmetic -/

theorem win_seam (j : Bool) {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) 1) :
    |2 * Real.pi * y - 2 * Real.pi * (jTau j + (jLift j).1.re)| < Real.pi := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hy
  rw [abs_lt]
  cases j
  · have e : (jLift false).1.re = 1 := by simp [jLift]
    rw [e, show jTau false = 0 from rfl]
    constructor <;> nlinarith
  · have e : (jLift true).1.re = 0 := by simp [jLift]
    rw [e, show jTau true = 1 / 2 from rfl]
    constructor <;> nlinarith

theorem win_cross (j : Bool) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) :
    |2 * Real.pi * y - 2 * Real.pi * jTau j| < Real.pi := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hy
  rw [abs_lt]
  cases j
  · rw [show jTau false = 0 from rfl]
    constructor <;> nlinarith
  · rw [show jTau true = 1 / 2 from rfl]
    constructor <;> nlinarith

theorem lift_re (j : Bool) (q : ℂ × ℂ) : (q + jLift j).1.re = q.1.re + (jLift j).1.re := by
  simp

theorem lift_im (j : Bool) (q : ℂ × ℂ) : (q + jLift j).1.im = q.1.im := by
  cases j <;> simp [jLift]

theorem sX_neg_of_seam (j : Bool) {x : ℝ} (hx : x + (jLift j).1.re ∈ Ioo (1 / 2 : ℝ) 1) :
    jSide j * (x - jTau j) < 0 := by
  obtain ⟨h1, h2⟩ := hx
  cases j
  · have e : (jLift false).1.re = 1 := by simp [jLift]
    rw [e] at h1 h2
    rw [show jSide false = 1 from rfl, show jTau false = 0 from rfl]
    linarith
  · have e : (jLift true).1.re = 0 := by simp [jLift]
    rw [e] at h1 h2
    rw [show jSide true = -1 from rfl, show jTau true = 1 / 2 from rfl]
    linarith

theorem sX_pos_of_cross (j : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < jSide j * (x - jTau j) := by
  obtain ⟨h1, h2⟩ := hx
  cases j
  · rw [show jSide false = 1 from rfl, show jTau false = 0 from rfl]
    linarith
  · rw [show jSide true = -1 from rfl, show jTau true = 1 / 2 from rfl]
    linarith

theorem childCoord_inj_win {nC : ℕ} {m : ℤ} {δ : ℝ} (hδ : 0 < δ) {c : ℝ} {q q' : ℂ × ℂ}
    (h1 : |2 * Real.pi * q.1.re - c| < Real.pi) (h1' : |2 * Real.pi * q'.1.re - c| < Real.pi)
    (hR : q.1.im < outerRadius nC) (hR' : q'.1.im < outerRadius nC) (he : childCoord nC m δ q = childCoord nC m δ q') :
    q = q' := by
  rw [← childInvJ_childCoord nC m hδ h1 hR, he, childInvJ_childCoord nC m hδ h1' hR']

theorem isOpen_sXneg (j : Bool) : IsOpen {x : ℂ × ℂ | jSide j * (x.1.re - jTau j) < 0} :=
  isOpen_lt (continuous_const.mul (contDiff_re_fst.continuous.sub continuous_const)) continuous_const

theorem isOpen_cone (j : Bool) : IsOpen ({x : ℂ × ℂ | 0 < jSide j * (x.1.re - jTau j)} ∩
    {x : ℂ × ℂ | -x.1.im < 2 * (jSide j * (x.1.re - jTau j))}) :=
  (isOpen_lt continuous_const (continuous_const.mul (contDiff_re_fst.continuous.sub continuous_const))).inter
    (isOpen_lt contDiff_im_fst.continuous.neg
      (continuous_const.mul (continuous_const.mul (contDiff_re_fst.continuous.sub continuous_const))))

theorem isOpen_imneg : IsOpen {x : ℂ × ℂ | x.1.im < 0} := isOpen_lt contDiff_im_fst.continuous continuous_const
theorem isOpen_impos : IsOpen {x : ℂ × ℂ | 0 < x.1.im} := isOpen_lt continuous_const contDiff_im_fst.continuous

section chart

variable (T : LevelTree) (w : Vertex T 2) (j : Bool)

/-! ### The two kinds of junction-chart values -/

/-- At negative depth the junction value is an INTERIOR parent block chart point. -/
theorem jChart_parent_block (q : jSW T w j) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ hs : jParent T w j q ∈ blockSrc (some (jLab T w j)),
      jChart T w j q = blockIn T 1 (T.children 1 w).1
        (blockMap (T.sign 1 (T.children 1 w).1) (some (jLab T w j)) ⟨_, hs⟩).val := by
  obtain ⟨hs, hv⟩ := jChart_parent_value T w j q him
  exact ⟨hs, hv⟩

theorem jChart_parent_interior (q : jSW T w j) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ x ∈ blockInterior (T.sign 1 (T.children 1 w).1), jChart T w j q = blockIn T 1 (T.children 1 w).1 x := by
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q him
  exact ⟨_, (blockMap _ _ ⟨_, hs⟩).2, hv⟩

/-- A junction value equal to an interior point of the parent block has negative depth. -/
theorem jChart_eq_parent_interior {u : Vertex T 1} (hu : (T.children 1 w).1 = u) (q : jSW T w j)
    (x : FiniteKinkPlumbing.Space (T.sign 1 u)) (hx : x ∈ blockInterior (T.sign 1 u))
    (h : blockIn T 1 u x = jChart T w j q) : (q : ℂ × ℂ).1.im < 0 := by
  by_contra hn
  rw [jChart_child T w j q (not_lt.mp hn)] at h
  exact child_ne_parent T w hu _ _ hx h.symm

/-! ### Parent CP3 charts -/

theorem par_j {i : Option (Label (T.kinkCount 1 (T.children 1 w).1))} (p : blockSrc i) (q : jSW T w j)
    (h : blockIn T 1 (T.children 1 w).1 (blockMap (T.sign 1 (T.children 1 w).1) i p).val = jChart T w j q) :
    (q : ℂ × ℂ).1.im < 0 ∧ ∃ hs : jParent T w j q ∈ blockSrc (some (jLab T w j)),
      blockMap (T.sign 1 (T.children 1 w).1) i p = blockMap (T.sign 1 (T.children 1 w).1) (some (jLab T w j)) ⟨_, hs⟩ := by
  have him := jChart_eq_parent_interior T w j rfl q _ (blockMap _ i p).2 h
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q him
  rw [hv] at h
  exact ⟨him, hs, Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T 1 _).injective h)⟩

theorem cda_jParent {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : q.1.im < 0) : ContDiffAt ℝ ∞ (jParent T w j) q :=
  (contDiffOn_jParent T w j).contDiffAt ((isOpen_jPar _ _ j).mem_nhds ⟨hq, him⟩)

/-- Smoothness of the junction parent inverse at junction parent values. -/
theorem jParentQ : ∃ Q : Ambient → ℂ × ℂ, (∀ q ∈ jSW T w j ∩ {q | q.1.im < 0}, ContDiffAt ℝ ∞ Q (jParent T w j q)) ∧
    ∀ q ∈ jSW T w j ∩ {q | q.1.im < 0}, Q (jParent T w j q) = q := by
  obtain ⟨Q, hQo, hQ, hQl⟩ := jParent_inverse T w j
  exact ⟨Q, fun q hq => hQ.contDiffAt (hQo.mem_nhds ⟨q, hq, rfl⟩), hQl⟩

/-- **Transitions with the parent CP3 charts.** -/
theorem compat_par (i : Option (Label (T.kinkCount 1 (T.children 1 w).1))) (S : Set Ambient) (hS : S ⊆ blockSrc i) :
    compatOn (fun p : S => blockIn T 1 (T.children 1 w).1
        (blockMap (T.sign 1 (T.children 1 w).1) i ⟨p, hS p.2⟩).val) (jChart T w j) ∧
      compatOn (jChart T w j) (fun p : S => blockIn T 1 (T.children 1 w).1
        (blockMap (T.sign 1 (T.children 1 w).1) i ⟨p, hS p.2⟩).val) := by
  obtain ⟨Q, hQ, hQl⟩ := jParentQ T w j
  obtain ⟨τ₁, hτ₁, he₁⟩ := (blockFamily (T.sign 1 (T.children 1 w).1)).trans i (some (jLab T w j))
  obtain ⟨τ₂, hτ₂, he₂⟩ := (blockFamily (T.sign 1 (T.children 1 w).1)).trans (some (jLab T w j)) i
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

theorem child_j {b : Option (Label (T.kinkCount 2 w))} (p : blockSrc b) (q : jSW T w j)
    (h : blockIn T 2 w (blockMap (T.sign 2 w) b p).val = jChart T w j q) :
    0 < (q : ℂ × ℂ).1.im ∧ (p : Ambient) =
      childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q hlt
    rw [hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ hx)
  · obtain ⟨a, -, -, hv⟩ := jChart_seam_value T w j q heq
    rw [hv] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h
    exact absurd (h1 ▸ (blockMap _ b p).2) (fun hi => hi (TorusNeighborhood.correctedMark_mem_boundary _ a))
  · obtain ⟨h', hv⟩ := jChart_child_value T w j q hgt
    rw [hv] at h
    exact ⟨hgt, blockMap_eq_outsideChart _ b p ⟨_, h'⟩ ((DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h)⟩

/-- **Transitions with the child CP3 charts of the same child.** -/
theorem compat_child (b : Option (Label (T.kinkCount 2 w))) :
    compatOn (fun p : blockSrc b => blockIn T 2 w (blockMap (T.sign 2 w) b p).val) (jChart T w j) ∧
      compatOn (jChart T w j) (fun p : blockSrc b => blockIn T 2 w (blockMap (T.sign 2 w) b p).val) := by
  have hδ := seamDelta_pos T w
  constructor
  · refine compatOn_of_pointwise (childInvJ (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w) (2 * Real.pi * jTau j)) fun p q h => ?_
    obtain ⟨-, hp⟩ := child_j T w j p q h
    have hdom := childCoord_mem_domJ (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w) (jWin T w j q.2) (jR_lt T w j q.2)
    refine ⟨by rw [hp]; exact (contDiffOn_childInvJ _ _ _ _).contDiffAt ((isOpen_childDomJ _).mem_nhds hdom), ?_⟩
    rw [hp, childInvJ_childCoord _ _ hδ (jSW_win_pi T w j q.2) (jR_lt T w j q.2)]
  · exact compatOn_of_pointwise (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w)) fun q p h => ⟨(contDiff_childCoord _ _ _).contDiffAt, (child_j T w j p q h.symm).2⟩

/-- A depth-2 point of a sibling is never a junction point. -/
theorem jChart_ne_child {w' : Vertex T 2} (hpar : (T.children 1 w').1 = (T.children 1 w).1) (hww : w' ≠ w)
    (y : FiniteKinkPlumbing.Space (T.sign 2 w')) (q : jSW T w j) (h : blockIn T 2 w' y = jChart T w j q) : False := by
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [jChart_child T w j q hq] at h
    exact child_ne_child T hww _ _ h
  · obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q (not_le.mp hq)
    rw [hv] at h
    exact child_ne_parent T w' hpar _ _ hx h

/-! ### Outside-arc seam charts -/

theorem jChart_child_coord (q : jSW T w j) (hq : 0 ≤ (q : ℂ × ℂ).1.im) (o : FiniteKinkPorts.Outside (T.kinkCount 2 w))
    (h : blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) o) = jChart T w j q) :
    ((o.1 : ℂ), (o.2 : ℂ)) =
      childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q := by
  rw [jChart_child T w j q hq] at h
  have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective
    ((DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h)
  rw [h2]
  rfl

/-- Off the parent half, an outside-arc seam point of the same child is the LIFTED junction point. -/
theorem seam_j_child (q : jSW T w j) (q' : seamSrc (seamDelta T w) seamEps) (h : seamChart T w q' = jChart T w j q)
    (hc : 0 ≤ (q : ℂ × ℂ).1.im ∨ 0 ≤ (q' : ℂ × ℂ).1.im) : (q' : ℂ × ℂ) = (q : ℂ × ℂ) + jLift j := by
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
    · rw [seamChart_child T w q' hq'] at h
      have he := jChart_child_coord T w j q hq _ h
      have he' : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q' =
          childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w)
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
    (q' : ℂ × ℂ).1.im < 0 ∧ jParent T w j q = parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q' := by
  obtain ⟨hs, hv⟩ := jChart_parent_block T w j q hq
  rw [hv] at h
  exact par_seam T w rfl ⟨_, hs⟩ q' h.symm

theorem seam_j_neg (q : jSW T w j) (q' : seamSrc (seamDelta T w) seamEps) (h : seamChart T w q' = jChart T w j q)
    (hq' : (q' : ℂ × ℂ).1.im < 0) : (q : ℂ × ℂ).1.im < 0 := by
  by_contra hn
  have he := seam_j_child T w j q q' h (Or.inl (not_lt.mp hn))
  rw [he, lift_im] at hq'
  exact hn hq'

theorem parentCoord_image_open : IsOpen (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ''
    (seamSrc (seamDelta T w) seamEps ∩ {q | q.1.im < 0})) :=
  (ift_package (contDiff_parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2)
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
    refine ⟨Q ∘ parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2, ?_, ?_⟩
    · have hQa := hQ q ⟨q.2, him⟩
      rw [hpc] at hQa
      exact hQa.comp _ (contDiff_parentCoord _ _).contDiffAt
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs r he
      have hr := seam_j_neg T w j r ⟨x, hxs⟩ he hx
      obtain ⟨-, hpc'⟩ := seam_j_par T w j r ⟨x, hxs⟩ he hr
      change _ = Q (parentCoord _ _ x)
      rw [show parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 x = jParent T w j r from hpc'.symm]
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

/-- The junction parent base lies within `3/2` of its generator centre. -/
theorem jParent_re_near (q : jSW T w j) (hq : (q : ℂ × ℂ).1.im < 0) :
    |(jParent T w j q).1.re - (FiniteKinkGeneratorTubes.blockCenter (T.children 1 w).2).re| < 3 / 2 := by
  have hm := jPP_mem T w j q.2 hq.le
  rw [jPolarC_of_neg _ _ hq] at hm
  have hd : dist (jParent T w j q).1 (center (jLab T w j)) < 1 / 2 := hm.2.1
  rw [center_eq, dist_eq_norm] at hd
  have hre := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hd)
  rw [Complex.sub_re, Complex.add_re] at hre
  have hs : (jShift j).re = 1 ∨ (jShift j).re = -1 := by cases j <;> simp [jShift]
  rw [abs_lt]
  rcases hs with hs | hs <;> rw [hs] at hre <;> constructor <;> linarith [hre.1, hre.2]

/-- Junction parent points and outside-arc parent points of siblings are separated. -/
theorem jBase_sep {ws : Vertex T 2} (hpar : (T.children 1 ws).1 = (T.children 1 w).1) (q : jSW T w j)
    (hq : (q : ℂ × ℂ).1.im < 0) (q' : seamSrc (seamDelta T ws) seamEps)
    (h : jParent T w j q = parentCoord (T.sign 1 (T.children 1 ws).1) (T.children 1 ws).2 q') : ws = w := by
  have h1 := abs_lt.mp (jParent_re_near T w j q hq)
  have hf' := seamSrc_facts (seamDelta_lt T ws) q'.2
  have h2 := abs_lt.mp (gamma_mem_corridor ⟨hf'.1.1.le, hf'.1.2.le⟩ hf'.2.2.2.2.1).1
  have hre := congrArg (fun x : Ambient => x.1.re) h
  simp only [parentCoord, FiniteKinkGeneratorTubes.blockCenter, Complex.add_re, Complex.ofReal_re] at hre h1
  rw [hre] at h1
  have hk : ((T.children 1 ws).2 : ℕ) = ((T.children 1 w).2 : ℕ) := by
    rcases lt_trichotomy ((T.children 1 ws).2 : ℕ) ((T.children 1 w).2 : ℕ) with hlt | heq | hgt
    · have : (((T.children 1 ws).2 : ℕ) : ℝ) + 1 ≤ (((T.children 1 w).2 : ℕ) : ℝ) := by exact_mod_cast hlt
      obtain ⟨h1a, h1b⟩ := h1
      linarith
    · exact heq
    · have : (((T.children 1 w).2 : ℕ) : ℝ) + 1 ≤ (((T.children 1 ws).2 : ℕ) : ℝ) := by exact_mod_cast hgt
      obtain ⟨h1a, h1b⟩ := h1
      linarith
  apply (T.children 1).injective
  exact Sigma.ext hpar ((Fin.heq_ext_iff (congrArg (T.kinkCount 1) hpar)).mpr hk)

/-- Outside-arc seam charts of a sibling never meet the junction chart. -/
theorem seam_j_ne {ws : Vertex T 2} (hpar : (T.children 1 ws).1 = (T.children 1 w).1) (hww : ws ≠ w)
    (q' : seamSrc (seamDelta T ws) seamEps) (q : jSW T w j) (h : seamChart T ws q' = jChart T w j q) : False := by
  by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [seamChart_child T ws q' hq'] at h
    exact jChart_ne_child T w j hpar hww _ q h
  · have hlt' := not_le.mp hq'
    by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
    · rw [seamChart_parent T ws q' hlt'.le, jChart_child T w j q hq] at h
      exact child_ne_parent T w hpar.symm _ _ (parentOut_not_boundary T ws q'.2 hlt') h.symm
    · obtain ⟨hs, hv⟩ := jChart_parent_block T w j q (not_le.mp hq)
      rw [hv] at h
      obtain ⟨-, hpc⟩ := par_seam T ws hpar ⟨_, hs⟩ q' h.symm
      exact hww (jBase_sep T w j hpar q (not_le.mp hq) q' hpc)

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
        (by linarith [(abs_lt.mp hf.2.2.1).2, outerRadius_gt (T.kinkCount 2 w)]) (jR_lt T w j q.2) he
    · rw [crossChart_parent D q' (not_le.mp hq').le, jChart_child T w j q hq] at h
      exact absurd h.symm (child_ne_parent T w rfl _ _ (parent_interior D q'.2 (not_le.mp hq')))
  · have hq' := hc.resolve_left hq
    obtain ⟨x, hx, hv⟩ := jChart_parent_interior T w j q (not_le.mp hq)
    rw [crossChart_child D q' hq', hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ hx)

theorem cross_j_par (D : HalfCollarData T w) (q : jSW T w j) (q' : crossSrc D.V (crossEps D))
    (h : crossChart D q' = jChart T w j q) (hq : (q : ℂ × ℂ).1.im < 0) :
    (q' : ℂ × ℂ).1.im < 0 ∧ patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j) (jParent T w j q) =
      crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q' := by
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
    refine ⟨fun x => crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) D.c₁ D.c₂
      (patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j) (jParent T w j x)), ?_, ?_⟩
    · have hmem : patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j) (jParent T w j q) ∈ negImage D :=
        ⟨q'.1, ⟨q'.2, him'⟩, hpc.symm⟩
      have h1 : ContDiffAt ℝ ∞ (fun x => patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j) (jParent T w j x)) q :=
        (contDiff_patchCoord _ _).contDiffAt.comp (q : Ambient) (cda_jParent T w j q.2 hlt)
      exact ((contDiffOn_crossParentInvD D).contDiffAt ((isOpen_negImage D).mem_nhds hmem)).comp (q : Ambient) h1
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y he
      obtain ⟨hy, hpc'⟩ := cross_j_par T w j D ⟨x, hxs⟩ y he.symm hx
      change _ = crossParentInv _ _ _ (patchCoord _ _ (jParent T w j x))
      rw [show patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j) (jParent T w j x) = _ from hpc',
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
    refine ⟨fun x => Q (patchCoordInv (T.sign 1 (T.children 1 w).1) (jLab T w j)
      (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x)), ?_, ?_⟩
    · have hQa := hQ q ⟨q.2, him⟩
      rw [← patchCoordInv_patchCoord (T.sign 1 (T.children 1 w).1) (jLab T w j) (jParent T w j q), hpc] at hQa
      have h1 : ContDiffAt ℝ ∞ (fun x => patchCoordInv (T.sign 1 (T.children 1 w).1) (jLab T w j)
          (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x)) q' :=
        (contDiff_patchCoordInv _ _).contDiffAt.comp (q' : Ambient) (cda_crossParent _ hlt.ne)
      exact hQa.comp (q' : Ambient) h1
    · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs r he
      have hr := cross_j_neg T w j D r ⟨x, hxs⟩ he hx
      obtain ⟨-, hpc'⟩ := cross_j_par T w j D r ⟨x, hxs⟩ he hr
      change _ = Q (patchCoordInv _ _ (crossParent _ x))
      rw [show crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x = _ from hpc'.symm,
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

/-- Crossing charts of a sibling never meet the junction chart. -/
theorem cross_j_ne {w' : Vertex T 2} (D' : HalfCollarData T w') (hpar : (T.children 1 w').1 = (T.children 1 w).1)
    (hww : w' ≠ w) (q' : crossSrc D'.V (crossEps D')) (q : jSW T w j) (h : crossChart D' q' = jChart T w j q) : False := by
  by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [crossChart_child D' q' hq'] at h
    exact jChart_ne_child T w j hpar hww _ q h
  · have hlt' := not_le.mp hq'
    by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
    · rw [crossChart_parent D' q' hlt'.le, jChart_child T w j q hq] at h
      exact child_ne_parent T w hpar.symm _ _ (parent_interior D' q'.2 hlt') h.symm
    · obtain ⟨hx, hC⟩ := crossChart_local D' q' hlt'
      rw [hC, jChart_parent T w j q (not_le.mp hq).le] at h
      obtain ⟨n1, n2⟩ := localSource_norms hx
      by_cases hd : portRadius ≤ dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1
          (center (jLab T w j))
      · rw [cdisk_out _ _ ⟨_, jPP_mem T w j q.2 (not_le.mp hq).le⟩ hd] at h
        exact outside_ne_local T _ _ _ _ n1 n2 h.symm
      · rw [cdisk_le _ _ ⟨_, jPP_mem T w j q.2 (not_le.mp hq).le⟩ (not_le.mp hd).le] at h
        exact hww ((T.children 1).injective (sigma_eq_of_local T (T.children 1 w') (T.children 1 w) _ _ h))

end chart

/-! ### Every chart of the integrated family -/

/-- **Transitions with every chart of the existing integrated family `lasFamily`.** -/
theorem compat_las (T : LevelTree) (v : Vertex T 1) (w : ChildOf T v) (j : Bool) (i : LIndex T v) :
    compatOn (fun p : lasSrc T v i => lasVal T v (lasMap T v i p)) (jChart T w.1 j) ∧
      compatOn (jChart T w.1 j) (fun p : lasSrc T v i => lasVal T v (lasMap T v i p)) := by
  obtain ⟨w, rfl⟩ := w
  rcases i with (⟨i, hi⟩ | ⟨⟨w', hw'⟩, b⟩ | ⟨ws, hws⟩) | ⟨⟨w', hw'⟩, c⟩
  · exact compat_par T w j i (wSrc T _ i) (wSrc_sub T _ i)
  · by_cases hww : w' = w
    · subst hww
      exact compat_child T w' j b
    · exact ⟨compatOn_of_empty fun p q h => jChart_ne_child T w j hw' hww _ q h,
        compatOn_of_empty fun q p h => jChart_ne_child T w j hw' hww _ q h.symm⟩
  · by_cases hww : ws = w
    · subst hww
      exact ⟨compat_sj T ws j, compat_js T ws j⟩
    · exact ⟨compatOn_of_empty fun p q h => seam_j_ne T w j hws hww p q h,
        compatOn_of_empty fun q p h => seam_j_ne T w j hws hww p q h.symm⟩
  · by_cases hww : w' = w
    · subst hww
      exact ⟨compat_xj T w' j (lcData c), compat_jx T w' j (lcData c)⟩
    · exact ⟨compatOn_of_empty fun p q h => cross_j_ne T w j (lcData c) hw' hww p q h,
        compatOn_of_empty fun q p h => cross_j_ne T w j (lcData c) hw' hww p q h.symm⟩

/-- **The frozen junction target (`seamJunctionTarget`).** -/
theorem seamJunction_holds : seamJunctionTarget := by
  intro T v w j
  exact ⟨jEta T w.1 j, jEta_pos T w.1 j, jChart T w.1 j, isOpenEmbedding_jChart T w.1 j, jChart_mem T w.1 j,
    jChart_parent_value T w.1 j, jChart_child_value T w.1 j, jChart_seam_value T w.1 j,
    fun a ha ha1 => jChart_cover T w.1 j a ha ha1, contDiffOn_jParent T w.1 j, jParent_inverse T w.1 j,
    (contDiff_childCoord _ _ _).contDiffOn, jChild_inverse T w.1 j, compat_las T v w j⟩

end Poincare4D.ThreeStageSmoothAtlas
