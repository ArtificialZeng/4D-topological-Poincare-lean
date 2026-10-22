import JunctionCompat

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS CP2: one marked atlas across every corrected seam of `v`

**One footprint** `saSet T v = lasSet T v ∪ jSet T v`: the integrated outside-seam/local-arc footprint of
`LocalArcCrossingAtlas` and the ranges of BOTH junction charts (`τ = 1/2` and `τ = 0 ≡ 1`) of every child.

**One chart family** `saFamily` (`LocalFamily`), indexed by `LIndex T v ⊕ (ChildOf T v × Bool)`:
- old–old transitions: `lasFamily.trans`, unchanged;
- old–junction transitions: `compat_las` (`JunctionCompat.lean`);
- junction–junction transitions (`compat_jj`): the identity on one junction chart. Two different junction charts meet
  only on the parent half (`jj_child`, `jSW_disj`, sibling separation). There the transition is the ORIGINAL
  `blockFamily` transition between the two port disk charts, composed with `jParent` and the IFT inverse.

**Full circle coverage** (`seam_mem_saSet`): every corrected seam point `correctedMark a` of a child, `‖a.2‖ < r_N`,
lies in the footprint. The cases are: `τ ∈ (0, 1/2)` crossing charts (`localArcSeamSet_sub`), `τ ∈ (1/2, 1)` the
outside-arc seam chart (`seamChart_cover`), and `τ = 0 ≡ 1`, `τ = 1/2` the junction charts (`jChart_cover`).

**Frozen terminal** `seamAtlasTarget` (`SeamTarget.lean`), UNCHANGED: `seamAtlas_holds`, with the marked chart
`saMarkedChart` built exactly as the earlier marked charts.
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
open TorusNeighborhood (innerOpenPoint collarWidth)

/-! ### Junction charts among themselves -/

section jj

variable (T : LevelTree)

theorem jSW_win_quarter (w : Vertex T 2) (j : Bool) {q : ℂ × ℂ} (hq : q ∈ jSW T w j) :
    |2 * Real.pi * q.1.re - Real.pi / 2| < Real.pi := by
  have h := abs_lt.mp (jSW_facts T w j hq).1
  have hπ := Real.pi_pos
  rw [abs_lt]
  cases j
  · rw [show jTau false = 0 from rfl] at h
    constructor <;> nlinarith [h.1, h.2]
  · rw [show jTau true = 1 / 2 from rfl] at h
    constructor <;> nlinarith [h.1, h.2]

theorem jSW_disj (w : Vertex T 2) {j j' : Bool} (hjj : j ≠ j') {q : ℂ × ℂ} (hq : q ∈ jSW T w j)
    (hq' : q ∈ jSW T w j') : False := by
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

/-- Off the parent half, the two junction charts of one child meet only at equal parameters. -/
theorem jj_child (w : Vertex T 2) (j j' : Bool) (q : jSW T w j) (q' : jSW T w j') (h : jChart T w j q = jChart T w j' q')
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

/-- The junction label of `w'` read in a block equal to its parent. -/
def jLabAt {w' : Vertex T 2} {u : Vertex T 1} (hu : (T.children 1 w').1 = u) (j' : Bool) : Label (T.kinkCount 1 u) :=
  hu ▸ jLab T w' j'

theorem jChart_parent_at {w' : Vertex T 2} {u : Vertex T 1} (hu : (T.children 1 w').1 = u) (j' : Bool)
    (q : jSW T w' j') (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ hs : jParent T w' j' q ∈ blockSrc (some (jLabAt T hu j')),
      jChart T w' j' q = blockIn T 1 u (blockMap (T.sign 1 u) (some (jLabAt T hu j')) ⟨_, hs⟩).val := by
  subst hu
  exact jChart_parent_block T w' j' q him

/-- Two DIFFERENT junction charts of children of one block: they meet only on the parent half, where the
transition is the ORIGINAL `blockFamily` transition between the two port disk charts. -/
theorem compat_jj_ne (w w' : Vertex T 2) (hw' : (T.children 1 w').1 = (T.children 1 w).1) (j j' : Bool)
    (hne : ¬ (w = w' ∧ j = j')) : compatOn (jChart T w j) (jChart T w' j') := by
  obtain ⟨Q, hQ, hQl⟩ := jParentQ T w' j'
  obtain ⟨τ, hτ, he⟩ :=
    (blockFamily (T.sign 1 (T.children 1 w).1)).trans (some (jLab T w j)) (some (jLabAt T hw' j'))
  have hchild : ∀ (q : jSW T w j) (q' : jSW T w' j'), jChart T w j q = jChart T w' j' q' →
      0 ≤ (q : ℂ × ℂ).1.im ∨ 0 ≤ (q' : ℂ × ℂ).1.im → False := by
    intro q q' h hc
    by_cases hww : w' = w
    · subst hww
      have hjj : j ≠ j' := fun e => hne ⟨rfl, e⟩
      have hqq := jj_child T w' j j' q q' h hc
      exact jSW_disj T w' hjj q.2 (by rw [hqq]; exact q'.2)
    · by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
      · rw [jChart_child T w j q hq] at h
        exact jChart_ne_child T w' j' hw'.symm (fun e => hww e.symm) _ q' h
      · have hq' := hc.resolve_left hq
        rw [jChart_child T w' j' q' hq'] at h
        exact jChart_ne_child T w j hw' hww _ q h.symm
  have hneg : ∀ (q : jSW T w j) (q' : jSW T w' j'), jChart T w j q = jChart T w' j' q' →
      (q : ℂ × ℂ).1.im < 0 → jParent T w' j' q' = τ (jParent T w j q) ∧ (q' : ℂ × ℂ).1.im < 0 := by
    intro q q' h hq
    have hq' : (q' : ℂ × ℂ).1.im < 0 := not_le.mp fun h' => hchild q q' h (Or.inr h')
    obtain ⟨hs, hv⟩ := jChart_parent_block T w j q hq
    obtain ⟨hs', hv'⟩ := jChart_parent_at T hw' j' q' hq'
    have hb : blockMap (T.sign 1 (T.children 1 w).1) (some (jLab T w j)) ⟨_, hs⟩ =
        blockMap (T.sign 1 (T.children 1 w).1) (some (jLabAt T hw' j')) ⟨_, hs'⟩ :=
      Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T 1 _).injective (hv.symm.trans (h.trans hv')))
    exact ⟨he ⟨_, hs⟩ ⟨_, hs'⟩ hb, hq'⟩
  refine compatOn_of_local fun q q' h => ?_
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im
  · exact (hchild q q' h (Or.inl hq)).elim
  have hlt := not_le.mp hq
  obtain ⟨hpq, hlt'⟩ := hneg q q' h hlt
  refine ⟨Q ∘ τ ∘ jParent T w j, ?_, ?_⟩
  · have hQa := hQ q' ⟨q'.2, hlt'⟩
    rw [hpq] at hQa
    have h1 : ContDiffAt ℝ ∞ (fun x => τ (jParent T w j x)) q := hτ.contDiffAt.comp (q : Ambient) (cda_jParent T w j q.2 hlt)
    exact hQa.comp (q : Ambient) h1
  · filter_upwards [isOpen_imneg.mem_nhds hlt] with x hx hxs y hxy
    obtain ⟨hpq', hy⟩ := hneg ⟨x, hxs⟩ y hxy hx
    change _ = Q (τ (jParent T w j x))
    rw [← show jParent T w' j' y = τ (jParent T w j x) from hpq']
    exact (hQl _ ⟨y.2, hy⟩).symm

/-- **Junction charts among themselves.** -/
theorem compat_jj (v : Vertex T 1) (w w' : ChildOf T v) (j j' : Bool) :
    compatOn (jChart T w.1 j) (jChart T w'.1 j') := by
  obtain ⟨w, rfl⟩ := w
  obtain ⟨w', hw'⟩ := w'
  by_cases he : w = w' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := he
    exact compatOn_of_pointwise id fun q q' h => ⟨contDiffAt_id, congrArg Subtype.val (injective_jChart T w j h).symm⟩
  · exact compat_jj_ne T w w' hw' j j' he

end jj

/-! ### The seam atlas family -/

section family

variable (T : LevelTree) (v : Vertex T 1)

/-- The junction footprint. -/
def jSet : Set (ThreeStageLowSpineComplement T) :=
  {x | ∃ w : ChildOf T v, ∃ j : Bool, x.val ∈ range (jChart T w.1 j)}

/-- The ONE footprint: the integrated outside-seam/local-arc footprint and both junctions of every child. -/
def saSet : Set (ThreeStageLowSpineComplement T) := lasSet T v ∪ jSet T v

abbrev SIndex := LIndex T v ⊕ (ChildOf T v × Bool)

def saSrc : SIndex T v → Set Ambient
  | Sum.inl i => lasSrc T v i
  | Sum.inr k => jSW T k.1.1 k.2

def saMap : ∀ i : SIndex T v, saSrc T v i → saSet T v
  | Sum.inl i, p => ⟨(lasMap T v i p : ThreeStageLowSpineComplement T), Or.inl (lasMap T v i p).2⟩
  | Sum.inr k, q => ⟨⟨jChart T k.1.1 k.2 q, jChart_mem T k.1.1 k.2 q⟩, Or.inr ⟨k.1, k.2, q, rfl⟩⟩

abbrev saVal (x : saSet T v) : BlockUnion T := ((x : ThreeStageLowSpineComplement T) : BlockUnion T)

theorem isOpen_saSet : IsOpen (saSet T v) := by
  refine (isOpen_lasSet T v).union ?_
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨w, j, hx⟩
  exact ⟨Subtype.val ⁻¹' range (jChart T w.1 j), fun y hy => ⟨w, j, hy⟩,
    (isOpenEmbedding_jChart T w.1 j).isOpen_range.preimage continuous_subtype_val, hx⟩

theorem isOpenEmbedding_lasVal (i : LIndex T v) :
    IsOpenEmbedding (fun p : lasSrc T v i => lasVal T v (lasMap T v i p)) := by
  rcases i with i | k
  · exact isOpenEmbedding_osVal T v i
  · exact isOpenEmbedding_crossChart _

theorem sa_trans_of_compat {i j : SIndex T v}
    (h : compatOn (fun p : saSrc T v i => saVal T v (saMap T v i p)) (fun q : saSrc T v j => saVal T v (saMap T v j q))) :
    ∃ τ : Ambient → Ambient, ContDiffOn ℝ ∞ τ (overlapDom (saMap T v) i j) ∧
      ∀ (p : saSrc T v i) (q : saSrc T v j), saMap T v i p = saMap T v j q → (q : Ambient) = τ p := by
  obtain ⟨τ, hτ, he⟩ := h
  refine ⟨τ, hτ.mono ?_, fun p q hpq => he p q (congrArg (saVal T v) hpq)⟩
  rintro p ⟨hp, q, hq⟩
  exact ⟨hp, q, congrArg (saVal T v) hq⟩

/-- **The seam atlas family: the integrated family and both junction charts of every child.** -/
theorem saFamily : LocalFamily (saSrc T v) (saMap T v) where
  isOpen_src i := by
    rcases i with i | k
    · exact (lasFamily T v).isOpen_src i
    · exact isOpen_jSrc _ _ _
  nonempty i := by
    rcases i with i | k
    · exact (lasFamily T v).nonempty i
    · exact ⟨⟨((jTau k.2 : ℂ), 0), by simpa using jEta_pos T k.1.1 k.2, by simpa using jEta_pos T k.1.1 k.2,
        by simpa using seamDelta_pos T k.1.1⟩⟩
  emb i := by
    rcases i with i | k
    · exact isOpenEmbedding_liftS T _ _ _ (isOpenEmbedding_lasVal T v i) (fun p => rfl)
    · exact isOpenEmbedding_liftS T _ _ (jChart T k.1.1 k.2) (isOpenEmbedding_jChart _ _ _) (fun q => rfl)
  cover x := by
    obtain ⟨y, hy⟩ := x
    rcases hy with hl | ⟨w, j, q, hq⟩
    · obtain ⟨i, p, hp⟩ := (lasFamily T v).cover ⟨y, hl⟩
      exact ⟨Sum.inl i, p, Subtype.ext (congrArg (fun z : lasSet T v => (z : ThreeStageLowSpineComplement T)) hp)⟩
    · exact ⟨Sum.inr (w, j), q, Subtype.ext (Subtype.ext hq)⟩
  trans a b := by
    rcases a with i | ⟨w, j⟩ <;> rcases b with i' | ⟨w', j'⟩
    · obtain ⟨τ, hτ, he⟩ := (lasFamily T v).trans i i'
      have hrel : ∀ (p : saSrc T v (Sum.inl i)) (q : saSrc T v (Sum.inl i')),
          saVal T v (saMap T v _ p) = saVal T v (saMap T v _ q) → lasMap T v i p = lasMap T v i' q :=
        fun p q h => Subtype.ext (Subtype.ext h)
      refine ⟨τ, hτ.mono ?_, fun p q h => he p q (hrel p q (congrArg (saVal T v) h))⟩
      rintro p ⟨hp, q, hq⟩
      exact ⟨hp, q, (hrel ⟨p, hp⟩ q (congrArg (saVal T v) hq).symm).symm⟩
    · exact sa_trans_of_compat T v (compat_las T v w' j' i).1
    · exact sa_trans_of_compat T v (compat_las T v w j i').2
    · exact sa_trans_of_compat T v (compat_jj T v w w' j j')

/-- **Full circle coverage.** Every corrected seam point of a child of `v` is in the footprint: `τ ∈ (0, 1/2)` by a
crossing chart, `τ ∈ (1/2, 1)` by the outside-arc seam chart, `τ = 0 ≡ 1` and `τ = 1/2` by the junction charts. -/
theorem seam_mem_saSet (w : Vertex T 2) (hw : (T.children 1 w).1 = v) (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w))
    (ha : ‖(a.2 : ℂ)‖ < normalRadius)
    (h : blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈ threeStagePrefix T \ lowSpine T) :
    (⟨_, h⟩ : ThreeStageLowSpineComplement T) ∈ saSet T v := by
  obtain ⟨τ, hτ, hτa⟩ : ∃ τ ∈ Ico (0 : ℝ) 1,
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle) := by
    set x := FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w) a.1 with hx
    refine ⟨(AddCircle.equivIco 1 0 x : ℝ), by simpa using (AddCircle.equivIco 1 0 x).2, ?_⟩
    rw [show (((AddCircle.equivIco 1 0 x : ℝ)) : loopCircle) = x from (AddCircle.equivIco 1 0).symm_apply_apply x, hx]
    exact ((FiniteOuterCoordinates.circleCoordinate _).symm_apply_apply a.1).symm
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · exact Or.inr ⟨⟨w, hw⟩, false, jChart_cover T w false a ha (by rw [hτa, ← h0]; rfl)⟩
  rcases lt_trichotomy τ (1 / 2) with h1 | h1 | h1
  · exact Or.inl (localArcSeamSet_sub T v ⟨w, hw, a, ha, ⟨τ, ⟨h0, h1⟩, hτa⟩, rfl⟩)
  · exact Or.inr ⟨⟨w, hw⟩, true, jChart_cover T w true a ha (by rw [hτa, h1]; rfl)⟩
  · exact Or.inl (Or.inl (Or.inr ⟨w, hw, Or.inr (seamChart_cover T w a ha ⟨τ, ⟨h1, hτ.2⟩, hτa⟩)⟩))

end family

/-! ### The marked chart and the frozen seam target -/

section final

variable (T : LevelTree) (v : Vertex T 1)

/-- The CP4 marking in the right-port disk chart, now a chart of the seam atlas. -/
def saMarkedChart (hT : CoreCassonTarget.NoTerminalVertices T) (j : Fin (T.kinkCount 1 v)) :
    @PartialDiffeomorph ℝ _ Ambient _ _ InteriorHalfSpace.E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient)
      (𝓡∂ 4) Ambient _ _ (saSet T v) _ (lChartedSpace (saFamily T v)) ∞ :=
  letI := lChartedSpace (saFamily T v)
  haveI := lIsManifold (saFamily T v)
  { toPartialEquiv := (markPE (T.sign 1 v j) (center ((j, true) : Label _))).trans
      (lChartDiffeo (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).toPartialEquiv
    open_source := by
      rw [PartialEquiv.trans_source]
      exact (contDiffOn_markFwd _ _).continuousOn.isOpen_inter_preimage (isOpen_annulus _)
        (lChartDiffeo (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).open_source
    open_target := by
      rw [PartialEquiv.trans_target]
      exact (lChartDiffeo (saFamily T v)
        (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
        (lChartDiffeo (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).open_target
          (isOpen_markTarget _ _)
    contMDiffOn_toFun := by
      have hμ : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markFwd (T.sign 1 v j) (center ((j, true) : Label _)))
          (annulus (collarWidth / 2)) := (contDiffOn_markFwd _ _).contMDiffOn
      exact (lChartDiffeo (saFamily T v) (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).contMDiffOn_toFun.comp
        (hμ.mono inter_subset_left) (fun p hp => hp.2)
    contMDiffOn_invFun := by
      have hν : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markInv (T.sign 1 v j) (center ((j, true) : Label _)))
          (markTarget (T.sign 1 v j) (center ((j, true) : Label _))) :=
        ((contDiffOn_markInv _ _).mono (fun q hq => ⟨hq.1, hq.2.1⟩)).contMDiffOn
      exact hν.comp ((lChartDiffeo (saFamily T v)
        (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).contMDiffOn_invFun.mono inter_subset_left)
        (fun q hq => hq.2) }

end final

/-- **One marked atlas across every depth-1↔2 corrected seam of `v` (frozen `seamAtlasTarget`).** -/
theorem seamAtlas_holds : seamAtlasTarget := by
  intro T hT v
  let h := saFamily T v
  let := lChartedSpace h
  refine ⟨saSet T v, isOpen_saSet T v, fun p hp _ => Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)),
    fun w hw p hp _ => Or.inl (Or.inl (Or.inr ⟨w, hw, Or.inl ⟨p, hp, rfl⟩⟩)),
    fun w hw a ha hm => seam_mem_saSet T v w hw a ha hm, lChartedSpace h, lIsManifold h, lIsInteriorPoint h,
    fun j => ⟨saMarkedChart T v hT j, ?_, ?_⟩⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    change markFwd _ _ p ∈ (lChartDiffeo h (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).toPartialEquiv.source
    rw [lChartDiffeo_source]
    exact markFwd_wSrc T v hT j hp
  · intro p hp
    change saVal T v ((lChartDiffeo h (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))).toPartialEquiv
      (markFwd _ _ p)) = _
    rw [lChartDiffeo_apply h (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j)))) _ (markFwd_wSrc T v hT j hp)]
    exact gMap_markFwd T v j hp

end Poincare4D.ThreeStageSmoothAtlas
