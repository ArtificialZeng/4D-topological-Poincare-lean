import IncomingCompat

/-!
# CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS: one atlas on the old seam footprint, the depth-0 parent interior and the
# ORIGINAL incoming seam

**Footprint `W = ieSet T v`**: the old `saSet T v`, together with the ranges of the new charts in the ORIGINAL quotient,
cut to `T₃ − C₁₋₂`. The new charts are:
- the root CP3 charts (`blockFamily` of the root);
- the depth-0↔1 outside-arc seam chart, crossing charts and the two junction charts of `v`.

**Low spine.** At depth 0↔1 the spine meets the seam charts: the attaching core circle and the attaching cylinders.
Every new source is therefore cut to `{q | Ψ q ∉ lowSpine}` (`nRsrc`), which is open by the original closedness
`isClosed_lowSpine`. The restricted maps stay open embeddings (`isOpenEmbedding_nMapR`). Indices with empty restricted
source are dropped (`NIndex`).

**Transitions** (`ieFamily : LocalFamily`):
- old–old: the old `saFamily` transitions, unchanged.
- new–new: the depth-0↔1 transitions of `IncomingCompat`, plus the root CP3 formulas `compat_root_seam`,
  `compat_root_cross` and `compat_root_root`.
- old–new: an old CP3 chart of `v` meets a new chart through `childCoord` and the windowed `childInvJ`
  (`compat_v_seam`, `compat_v_cross`, `compat_child`). All other old–new pairs are disjoint (`old_new_ne`):
  - an old value is a depth-two point of a child of `v`, a port patch point of `v`, or a small-base (`< R − 1`)
    outside point of `v` (`oldKind_*`);
  - a new value is a non-boundary root point, an ORIGINAL incoming corrected seam point of `v`, or a large-base
    (`> R − 1`) outside point of `v` (`newKind_*`).

**Coverage** (`footprint_sub`): root interiors by the root CP3 cover. Incoming seam points at EVERY circle parameter:
`τ = 0 ≡ 1` and `1/2` by junction charts, `(0, 1/2)` by crossing charts, `(1/2, 1)` by the seam chart.

**Old atlas** (`incl_smooth`): the inclusion `saSet → W` is `ψ ∘ φ⁻¹` on each old chart target, hence `C^∞`.
**Marks** (`ieMarkedChart`): the SAME CP4 marked chart, with the full pointwise `innerOpenPoint` law.

The frozen target is `explicitIncomingAtlas_holds : explicitIncomingAtlasTarget`. No nullity, range-controlled
contraction or opaque filling is used or claimed.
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
open CassonDesignRealization.ArbitraryTree (nodeBlock region)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)

/-! ### Kinds of points in block `v` and in the root -/

section kinds

variable (T : LevelTree) (v : Vertex T 1)

/-- A point of the old footprint: a depth-two point of a child of `v`, or a non-boundary point of `v` that is a port
patch point or an outside point of small base (`< outerRadius − 1`), or any non-boundary point of `v`. -/
def OldKind (x : BlockUnion T) : Prop :=
  (∃ u : Vertex T 2, (T.children 1 u).1 = v ∧ ∃ z, x = blockIn T 2 u z) ∨
    ∃ y ∈ blockInterior (T.sign 1 v), x = blockIn T 1 v y ∧
      ((∃ k P, y = FiniteKinkPlumbing.localInclusion (T.sign 1 v) k P) ∨
        ∃ o : FiniteKinkPorts.Outside (T.kinkCount 1 v), y = FiniteKinkPlumbing.outsideInclusion (T.sign 1 v) o ∧
          ‖(o.1 : Plane)‖ < outerRadius (T.kinkCount 1 v) - 1)

/-- A point of a new chart: a non-boundary root point, an ORIGINAL incoming corrected seam point of `v`, or a
non-boundary outside point of `v` of large base (`> outerRadius − 1`). -/
def NewKind (x : BlockUnion T) : Prop :=
  (∃ y ∈ blockInterior (T.sign 0 (T.children 0 v).1), x = blockIn T 0 (T.children 0 v).1 y) ∨
    (∃ a, x = blockIn T 1 v (FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) a)) ∨
    ∃ o : FiniteKinkPorts.Outside (T.kinkCount 1 v),
      FiniteKinkPlumbing.outsideInclusion (T.sign 1 v) o ∈ blockInterior (T.sign 1 v) ∧
      outerRadius (T.kinkCount 1 v) - 1 < ‖(o.1 : Plane)‖ ∧
      x = blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion (T.sign 1 v) o)

/-- A large-base outside point is never a port patch point. -/
theorem big_ne_local {n : ℕ} (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (ho : outerRadius n - 1 < ‖(o.1 : Plane)‖) (k : Fin n) (P : GlobalSelfPlumbing.LocalPatch (sign k)) :
    FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteKinkPlumbing.localInclusion sign k P := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell sign k P o h
  have hc := FiniteKinkPorts.norm_center_le ((k, b) : Label n)
  have ht : ‖(o.1 : Plane)‖ ≤ ‖center ((k, b) : Label n)‖ + portRadius := by
    rw [← hb]
    calc ‖(o.1 : Plane)‖ = ‖center ((k, b) : Label n) + ((o.1 : Plane) - center ((k, b) : Label n))‖ := by
          rw [add_sub_cancel]
      _ ≤ _ := by rw [dist_eq_norm]; exact norm_add_le _ _
  unfold outerRadius at ho
  norm_num [portRadius] at ht
  linarith

/-- **Old and new kinds never meet.** -/
theorem old_new_ne {x : BlockUnion T} (ho : OldKind T v x) (hn : NewKind T v x) : False := by
  rcases hn with ⟨p, hp, rfl⟩ | ⟨a, rfl⟩ | ⟨o, hoi, hob, rfl⟩
  · rcases ho with ⟨u, -, z, hz⟩ | ⟨y, hy, hxy, -⟩
    · exact depth2_ne_root T u _ z p hz.symm
    · exact child_ne_parent T v rfl y p hp hxy.symm
  · rcases ho with ⟨u, hu, z, hz⟩ | ⟨y, hy, hxy, -⟩
    · subst hu
      have h2 := (blockIn_eq_iff T _ u _ z).mp hz
      obtain ⟨a', h1, -⟩ :=
        (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 1 u _ z).mp h2
      exact explicitAttachMap_ne_correctedMark (T.sign 1 (T.children 1 u).1) (fun _ => T.kinkCount 2 u)
        (T.children 1 u).2 a' a h1.symm
    · have := (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective hxy
      exact hy (this ▸ TorusNeighborhood.correctedMark_mem_boundary _ a)
  · rcases ho with ⟨u, hu, z, hz⟩ | ⟨y, hy, hxy, hk⟩
    · exact ThreeStageSmoothAtlas.child_ne_parent T u hu z _ hoi hz.symm
    · have hy' := (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective hxy
      rcases hk with ⟨k, P, rfl⟩ | ⟨o', rfl, ho'⟩
      · exact big_ne_local _ o hob k P hy'
      · have := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective hy'
        rw [this] at hob
        linarith

end kinds

/-! ### Values of the old non-CP3 charts and of the new charts -/

section values

variable (T : LevelTree) (v : Vertex T 1)

theorem blockCenter_norm_le {n : ℕ} (k : Fin n) :
    ‖FiniteKinkGeneratorTubes.blockCenter k‖ ≤ 4 * ((n : ℝ) - 1) := by
  rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have := k.isLt
    have : (k : ℕ) + 1 ≤ n := this
    have : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  linarith

/-- The outside-arc parent base is far inside the outer torus. -/
theorem parentCoord_base_lt {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {δ : ℝ} (hδ : δ < 1 / 16) {q : ℂ × ℂ}
    (hq : q ∈ seamSrc δ seamEps) : ‖(parentCoord sign k q).1‖ < outerRadius n - 1 := by
  have hf := seamSrc_facts hδ hq
  have hg := corridor_norm_lt (gamma_mem_corridor ⟨hf.1.1.le, hf.1.2.le⟩ hf.2.2.2.2.1)
  have hb := blockCenter_norm_le k
  have := norm_add_le (FiniteKinkGeneratorTubes.blockCenter k) (BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re)
  change ‖FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re‖ < _
  unfold outerRadius
  linarith

theorem childCoord_fst_norm (nC : ℕ) (m : ℤ) (δ : ℝ) {q : ℂ × ℂ} (hR : q.1.im < outerRadius nC) :
    ‖(childCoord nC m δ q).1‖ = outerRadius nC - q.1.im := by
  change ‖(outerRadius nC - q.1.im) • eArg q.1.re‖ = _
  rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith)]

variable {T v}

/-- Old outside-arc seam charts of a child of `v` have old-kind values. -/
theorem oldKind_seam (w : ThreeStageSmoothAtlas.ChildOf T v)
    (q : seamSrc (ThreeStageSmoothAtlas.seamDelta T w.1) seamEps) :
    OldKind T v (ThreeStageSmoothAtlas.seamChart T w.1 q) := by
  obtain ⟨w, hw⟩ := w
  subst hw
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [ThreeStageSmoothAtlas.seamChart_child T w q him]
    exact Or.inl ⟨w, rfl, _, rfl⟩
  · have hlt := not_le.mp him
    rw [ThreeStageSmoothAtlas.seamChart_parent T w q hlt.le]
    refine Or.inr ⟨_, ThreeStageSmoothAtlas.parentOut_not_boundary T w q.2 hlt, rfl, Or.inr ⟨_, rfl, ?_⟩⟩
    exact parentCoord_base_lt (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (ThreeStageSmoothAtlas.seamDelta_lt T w) q.2

/-- Old crossing charts of a child of `v` have old-kind values. -/
theorem oldKind_crossD {w : Vertex T 2} (hw : (T.children 1 w).1 = v) (D : ThreeStageSmoothAtlas.HalfCollarData T w)
    (q : crossSrc D.V (ThreeStageSmoothAtlas.crossEps D)) : OldKind T v (ThreeStageSmoothAtlas.crossChart D q) := by
  subst hw
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [ThreeStageSmoothAtlas.crossChart_child D q him]
    exact Or.inl ⟨w, rfl, _, rfl⟩
  · have hlt := not_le.mp him
    rw [ThreeStageSmoothAtlas.crossChart_parent D q hlt.le]
    obtain ⟨h, hC⟩ := D.form ⟨_, ThreeStageSmoothAtlas.parent_mem D q.2 hlt.le⟩
    exact Or.inr ⟨_, ThreeStageSmoothAtlas.parent_interior D q.2 hlt, rfl, Or.inl ⟨_, _, hC⟩⟩

/-- Old junction charts of a child of `v` have old-kind values. -/
theorem oldKind_junction (w : ThreeStageSmoothAtlas.ChildOf T v) (j : Bool) (q : ThreeStageSmoothAtlas.jSW T w.1 j) :
    OldKind T v (ThreeStageSmoothAtlas.jChart T w.1 j q) := by
  obtain ⟨w, hw⟩ := w
  subst hw
  by_cases him : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [ThreeStageSmoothAtlas.jChart_child T w j q him]
    exact Or.inl ⟨w, rfl, _, rfl⟩
  · have hlt := not_le.mp him
    rw [ThreeStageSmoothAtlas.jChart_parent T w j q hlt.le]
    refine Or.inr ⟨_, ThreeStageSmoothAtlas.jPP_interior T w j q hlt, rfl, ?_⟩
    set p : cReg (ThreeStageSmoothAtlas.jLab T w j) := ⟨_, ThreeStageSmoothAtlas.jPP_mem T w j q.2 hlt.le⟩ with hp
    by_cases hd : portRadius ≤ dist (p : Ambient).1 (center (ThreeStageSmoothAtlas.jLab T w j))
    · rw [cdisk_out _ _ p hd]
      refine Or.inr ⟨_, rfl, ?_⟩
      have h1 := p.2.2.1
      have hc := FiniteKinkPorts.norm_center_le (ThreeStageSmoothAtlas.jLab T w j)
      have := norm_sub_norm_le ((p : Ambient).1) (center (ThreeStageSmoothAtlas.jLab T w j))
      rw [← dist_eq_norm] at this
      change ‖(p : Ambient).1‖ < _
      unfold outerRadius
      linarith
    · rw [cdisk_le _ _ p (not_le.mp hd).le]
      exact Or.inl ⟨_, _, rfl⟩

/-- Root CP3 values are non-boundary root points. -/
theorem newKind_root (i : Option (Label (T.kinkCount 0 (T.children 0 v).1))) (p : blockSrc i) :
    NewKind T v (blockIn T 0 (T.children 0 v).1 (blockMap (T.sign 0 (T.children 0 v).1) i p).val) :=
  Or.inl ⟨_, (blockMap _ i p).2, rfl⟩

theorem newKind_seam (q : seamSrc (seamDelta T v) seamEps) : NewKind T v (seamChart T v q) := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · rw [seamChart_parent T v q hlt.le]
    exact Or.inl ⟨_, parentOut_not_boundary T v q.2 hlt, rfl⟩
  · obtain ⟨a, -, -, hv⟩ := seamChart_seam_value T v q heq
    exact Or.inr (Or.inl ⟨a, hv⟩)
  · rw [seamChart_child T v q hgt.le]
    have hf := seamSrc_facts (seamDelta_lt T v) q.2
    have hR := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
    refine Or.inr (Or.inr ⟨_, childOut_not_boundary T v q.2 hgt, ?_, rfl⟩)
    change _ < ‖(childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (seamDelta T v) q).1‖
    rw [childCoord_fst_norm _ _ _ (by linarith [(abs_lt.mp hf.2.2.1).2])]
    linarith [(abs_lt.mp hf.2.2.1).2]

theorem newKind_cross (D : HalfCollarData T v) (q : crossSrc D.V (crossEps D)) : NewKind T v (crossChart D q) := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · rw [crossChart_parent D q hlt.le]
    exact Or.inl ⟨_, parent_interior D q.2 hlt, rfl⟩
  · rw [crossChart_child D q heq.ge, ← cm_seamA D q.2 heq]
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rw [crossChart_child D q hgt.le]
    have hf := cross_facts D q.2
    have hR := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
    refine Or.inr (Or.inr ⟨_, childOutL_not_boundary D q.2 hgt, ?_, rfl⟩)
    change _ < ‖(childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (seamDelta T v) q).1‖
    rw [childCoord_fst_norm _ _ _ (by linarith [(abs_lt.mp hf.2.2.1).2])]
    linarith [(abs_lt.mp hf.2.2.1).2]

theorem newKind_junction (j : Bool) (q : jSW T v j) : NewKind T v (jChart T v j q) := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨x, hx, hv⟩ := jChart_parent_interior T v j q hlt
    exact Or.inl ⟨x, hx, hv⟩
  · obtain ⟨a, -, -, hv⟩ := jChart_seam_value T v j q heq
    exact Or.inr (Or.inl ⟨a, hv⟩)
  · rw [jChart_child T v j q hgt.le]
    have hf := jSW_facts T v j q.2
    have hR := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
    refine Or.inr (Or.inr ⟨_, jChildOut_not_boundary T v j q.2 hgt, ?_, rfl⟩)
    change _ < ‖(childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (seamDelta T v) q).1‖
    rw [childCoord_fst_norm _ _ _ (by linarith [(abs_lt.mp hf.2.1).2])]
    linarith [(abs_lt.mp hf.2.1).2]

end values

/-! ### Formula transitions of the new charts with the root and `v` CP3 charts -/

section formulas

variable (T : LevelTree) (v : Vertex T 1)

/-- Root CP3 chart and the depth-0↔1 outside-arc seam chart: `parentCoord` and its IFT inverse. -/
theorem compat_root_seam (i : Option (Label (T.kinkCount 0 (T.children 0 v).1))) (S : Set Ambient)
    (hS : S ⊆ blockSrc i) :
    compatOn (fun p : S => blockIn T 0 (T.children 0 v).1
        (blockMap (T.sign 0 (T.children 0 v).1) i ⟨p, hS p.2⟩).val) (seamChart T v) ∧
      compatOn (seamChart T v) (fun p : S => blockIn T 0 (T.children 0 v).1
        (blockMap (T.sign 0 (T.children 0 v).1) i ⟨p, hS p.2⟩).val) := by
  obtain ⟨Q, hQ, hQl⟩ := parentQ T v
  have hO := parentCoord_image_open T v
  constructor
  · refine compatOn_of_pointwise Q fun p q h => ?_
    obtain ⟨him, hpc⟩ := par_seam T v rfl ⟨p, hS p.2⟩ q h
    have hpc' : (p : Ambient) = parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 q := hpc
    refine ⟨by rw [hpc']; exact hQ.contDiffAt (hO.mem_nhds ⟨q, ⟨q.2, him⟩, rfl⟩), ?_⟩
    rw [hpc', hQl q ⟨q.2, him⟩]
  · exact compatOn_of_pointwise (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2) fun q p h =>
      ⟨(contDiff_parentCoord _ _).contDiffAt, (par_seam T v rfl ⟨p, hS p.2⟩ q h.symm).2⟩

/-- Root CP3 chart and a depth-0↔1 crossing chart: `crossParentInv ∘ patchCoord` and its inverse. -/
theorem compat_root_cross (i : Option (Label (T.kinkCount 0 (T.children 0 v).1))) (S : Set Ambient)
    (hS : S ⊆ blockSrc i) (D : HalfCollarData T v) :
    compatOn (fun p : S => blockIn T 0 (T.children 0 v).1
        (blockMap (T.sign 0 (T.children 0 v).1) i ⟨p, hS p.2⟩).val) (crossChart D) ∧
      compatOn (crossChart D) (fun p : S => blockIn T 0 (T.children 0 v).1
        (blockMap (T.sign 0 (T.children 0 v).1) i ⟨p, hS p.2⟩).val) := by
  cases i with
  | none =>
    exact ⟨compatOn_of_empty fun p q h => by
        obtain ⟨-, a, ha, -⟩ := par_cross D rfl ⟨p, hS p.2⟩ q h
        exact absurd ha.symm (Option.some_ne_none a),
      compatOn_of_empty fun q p h => by
        obtain ⟨-, a, ha, -⟩ := par_cross D rfl ⟨p, hS p.2⟩ q h.symm
        exact absurd ha.symm (Option.some_ne_none a)⟩
  | some a =>
    constructor
    · refine compatOn_of_pointwise (fun p => crossParentInv (T.sign 0 (T.children 0 v).1 (T.children 0 v).2)
        D.c₁ D.c₂ (patchCoord (T.sign 0 (T.children 0 v).1) a p)) fun p q h => ?_
      obtain ⟨him, a', ha, hpc⟩ := par_cross D rfl ⟨p, hS p.2⟩ q h
      obtain rfl := Option.some.inj ha
      have hpc' : patchCoord (T.sign 0 (T.children 0 v).1) a p =
          crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) q := hpc
      have hmem : patchCoord (T.sign 0 (T.children 0 v).1) a p ∈ negImage D := ⟨q.1, ⟨q.2, him⟩, hpc'.symm⟩
      have h1 : ContDiffAt ℝ ∞ (fun x => patchCoord (T.sign 0 (T.children 0 v).1) a x) p :=
        (contDiff_patchCoord _ _).contDiffAt
      refine ⟨((contDiffOn_crossParentInvD D).contDiffAt ((isOpen_negImage D).mem_nhds hmem)).comp (p : Ambient) h1,
        ?_⟩
      change _ = crossParentInv _ _ _ (patchCoord _ _ (p : Ambient))
      rw [hpc', crossParentInv_crossParent D q.2 him.le]
    · refine compatOn_of_pointwise (fun q => patchCoordInv (T.sign 0 (T.children 0 v).1) a
        (crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) q)) fun q p h => ?_
      obtain ⟨him, a', ha, hpc⟩ := par_cross D rfl ⟨p, hS p.2⟩ q h.symm
      obtain rfl := Option.some.inj ha
      have hpc' : patchCoord (T.sign 0 (T.children 0 v).1) a p =
          crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) q := hpc
      have h1 : ContDiffAt ℝ ∞ (fun x => patchCoordInv (T.sign 0 (T.children 0 v).1) a
          (crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) x)) q :=
        (contDiff_patchCoordInv _ _).contDiffAt.comp (q : Ambient) (cda_crossParent _ him.ne)
      refine ⟨h1, ?_⟩
      rw [← hpc', patchCoordInv_patchCoord]

theorem win_seam_child {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) 1) :
    |2 * Real.pi * y - 3 * Real.pi / 2| < Real.pi / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hy
  rw [abs_lt]; constructor <;> nlinarith

theorem win_cross_child {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) :
    |2 * Real.pi * y - Real.pi / 2| < Real.pi / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hy
  rw [abs_lt]; constructor <;> nlinarith

/-- CP3 chart of `v` and the depth-0↔1 outside-arc seam chart: `childCoord` and the windowed `childInvJ`. -/
theorem compat_v_seam (b : Option (Label (T.kinkCount 1 v))) (S : Set Ambient) (hS : S ⊆ blockSrc b) :
    compatOn (fun p : S => blockIn T 1 v (blockMap (T.sign 1 v) b ⟨p, hS p.2⟩).val) (seamChart T v) ∧
      compatOn (seamChart T v) (fun p : S => blockIn T 1 v (blockMap (T.sign 1 v) b ⟨p, hS p.2⟩).val) := by
  have hδ := seamDelta_pos T v
  constructor
  · refine compatOn_of_pointwise (childInvJ (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
      (seamDelta T v) (3 * Real.pi / 2)) fun p q h => ?_
    obtain ⟨-, hp⟩ := child_seam T v ⟨p, hS p.2⟩ q h
    have hp' : (p : Ambient) = childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
        (seamDelta T v) q := hp
    have hf := seamSrc_facts (seamDelta_lt T v) q.2
    have hR := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
    have hRq : (q : ℂ × ℂ).1.im < outerRadius (T.kinkCount 1 v) := by linarith [(abs_lt.mp hf.2.2.1).2]
    have hw := win_seam_child hf.2.1
    have hdom := childCoord_mem_domJ (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
      (seamDelta T v) hw hRq
    refine ⟨by rw [hp']; exact (contDiffOn_childInvJ _ _ _ _).contDiffAt ((isOpen_childDomJ _).mem_nhds hdom), ?_⟩
    rw [hp', childInvJ_childCoord _ _ hδ (by linarith [Real.pi_pos]) hRq]
  · exact compatOn_of_pointwise (childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
      (seamDelta T v)) fun q p h => ⟨(contDiff_childCoord _ _ _).contDiffAt, (child_seam T v ⟨p, hS p.2⟩ q h.symm).2⟩

/-- CP3 chart of `v` and a depth-0↔1 crossing chart: `childCoord` and the windowed `childInvJ`. -/
theorem compat_v_cross (b : Option (Label (T.kinkCount 1 v))) (S : Set Ambient) (hS : S ⊆ blockSrc b)
    (D : HalfCollarData T v) :
    compatOn (fun p : S => blockIn T 1 v (blockMap (T.sign 1 v) b ⟨p, hS p.2⟩).val) (crossChart D) ∧
      compatOn (crossChart D) (fun p : S => blockIn T 1 v (blockMap (T.sign 1 v) b ⟨p, hS p.2⟩).val) := by
  have hδ := seamDelta_pos T v
  constructor
  · refine compatOn_of_pointwise (childInvJ (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
      (seamDelta T v) (Real.pi / 2)) fun p q h => ?_
    obtain ⟨-, hp⟩ := childcp3_cross D ⟨p, hS p.2⟩ q h
    have hp' : (p : Ambient) = childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
        (seamDelta T v) q := hp
    have hf := cross_facts D q.2
    have hR := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
    have hRq : (q : ℂ × ℂ).1.im < outerRadius (T.kinkCount 1 v) := by linarith [(abs_lt.mp hf.2.2.1).2]
    have hw := win_cross_child hf.1
    have hdom := childCoord_mem_domJ (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
      (seamDelta T v) hw hRq
    refine ⟨by rw [hp']; exact (contDiffOn_childInvJ _ _ _ _).contDiffAt ((isOpen_childDomJ _).mem_nhds hdom), ?_⟩
    rw [hp', childInvJ_childCoord _ _ hδ (by linarith [Real.pi_pos]) hRq]
  · exact compatOn_of_pointwise (childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v))
      (seamDelta T v)) fun q p h => ⟨(contDiff_childCoord _ _ _).contDiffAt, (childcp3_cross D ⟨p, hS p.2⟩ q h.symm).2⟩

/-- Root CP3 charts among themselves: the ORIGINAL `blockFamily` transitions. -/
theorem compat_root_root (i i' : Option (Label (T.kinkCount 0 (T.children 0 v).1))) (S S' : Set Ambient)
    (hS : S ⊆ blockSrc i) (hS' : S' ⊆ blockSrc i') :
    compatOn (fun p : S => blockIn T 0 (T.children 0 v).1 (blockMap (T.sign 0 (T.children 0 v).1) i ⟨p, hS p.2⟩).val)
      (fun p : S' => blockIn T 0 (T.children 0 v).1 (blockMap (T.sign 0 (T.children 0 v).1) i' ⟨p, hS' p.2⟩).val) := by
  obtain ⟨τ, hτ, he⟩ := (blockFamily (T.sign 0 (T.children 0 v).1)).trans i i'
  exact compatOn_of_pointwise τ fun p q h =>
    ⟨hτ.contDiffAt, he ⟨p, hS p.2⟩ ⟨q, hS' q.2⟩ (Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T 0 _).injective h))⟩

theorem compat_seam_seam : compatOn (seamChart T v) (seamChart T v) :=
  compatOn_of_pointwise id fun _ _ h => ⟨contDiffAt_id, congrArg Subtype.val (injective_seamChart T v h).symm⟩

theorem compat_cross_cross (D D' : HalfCollarData T v) : compatOn (crossChart D) (crossChart D') :=
  compatOn_of_pointwise id fun _ _ h => ⟨contDiffAt_id, (cross_cross_same D D' _ _ h).symm⟩

theorem compat_seam_cross (D : HalfCollarData T v) :
    compatOn (seamChart T v) (crossChart D) ∧ compatOn (crossChart D) (seamChart T v) :=
  ⟨compatOn_of_empty fun q' q h => seam_cross_empty D rfl q' q h,
    compatOn_of_empty fun q q' h => seam_cross_empty D rfl q' q h.symm⟩

end formulas

/-! ### The new charts and the ONE family on `W` -/

section family

variable (T : LevelTree) (v : Vertex T 1)

/-- The new chart kinds: root CP3 charts, the outside-arc seam chart, crossing charts, junction charts. -/
abbrev NIdx := Option (Label (T.kinkCount 0 (T.children 0 v).1)) ⊕ Unit ⊕ LCentre T v ⊕ Bool

def nSrc0 : NIdx T v → Set Ambient
  | Sum.inl i => blockSrc i
  | Sum.inr (Sum.inl _) => seamSrc (seamDelta T v) seamEps
  | Sum.inr (Sum.inr (Sum.inl c)) => crossSrc (lcData c).V (crossEps (lcData c))
  | Sum.inr (Sum.inr (Sum.inr j)) => jSW T v j

def nMap0 : ∀ n : NIdx T v, nSrc0 T v n → BlockUnion T
  | Sum.inl i, p => blockIn T 0 (T.children 0 v).1 (blockMap (T.sign 0 (T.children 0 v).1) i p).val
  | Sum.inr (Sum.inl _), q => seamChart T v q
  | Sum.inr (Sum.inr (Sum.inl c)), q => crossChart (lcData c) q
  | Sum.inr (Sum.inr (Sum.inr j)), q => jChart T v j q

theorem isOpen_nSrc0 (n : NIdx T v) : IsOpen (nSrc0 T v n) := by
  rcases n with i | _ | c | j
  · exact (blockFamily (T.sign 0 (T.children 0 v).1)).isOpen_src i
  · exact isOpen_seamSrc _ _
  · exact isOpen_crossSrc (lcData c).hV _
  · exact isOpen_jSrc _ _ _

theorem isOpenEmbedding_nMap0 (n : NIdx T v) : IsOpenEmbedding (nMap0 T v n) := by
  rcases n with i | _ | c | j
  · have hf : IsOpenEmbedding (Subtype.val ∘ blockMap (T.sign 0 (T.children 0 v).1) i) :=
      (isOpen_blockInterior _).isOpenEmbedding_subtypeVal.comp ((blockFamily _).emb i)
    refine ⟨(DistinguishedTorus.isEmbedding_blockIn T 0 _).comp hf.isEmbedding, ?_⟩
    change IsOpen (range (blockIn T 0 (T.children 0 v).1 ∘ (Subtype.val ∘ blockMap _ i)))
    rw [range_comp]
    exact isOpen_blockIn_zero_image T v _ hf.isOpen_range (by rintro _ ⟨p, rfl⟩; exact (blockMap _ i p).2)
  · exact isOpenEmbedding_seamChart T v
  · exact isOpenEmbedding_crossChart _
  · exact isOpenEmbedding_jChart T v j

theorem nMap0_prefix (n : NIdx T v) (p : nSrc0 T v n) : nMap0 T v n p ∈ threeStagePrefix T := by
  rcases n with i | _ | c | j
  · exact blockIn_zero_mem_prefix T _ _
  · change seamChart T v p ∈ _
    by_cases h0 : 0 ≤ (p : ℂ × ℂ).1.im
    · rw [seamChart_child T v p h0]; exact blockIn_one_mem_prefix T v _
    · rw [seamChart_parent T v p (not_le.mp h0).le]; exact blockIn_zero_mem_prefix T _ _
  · change crossChart (lcData c) p ∈ _
    by_cases h0 : 0 ≤ (p : ℂ × ℂ).1.im
    · rw [crossChart_child _ p h0]; exact blockIn_one_mem_prefix T v _
    · rw [crossChart_parent _ p (not_le.mp h0).le]; exact blockIn_zero_mem_prefix T _ _
  · exact jChart_mem_prefix T v j p

theorem nMap0_newKind (n : NIdx T v) (p : nSrc0 T v n) : NewKind T v (nMap0 T v n p) := by
  rcases n with i | _ | c | j
  · exact newKind_root i p
  · exact newKind_seam p
  · exact newKind_cross _ p
  · exact newKind_junction j p

/-- The source restricted to the complement of the closed ORIGINAL low spine. -/
def nRsrc (n : NIdx T v) : Set Ambient := {q | ∃ hq : q ∈ nSrc0 T v n, nMap0 T v n ⟨q, hq⟩ ∉ lowSpine T}

theorem nRsrc_sub (n : NIdx T v) : nRsrc T v n ⊆ nSrc0 T v n := fun _ hq => hq.1

theorem nRsrc_spec (n : NIdx T v) (q : nRsrc T v n) : nMap0 T v n ⟨q, nRsrc_sub T v n q.2⟩ ∉ lowSpine T := by
  obtain ⟨hq, h⟩ := q.2
  exact h

theorem isOpen_nRsrc (n : NIdx T v) : IsOpen (nRsrc T v n) := by
  have he : nRsrc T v n = Subtype.val '' (nMap0 T v n ⁻¹' (lowSpine T)ᶜ) := by
    ext q
    constructor
    · rintro ⟨hq, h⟩; exact ⟨⟨q, hq⟩, h, rfl⟩
    · rintro ⟨⟨q, hq⟩, h, rfl⟩; exact ⟨hq, h⟩
  rw [he]
  exact (isOpen_nSrc0 T v n).isOpenMap_subtype_val _
    ((ThreeStageSmoothAtlas.isClosed_lowSpine T).isOpen_compl.preimage (isOpenEmbedding_nMap0 T v n).continuous)

def nMapR (n : NIdx T v) (q : nRsrc T v n) : BlockUnion T := nMap0 T v n ⟨q, nRsrc_sub T v n q.2⟩

theorem isOpenEmbedding_nMapR (n : NIdx T v) : IsOpenEmbedding (nMapR T v n) := by
  have hi : IsEmbedding (fun q : nRsrc T v n => (⟨q, nRsrc_sub T v n q.2⟩ : nSrc0 T v n)) :=
    IsEmbedding.inclusion (nRsrc_sub T v n)
  refine ⟨(isOpenEmbedding_nMap0 T v n).isEmbedding.comp hi, ?_⟩
  have hr : range (nMapR T v n) = range (nMap0 T v n) ∩ (lowSpine T)ᶜ := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨⟨_, rfl⟩, nRsrc_spec T v n q⟩
    · rintro ⟨⟨p, rfl⟩, h⟩; exact ⟨⟨p, p.2, h⟩, rfl⟩
  rw [hr]
  exact (isOpenEmbedding_nMap0 T v n).isOpen_range.inter (ThreeStageSmoothAtlas.isClosed_lowSpine T).isOpen_compl

abbrev NIndex := {n : NIdx T v // (nRsrc T v n).Nonempty}

/-- **The ONE footprint `W`**: the old seam footprint `saSet T v` and the ranges of the new charts. -/
def ieSet : Set (ThreeStageLowSpineComplement T) :=
  saSet T v ∪ {x | ∃ n : NIdx T v, ∃ p, x.val = nMap0 T v n p}

theorem isOpen_ieSet : IsOpen (ieSet T v) := by
  refine (isOpen_saSet T v).union ?_
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨n, p, hx⟩
  exact ⟨Subtype.val ⁻¹' range (nMap0 T v n), fun y ⟨p', hp'⟩ => ⟨n, p', hp'.symm⟩,
    (isOpenEmbedding_nMap0 T v n).isOpen_range.preimage continuous_subtype_val, ⟨p, hx.symm⟩⟩

abbrev FIndex := SIndex T v ⊕ NIndex T v

def fSrc : FIndex T v → Set Ambient
  | Sum.inl i => saSrc T v i
  | Sum.inr n => nRsrc T v n.1

def fMap : ∀ a : FIndex T v, fSrc T v a → ieSet T v
  | Sum.inl i, p => ⟨(saMap T v i p : ThreeStageLowSpineComplement T), Or.inl (saMap T v i p).2⟩
  | Sum.inr n, q => ⟨⟨nMapR T v n.1 q, nMap0_prefix T v n.1 _, nRsrc_spec T v n.1 q⟩, Or.inr ⟨n.1, _, rfl⟩⟩

abbrev fVal (x : ieSet T v) : BlockUnion T := ((x : ThreeStageLowSpineComplement T) : BlockUnion T)

theorem isOpenEmbedding_saVal (i : SIndex T v) :
    IsOpenEmbedding (fun p : saSrc T v i => saVal T v (saMap T v i p)) := by
  rcases i with i | k
  · exact isOpenEmbedding_lasVal T v i
  · exact ThreeStageSmoothAtlas.isOpenEmbedding_jChart T k.1.1 k.2

theorem compatOn_mono {S₁ S₂ S₁' S₂' : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X} (h₁ : S₁' ⊆ S₁)
    (h₂ : S₂' ⊆ S₂) (h : compatOn f g) :
    compatOn (fun p : S₁' => f ⟨p, h₁ p.2⟩) (fun q : S₂' => g ⟨q, h₂ q.2⟩) := by
  obtain ⟨τ, hτ, he⟩ := h
  refine ⟨τ, hτ.mono ?_, fun p q hpq => he _ _ hpq⟩
  rintro p ⟨hp, q, hq⟩
  exact ⟨h₁ hp, ⟨q, h₂ q.2⟩, hq⟩

theorem fam_trans_of_compat {a b : FIndex T v}
    (h : compatOn (fun p : fSrc T v a => fVal T v (fMap T v a p)) (fun q : fSrc T v b => fVal T v (fMap T v b q))) :
    ∃ τ : Ambient → Ambient, ContDiffOn ℝ ∞ τ (overlapDom (fMap T v) a b) ∧
      ∀ (p : fSrc T v a) (q : fSrc T v b), fMap T v a p = fMap T v b q → (q : Ambient) = τ p := by
  obtain ⟨τ, hτ, he⟩ := h
  refine ⟨τ, hτ.mono ?_, fun p q hpq => he p q (congrArg (fVal T v) hpq)⟩
  rintro p ⟨hp, q, hq⟩
  exact ⟨hp, q, congrArg (fVal T v) hq⟩

/-- Old charts and new charts: formulas with the CP3 charts of `v`, empty otherwise (kinds). -/
theorem compat_old_new (i : SIndex T v) (n : NIdx T v) :
    compatOn (fun p : saSrc T v i => saVal T v (saMap T v i p)) (nMap0 T v n) ∧
      compatOn (nMap0 T v n) (fun p : saSrc T v i => saVal T v (saMap T v i p)) := by
  have hempty : (∀ p, OldKind T v (saVal T v (saMap T v i p))) →
      compatOn (fun p : saSrc T v i => saVal T v (saMap T v i p)) (nMap0 T v n) ∧
        compatOn (nMap0 T v n) (fun p : saSrc T v i => saVal T v (saMap T v i p)) := fun ho =>
    ⟨compatOn_of_empty fun p q h => old_new_ne T v (ho p) (h ▸ nMap0_newKind T v n q),
      compatOn_of_empty fun q p h => old_new_ne T v (ho p) (h ▸ nMap0_newKind T v n q)⟩
  rcases i with ((⟨wi, hwi⟩ | ⟨⟨u, hu⟩, b⟩ | ws) | ⟨w', c⟩) | ⟨wj, jj⟩
  · rcases n with i0 | _ | c | j
    · exact ⟨compatOn_of_empty fun p q h =>
          child_ne_parent T v rfl _ _ (blockMap _ i0 q).2 h,
        compatOn_of_empty fun q p h => child_ne_parent T v rfl _ _ (blockMap _ i0 q).2 h.symm⟩
    · exact compat_v_seam T v wi (wSrc T v wi) (wSrc_sub T v wi)
    · exact compat_v_cross T v wi (wSrc T v wi) (wSrc_sub T v wi) (lcData c)
    · have h := compat_child T v j wi
      exact ⟨compatOn_mono (wSrc_sub T v wi) subset_rfl h.1, compatOn_mono subset_rfl (wSrc_sub T v wi) h.2⟩
  · exact hempty fun p => Or.inl ⟨u, hu, _, rfl⟩
  · exact hempty fun p => oldKind_seam ws p
  · exact hempty fun p => oldKind_crossD w'.2 _ p
  · exact hempty fun p => oldKind_junction wj jj p

/-- New charts among themselves. -/
theorem compat_new_new (n n' : NIdx T v) : compatOn (nMap0 T v n) (nMap0 T v n') := by
  rcases n with i | _ | c | j <;> rcases n' with i' | _ | c' | j'
  · exact compat_root_root T v i i' _ _ subset_rfl subset_rfl
  · exact (compat_root_seam T v i _ subset_rfl).1
  · exact (compat_root_cross T v i _ subset_rfl (lcData c')).1
  · exact (compat_par T v j' i _ subset_rfl).1
  · exact (compat_root_seam T v i' _ subset_rfl).2
  · exact compat_seam_seam T v
  · exact (compat_seam_cross T v (lcData c')).1
  · exact compat_sj T v j'
  · exact (compat_root_cross T v i' _ subset_rfl (lcData c)).2
  · exact (compat_seam_cross T v (lcData c)).2
  · exact compat_cross_cross T v _ _
  · exact compat_xj T v j' (lcData c)
  · exact (compat_par T v j i' _ subset_rfl).2
  · exact compat_js T v j
  · exact compat_jx T v j (lcData c')
  · exact compat_jj T v j j'

/-- **The ONE family**: the old seam-atlas charts and the new depth-0 and depth-0↔1 charts. -/
theorem ieFamily : LocalFamily (fSrc T v) (fMap T v) where
  isOpen_src a := by
    rcases a with i | n
    · exact (saFamily T v).isOpen_src i
    · exact isOpen_nRsrc T v n.1
  nonempty a := by
    rcases a with i | n
    · exact (saFamily T v).nonempty i
    · exact n.2.to_subtype
  emb a := by
    rcases a with i | n
    · exact isOpenEmbedding_liftS T _ _ _ (isOpenEmbedding_saVal T v i) (fun p => rfl)
    · exact isOpenEmbedding_liftS T _ _ _ (isOpenEmbedding_nMapR T v n.1) (fun q => rfl)
  cover x := by
    obtain ⟨y, hy⟩ := x
    rcases hy with hs | ⟨n, p, hp⟩
    · obtain ⟨i, p, hp⟩ := (saFamily T v).cover ⟨y, hs⟩
      exact ⟨Sum.inl i, p, Subtype.ext (congrArg (fun z : saSet T v => (z : ThreeStageLowSpineComplement T)) hp)⟩
    · have hns : nMap0 T v n p ∉ lowSpine T := hp ▸ y.2.2
      have hq : (p : Ambient) ∈ nRsrc T v n := ⟨p.2, hns⟩
      exact ⟨Sum.inr ⟨n, ⟨_, hq⟩⟩, ⟨_, hq⟩, Subtype.ext (Subtype.ext hp.symm)⟩
  trans a b := by
    rcases a with i | n <;> rcases b with i' | n'
    · obtain ⟨τ, hτ, he⟩ := (saFamily T v).trans i i'
      have hrel : ∀ (p : fSrc T v (Sum.inl i)) (q : fSrc T v (Sum.inl i')),
          fVal T v (fMap T v _ p) = fVal T v (fMap T v _ q) → saMap T v i p = saMap T v i' q :=
        fun p q h => Subtype.ext (Subtype.ext h)
      refine ⟨τ, hτ.mono ?_, fun p q h => he p q (hrel p q (congrArg (fVal T v) h))⟩
      rintro p ⟨hp, q, hq⟩
      exact ⟨hp, q, (hrel ⟨p, hp⟩ q (congrArg (fVal T v) hq).symm).symm⟩
    · exact fam_trans_of_compat T v (compatOn_mono subset_rfl (nRsrc_sub T v n'.1) (compat_old_new T v i n'.1).1)
    · exact fam_trans_of_compat T v (compatOn_mono (nRsrc_sub T v n.1) subset_rfl (compat_old_new T v i' n.1).2)
    · exact fam_trans_of_compat T v
        (compatOn_mono (nRsrc_sub T v n.1) (nRsrc_sub T v n'.1) (compat_new_new T v n.1 n'.1))

end family

/-! ### Coverage, the smooth inclusion of the old atlas, the SAME marked charts -/

section final

variable (T : LevelTree) (v : Vertex T 1)

/-- **The explicit incoming footprint is covered**:
- `saSet` by the old charts;
- non-boundary root points by the root CP3 charts;
- every ORIGINAL incoming corrected seam point (`‖n‖ < normalRadius`), at every circle parameter, by the depth-0↔1
  junction charts (`τ = 0 ≡ 1`, `1/2`), crossing charts (`τ ∈ (0, 1/2)`) and the outside-arc seam chart
  (`τ ∈ (1/2, 1)`). -/
theorem footprint_sub : ActualSameSeamMeridianNextSpec.explicitIncomingFootprint T v ⊆ ieSet T v := by
  rintro x ((hs | ⟨p, hp, hx⟩) | ⟨a, ha, hx⟩)
  · exact Or.inl hs
  · obtain ⟨i, q, hq⟩ := (blockFamily (T.sign 0 (T.children 0 v).1)).cover ⟨p, hp⟩
    refine Or.inr ⟨Sum.inl i, q, ?_⟩
    rw [hx]
    change _ = blockIn T 0 _ (blockMap _ i q).val
    rw [hq]
  · obtain ⟨τ, hτ, hτa⟩ : ∃ τ ∈ Ico (0 : ℝ) 1,
        a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm (τ : loopCircle) := by
      set y := FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v) a.1 with hy
      refine ⟨(AddCircle.equivIco 1 0 y : ℝ), by simpa using (AddCircle.equivIco 1 0 y).2, ?_⟩
      rw [show (((AddCircle.equivIco 1 0 y : ℝ)) : loopCircle) = y from (AddCircle.equivIco 1 0).symm_apply_apply y, hy]
      exact ((FiniteOuterCoordinates.circleCoordinate _).symm_apply_apply a.1).symm
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · obtain ⟨q, hq⟩ := jChart_cover T v false a ha (by rw [hτa, ← h0]; rfl)
      exact Or.inr ⟨Sum.inr (Sum.inr (Sum.inr false)), q, hx.trans hq.symm⟩
    rcases lt_trichotomy τ (1 / 2) with h1 | h1 | h1
    · have hδ := seamDelta_pos T v
      have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
      have hn : ‖(seamDelta T v / normalRadius) • (a.2 : ℂ)‖ < seamDelta T v := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hδ hnR).le]
        calc seamDelta T v / normalRadius * ‖(a.2 : ℂ)‖ < seamDelta T v / normalRadius * normalRadius :=
              mul_lt_mul_of_pos_left ha (div_pos hδ hnR)
          _ = seamDelta T v := div_mul_cancel₀ _ hnR.ne'
      let c : LCentre T v := ⟨(τ, (seamDelta T v / normalRadius) • (a.2 : ℂ)), ⟨h0, h1⟩, hn⟩
      have hq := centre_mem c
      have him : (((c.1.1 : ℂ), c.1.2) : ℂ × ℂ).1.im = 0 := Complex.ofReal_im _
      have hA : seamA (lcData c) hq = a := by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change (FiniteOuterCoordinates.circleCoordinate _).symm ((((τ : ℂ)).re : ℝ) : loopCircle) = a.1
          rw [Complex.ofReal_re, hτa]
        · change (normalRadius / seamDelta T v) • ((seamDelta T v / normalRadius) • (a.2 : ℂ)) = a.2
          rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul]
      refine Or.inr ⟨Sum.inr (Sum.inr (Sum.inl c)), ⟨_, hq⟩, ?_⟩
      rw [hx]
      change _ = crossChart (lcData c) ⟨_, hq⟩
      rw [crossChart_child (lcData c) ⟨_, hq⟩ him.ge, ← cm_seamA (lcData c) hq him, hA]
    · obtain ⟨q, hq⟩ := jChart_cover T v true a ha (by rw [hτa, h1]; rfl)
      exact Or.inr ⟨Sum.inr (Sum.inr (Sum.inr true)), q, hx.trans hq.symm⟩
    · obtain ⟨q, hq⟩ := seamChart_cover T v a ha ⟨τ, ⟨h1, hτ.2⟩, hτa⟩
      exact Or.inr ⟨Sum.inr (Sum.inl ()), q, hx.trans hq.symm⟩

/-- **The old seam atlas sits smoothly in the new one.** On the target of each old chart `φ` the inclusion is
`ψ ∘ φ⁻¹`, where `ψ` is the SAME chart in the new family. -/
theorem incl_smooth (hsub : saSet T v ⊆ ieSet T v) :
    letI := lChartedSpace (ieFamily T v)
    letI := lChartedSpace (saFamily T v)
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x : saSet T v => (⟨x.val, hsub x.property⟩ : ieSet T v)) := by
  let := lChartedSpace (ieFamily T v)
  let := lChartedSpace (saFamily T v)
  intro x
  obtain ⟨i, p, hp⟩ := (saFamily T v).cover x
  set φ := lChartDiffeo (saFamily T v) i with hφ
  set ψ := lChartDiffeo (ieFamily T v) (Sum.inl i) with hψ
  have htarget : φ.toPartialEquiv.target = range (saMap T v i) := lAmbChart_source (saFamily T v) i
  have hsrcψ : ψ.toPartialEquiv.source = saSrc T v i := lChartDiffeo_source (ieFamily T v) (Sum.inl i)
  have hsrcφ : φ.toPartialEquiv.source = saSrc T v i := lChartDiffeo_source (saFamily T v) i
  have hx : x ∈ φ.toPartialEquiv.target := by rw [htarget]; exact ⟨p, hp⟩
  have hmaps : MapsTo φ.toPartialEquiv.symm φ.toPartialEquiv.target ψ.toPartialEquiv.source := by
    intro y hy
    rw [hsrcψ, ← hsrcφ]
    exact φ.toPartialEquiv.map_target hy
  have heq : ∀ y ∈ φ.toPartialEquiv.target,
      ψ.toPartialEquiv (φ.toPartialEquiv.symm y) = (⟨y.val, hsub y.property⟩ : ieSet T v) := by
    intro y hy
    rw [htarget] at hy
    obtain ⟨p', rfl⟩ := hy
    have h1 : φ.toPartialEquiv.symm (saMap T v i p') = (p' : Ambient) := lAmbChart_apply (saFamily T v) i p'
    rw [h1, hψ, lChartDiffeo_apply (ieFamily T v) (Sum.inl i) _ p'.2]
    rfl
  have hOn := (ψ.contMDiffOn_toFun.comp φ.contMDiffOn_invFun hmaps).congr fun y hy => (heq y hy).symm
  exact hOn.contMDiffAt (φ.open_target.mem_nhds hx)

/-- The SAME CP4 marked chart, now a chart of the new atlas. -/
def ieMarkedChart (hT : CoreCassonTarget.NoTerminalVertices T) (k : Fin (T.kinkCount 1 v)) :
    @PartialDiffeomorph ℝ _ Ambient _ _ InteriorHalfSpace.E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient)
      (𝓡∂ 4) Ambient _ _ (ieSet T v) _ (lChartedSpace (ieFamily T v)) ∞ :=
  letI := lChartedSpace (ieFamily T v)
  haveI := lIsManifold (ieFamily T v)
  { toPartialEquiv := (markPE (T.sign 1 v k) (center ((k, true) : Label _))).trans
      (lChartDiffeo (ieFamily T v) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).toPartialEquiv
    open_source := by
      rw [PartialEquiv.trans_source]
      exact (contDiffOn_markFwd _ _).continuousOn.isOpen_inter_preimage (isOpen_annulus _)
        (lChartDiffeo (ieFamily T v) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).open_source
    open_target := by
      rw [PartialEquiv.trans_target]
      exact (lChartDiffeo (ieFamily T v)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
        (lChartDiffeo (ieFamily T v) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).open_target
          (isOpen_markTarget _ _)
    contMDiffOn_toFun := by
      have hμ : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markFwd (T.sign 1 v k) (center ((k, true) : Label _)))
          (annulus (TorusNeighborhood.collarWidth / 2)) := (contDiffOn_markFwd _ _).contMDiffOn
      exact (lChartDiffeo (ieFamily T v)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).contMDiffOn_toFun.comp
        (hμ.mono inter_subset_left) (fun p hp => hp.2)
    contMDiffOn_invFun := by
      have hν : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markInv (T.sign 1 v k) (center ((k, true) : Label _)))
          (markTarget (T.sign 1 v k) (center ((k, true) : Label _))) :=
        ((contDiffOn_markInv _ _).mono (fun q hq => ⟨hq.1, hq.2.1⟩)).contMDiffOn
      exact hν.comp ((lChartDiffeo (ieFamily T v)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).contMDiffOn_invFun.mono inter_subset_left)
        (fun q hq => hq.2) }

end final

end Poincare4D.ThreeStageSmoothAtlas.Incoming

namespace Poincare4D.ActualSameSeamMeridianNextSpec

open Set Topology
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- **The frozen `explicitIncomingAtlasTarget`.** -/
theorem explicitIncomingAtlas_holds : explicitIncomingAtlasTarget := by
  intro T hT v
  let h := ieFamily T v
  let := lChartedSpace h
  refine ⟨ieSet T v, isOpen_ieSet T v, footprint_sub T v, subset_union_left, lChartedSpace h, lIsManifold h,
    lIsInteriorPoint h, incl_smooth T v subset_union_left, fun k => ⟨ieMarkedChart T v hT k, ?_, ?_⟩⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    change markFwd _ _ p ∈
      (lChartDiffeo h (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).toPartialEquiv.source
    rw [lChartDiffeo_source]
    exact markFwd_wSrc T v hT k hp
  · intro p hp
    change fVal T v ((lChartDiffeo h (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).toPartialEquiv
      (markFwd _ _ p)) = _
    rw [lChartDiffeo_apply h (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k))))) _
      (markFwd_wSrc T v hT k hp)]
    exact gMap_markFwd T v k hp

end Poincare4D.ActualSameSeamMeridianNextSpec
