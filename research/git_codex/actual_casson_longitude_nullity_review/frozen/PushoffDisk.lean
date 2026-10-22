import ChildTorus
import DifferentialGeometry.Topology.Homotopy.SphereFilling

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L4c, part 2: the corrected parallel bounds a pushoff disk

This is an intermediate step of L4c, not a frozen target.

**Statement (`correctedParallel_null`).** For every depth-1 vertex `v` and every starting parameter `θ₀`,
the child's corrected parallel `θ ↦ correctedMark (bdry θ₀ θ, meridianRadius)` is null in `T₃ − C₁₋₂`.

**The disk.** Push the child's source disk off its core with the actual joint pushoff, but with a normal
field `meridianRadius · ∏ₐ ((x - cₐ)/|x - cₐ|)^{eₐ}`. It has winding `eₐ = -ε` at each of the `2m` hole
centres `cₐ`, where `ε` is the sign of the kink of the hole.
- **Off the centres.** The field is nonzero, so the pushoff avoids the child core (`pushOff_mem`, via the
  existing `pushOff_eq_core_iff`).
- **Hole loops.** On the boundary circle of hole `a = (j, b)` the pushoff is a sheet point of the local
  plumbing at kink `j` (`pushOff_eq_sheet`). Shrinking the other factors to their value at the centre
  and moving the radii onto the face-B torus (`holeHomotopy`) turns it into a face-B torus line:
  - `(1, -ε)` for `b = false`;
  - `(-ε, 1)` twisted by `planeTwist` for `b = true`.
  Both have slope `±(-ε, 1)`, so they are null by the L4c part 1 local nullity (`holeLoop_null`).
- **Pasting.** The fillings of the hole loops (`exists_continuous_closedBall_of_nullhomotopic`) are pasted
  to the outer field pushoff over the actual closed piece cover of the source disk (`pushDisk`).

**The boundary.** On the outer circle the pushoff is the outer mark with normal
`meridianRadius · fieldAt 1`. Sliding the centres to the origin (`boundaryHomotopy`, through `fieldAt t`,
nonzero since `|b| = R > |t cₐ|`) turns it into `meridianRadius · φ^{Σₐ eₐ}`. Since
`Σₐ eₐ = -2 Σⱼ εⱼ = correction` (`holeExp_sum`), this is exactly the corrected parallel.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)

variable {n : ℕ}

/-! ### The normal field with winding `-ε` at each hole centre -/

/-- The winding of the field at the hole centre `a`: minus the kink sign. -/
def holeExp (sign : Fin n → Bool) (a : Label n) : ℤ := -epsZ (sign a.1)

theorem holeExp_cases (sign : Fin n → Bool) (a : Label n) : holeExp sign a = 1 ∨ holeExp sign a = -1 := by
  unfold holeExp epsZ
  cases sign a.1 <;> simp

/-- The unit direction from `c` to `x` (zero at `x = c`). -/
def unitAt (c x : Plane) : Plane := (x - c) / ((‖x - c‖ : ℝ) : ℂ)

theorem norm_unitAt {c x : Plane} (h : x ≠ c) : ‖unitAt c x‖ = 1 := by
  unfold unitAt
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

theorem norm_unitAt_zpow_le (c x : Plane) (e : ℤ) (he : e = 1 ∨ e = -1) : ‖unitAt c x ^ e‖ ≤ 1 := by
  by_cases h : x = c
  · rcases he with rfl | rfl <;> simp [unitAt, h]
  · rw [norm_zpow, norm_unitAt h, one_zpow]

/-- The product field `∏ₐ ((x - s cₐ)/|x - s cₐ|)^{eₐ}`. At `s = 1` it has winding `eₐ` at each hole
centre. At `s = 0` all centres sit at the origin. -/
def fieldAt (sign : Fin n → Bool) (s : ℝ) (x : Plane) : Plane :=
  ∏ a : Label n, unitAt (s • center a) x ^ holeExp sign a

theorem norm_fieldAt_le (sign : Fin n → Bool) (s : ℝ) (x : Plane) : ‖fieldAt sign s x‖ ≤ 1 := by
  unfold fieldAt
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun a _ => norm_unitAt_zpow_le _ _ _ (holeExp_cases sign a))

theorem norm_fieldAt (sign : Fin n → Bool) (s : ℝ) (x : Plane) (h : ∀ a : Label n, x ≠ s • center a) :
    ‖fieldAt sign s x‖ = 1 := by
  unfold fieldAt
  rw [norm_prod]
  exact Finset.prod_eq_one (fun a _ => by rw [norm_zpow, norm_unitAt (h a), one_zpow])

theorem fieldAt_ne_zero (sign : Fin n → Bool) (s : ℝ) (x : Plane) (h : ∀ a : Label n, x ≠ s • center a) :
    fieldAt sign s x ≠ 0 := by
  intro h0
  have := norm_fieldAt sign s x h
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- The pushoff normal: `meridianRadius` times the field. -/
def fieldN (sign : Fin n → Bool) (s : ℝ) (x : Plane) : GlobalPlumbingPushOff.NormalDisk :=
  ⟨meridianRadius • fieldAt sign s x, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg meridianRadius_pos.le]
    have h := norm_fieldAt_le sign s x
    have hm : meridianRadius ≤ normalRadius := by norm_num [meridianRadius, normalRadius]
    nlinarith [meridianRadius_pos]⟩

theorem fieldN_ne_zero (sign : Fin n → Bool) (s : ℝ) (x : Plane) (h : ∀ a : Label n, x ≠ s • center a) :
    ((fieldN sign s x : GlobalPlumbingPushOff.NormalDisk) : Plane) ≠ 0 :=
  smul_ne_zero meridianRadius_pos.ne' (fieldAt_ne_zero sign s x h)

/-- Where the joint field is defined. -/
def goodSet (n : ℕ) : Set (ℝ × Plane) := {p | ∀ a : Label n, p.2 ≠ p.1 • center a}

theorem continuousOn_unitAt (c : ℝ × Plane → Plane) (hc : Continuous c) (S : Set (ℝ × Plane))
    (hS : ∀ p ∈ S, p.2 ≠ c p) : ContinuousOn (fun p : ℝ × Plane => unitAt (c p) p.2) S := by
  unfold unitAt
  apply ContinuousOn.div (continuous_snd.sub hc).continuousOn
    (Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_snd.sub hc))).continuousOn
  intro p hp
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hS p hp)))

theorem continuousOn_fieldAt (sign : Fin n → Bool) :
    ContinuousOn (fun p : ℝ × Plane => fieldAt sign p.1 p.2) (goodSet n) := by
  unfold fieldAt
  apply continuousOn_finsetProd
  intro a _
  have hg : ∀ p ∈ goodSet n, p.2 ≠ p.1 • center a := fun p hp => (show ∀ a : Label n, p.2 ≠ p.1 • center a from hp) a
  apply ContinuousOn.zpow₀ (continuousOn_unitAt (fun p => p.1 • center a) (by fun_prop) _ hg)
  intro p hp
  left
  intro h0
  have := norm_unitAt (hg p hp)
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-! ### Pushoff points and sheet points of the child block -/

/-- A pushoff point with nonzero normal, off the hole centres, lies in `T₃ − C₁₋₂`. -/
theorem pushOff_mem (T : LevelTree) (v : Vertex T 1) (w : GlobalPlumbingPushOff.NormalDisk)
    (hw : (w : Plane) ≠ 0) (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v))
    (hx : ∀ a : Label (T.kinkCount 1 v), (x : Plane) ≠ center a) :
    blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) w x) ∈ threeStagePrefix T \ lowSpine T := by
  apply child_mem
  rw [← FiniteKinkRetraction.range_coreDisk]
  rintro ⟨y, hy⟩
  obtain ⟨a, rfl, -⟩ := (FiniteNormalPushOff.pushOff_eq_core_iff _ w hw x y).mp hy.symm
  exact hx a rfl

/-- Realization coordinates of a local sheet point. -/
def sheetAmbient (negative b : Bool) (z w : Plane) : KinkyPlumbing.Ambient :=
  if b then KinkyPlumbing.signedSwap negative (z, w) else (z, w)

/-- The cross condition on the two coordinates. -/
def CrossR (z w : Plane) : Prop :=
  (‖z‖ ≤ portRadius ∧ ‖w‖ ≤ normalRadius) ∨ (‖z‖ ≤ normalRadius ∧ ‖w‖ ≤ portRadius)

theorem sheetAmbient_mem (negative b : Bool) {z w : Plane} (h : CrossR z w) :
    sheetAmbient negative b z w ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  cases b
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · simp only [sheetAmbient, ↓reduceIte, KinkyPlumbing.signedSwap_apply]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by rw [norm_planeTwist]; exact h2, by rw [norm_planeTwist]; exact h1⟩
    · exact Or.inl ⟨by rw [norm_planeTwist]; exact h2, by rw [norm_planeTwist]; exact h1⟩

/-- The child-block point of the local sheet `b` at kink `j` with coordinates `(z, w)`. -/
def sheetPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool)
    (p : {q : Plane × Plane // CrossR q.1 q.2}) : BlockUnion T :=
  blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
    ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).symm
      ⟨sheetAmbient (T.sign 1 v j) b p.1.1 p.1.2, sheetAmbient_mem _ _ p.2⟩))

theorem continuous_sheetPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool) :
    Continuous (sheetPoint T v j b) := by
  unfold sheetPoint
  apply (blockIn T 1 v).continuous.comp
  apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ j).continuous.comp
  apply (KinkyPlumbing.closedPlumbingHomeomorph _ _).symm.continuous.comp
  apply Continuous.subtype_mk
  cases b
  · exact continuous_subtype_val
  · exact (KinkyPlumbing.signedSwap _).continuous.comp continuous_subtype_val

theorem sheetPoint_mem (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool)
    (p : {q : Plane × Plane // CrossR q.1 q.2}) (hz : p.1.1 ≠ 0) (hw : p.1.2 ≠ 0) :
    sheetPoint T v j b p ∈ threeStagePrefix T \ lowSpine T := by
  apply child_mem
  have hr : KinkyPlumbing.closedRealization (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).symm
        ⟨sheetAmbient (T.sign 1 v j) b p.1.1 p.1.2, sheetAmbient_mem _ _ p.2⟩) =
      sheetAmbient (T.sign 1 v j) b p.1.1 p.1.2 :=
    congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)
  apply local_not_core <;> rw [hr] <;> cases b
  · exact hz
  · simp only [sheetAmbient, ↓reduceIte, KinkyPlumbing.signedSwap_apply]
    exact fun h => hw ((KinkyPlumbing.planeTwist _).map_eq_zero_iff.mp h)
  · exact hw
  · simp only [sheetAmbient, ↓reduceIte, KinkyPlumbing.signedSwap_apply]
    exact fun h => hz ((KinkyPlumbing.planeTwist _).map_eq_zero_iff.mp h)

/-- A pushoff point in a hole piece is the sheet point with coordinates `(x - c, w)`. -/
theorem pushOff_eq_sheet (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool)
    (w : GlobalPlumbingPushOff.NormalDisk) (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v))
    (hx : x ∈ FiniteKinkCore.holePiece (j, b)) (h : CrossR ((x : Plane) - center (j, b)) (w : Plane)) :
    blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) w x) =
      sheetPoint T v j b ⟨((x : Plane) - center (j, b), (w : Plane)), h⟩ := by
  rw [FiniteNormalPushOff.pushOff_on_holePiece (T.sign 1 v) (j, b) w ⟨x, hx⟩]
  unfold sheetPoint FiniteNormalPushOff.holePush
  congr 2
  apply (KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change KinkyPlumbing.closedRealization _ _ (GlobalPlumbingPushOff.localSheet _ b _ w) = _
  rw [GlobalPlumbingPushOff.localSheet_realization]
  rfl

/-! ### Hole geometry -/

theorem norm_center_le (a : Label n) : ‖center a‖ ≤ 4 * (n : ℝ) - 3 := by
  have hk : (a.1 : ℝ) + 1 ≤ n := by exact_mod_cast a.1.isLt
  have hk0 : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg _
  rw [FiniteKinkPorts.center, Complex.norm_real, Real.norm_eq_abs, FiniteKinkPorts.centerReal]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem hole_ball_subset (a : Label n) {y : Plane} (hy : dist y (center a) ≤ portRadius) :
    ‖y‖ ≤ outerRadius n := by
  have h1 := norm_center_le a
  have h2 : ‖y‖ ≤ ‖center a‖ + dist y (center a) := by
    rw [dist_eq_norm]
    have := norm_add_le (y - center a) (center a)
    rw [sub_add_cancel] at this
    linarith
  have hp : portRadius = 1 / 4 := by norm_num [portRadius]
  have hR : outerRadius n = 4 * ((n : ℝ) + 1) := rfl
  rw [hR]
  rw [hp] at hy
  linarith

/-- A source-disk point within `portRadius` of a hole centre. -/
def holeSrcOf (a : Label n) (y : Plane) (hy : dist y (center a) ≤ portRadius) : FiniteKinkCore.SourceDisk n :=
  ⟨y, mem_closedBall_zero_iff.mpr (hole_ball_subset a hy)⟩

theorem center_ne_of_hole (a a' : Label n) (h : a' ≠ a) (y : Plane) (hy : dist y (center a) ≤ portRadius) :
    y ≠ center a' := by
  intro he
  have h1 : holeSrcOf a y hy ∈ FiniteKinkCore.holePiece a := hy
  have h2 : holeSrcOf a y hy ∈ FiniteKinkCore.holePiece a' := by
    change dist y (center a') ≤ portRadius
    rw [he, dist_self]
    norm_num [portRadius]
  exact disjoint_left.mp (FiniteKinkCore.disjoint_holePieces n h) h2 h1

/-- The field without the factor of the hole `a`. -/
def otherField (sign : Fin n → Bool) (a : Label n) (x : Plane) : Plane :=
  ∏ a' ∈ Finset.univ.erase a, unitAt (center a') x ^ holeExp sign a'

theorem fieldAt_one_split (sign : Fin n → Bool) (a : Label n) (x : Plane) :
    fieldAt sign 1 x = unitAt (center a) x ^ holeExp sign a * otherField sign a x := by
  unfold fieldAt otherField
  simp only [one_smul]
  exact (Finset.mul_prod_erase Finset.univ (fun a' => unitAt (center a') x ^ holeExp sign a')
    (Finset.mem_univ a)).symm

theorem norm_otherField (sign : Fin n → Bool) (a : Label n) (y : Plane) (hy : dist y (center a) ≤ portRadius) :
    ‖otherField sign a y‖ = 1 := by
  unfold otherField
  rw [norm_prod]
  refine Finset.prod_eq_one (fun a' ha' => ?_)
  rw [norm_zpow, norm_unitAt (center_ne_of_hole a a' (Finset.ne_of_mem_erase ha') y hy), one_zpow]

theorem continuousOn_otherField (sign : Fin n → Bool) (a : Label n) :
    ContinuousOn (otherField sign a) (closedBall (center a) portRadius) := by
  unfold otherField
  apply continuousOn_finsetProd
  intro a' ha'
  have hne : ∀ y ∈ closedBall (center a) portRadius, y ≠ center a' :=
    fun y hy => center_ne_of_hole a a' (Finset.ne_of_mem_erase ha') y hy
  have hu : ContinuousOn (fun y : Plane => unitAt (center a') y) (closedBall (center a) portRadius) := by
    unfold unitAt
    apply ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
      (Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_id.sub continuous_const))).continuousOn
    intro y hy
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne y hy)))
  apply hu.zpow₀
  intro y hy
  left
  intro h0
  have := norm_unitAt (hne y hy)
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- The point at angle `θ` on the boundary circle of the hole `a`. -/
def holePoint (a : Label n) (θ : loopCircle) : Plane := center a + portRadius • (phaseCoordinate θ : Plane)

theorem dist_holePoint (a : Label n) (θ : loopCircle) : dist (holePoint a θ) (center a) = portRadius := by
  rw [dist_eq_norm, holePoint, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by norm_num [portRadius])]

theorem continuous_holePoint (a : Label n) : Continuous (holePoint a) :=
  continuous_const.add ((continuous_subtype_val.comp phaseCoordinate.continuous).const_smul portRadius)

theorem unitAt_holePoint (a : Label n) (θ : loopCircle) :
    unitAt (center a) (holePoint a θ) = (phaseCoordinate θ : Plane) := by
  unfold unitAt
  rw [holePoint, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by norm_num [portRadius]), Complex.real_smul]
  field_simp

theorem holePoint_ne_center (a a' : Label n) (θ : loopCircle) : holePoint a θ ≠ center a' := by
  by_cases h : a' = a
  · subst h
    intro he
    have := dist_holePoint a' θ
    rw [he, dist_self] at this
    norm_num [portRadius] at this
  · exact center_ne_of_hole a a' h _ (dist_holePoint a θ).le

theorem holePoint_good (a : Label n) (θ : loopCircle) : ((1 : ℝ), holePoint a θ) ∈ goodSet n := by
  intro a'
  rw [one_smul]
  exact holePoint_ne_center a a' θ

/-! ### The hole loops are null -/

/-- The boundary circle of the hole `a`, as source-disk points. -/
def holeSrc (a : Label n) (θ : loopCircle) : FiniteKinkCore.SourceDisk n :=
  holeSrcOf a (holePoint a θ) (dist_holePoint a θ).le

theorem continuous_holeSrc (a : Label n) : Continuous (holeSrc a) := (continuous_holePoint a).subtype_mk _

theorem continuous_fieldN_hole (sign : Fin n → Bool) (a : Label n) :
    Continuous fun θ => fieldN sign 1 (holePoint a θ) := by
  have h : Continuous fun θ => fieldAt sign 1 (holePoint a θ) :=
    (continuousOn_fieldAt sign).comp_continuous (continuous_const.prodMk (continuous_holePoint a))
      (holePoint_good a)
  exact (h.const_smul meridianRadius).subtype_mk _

/-- The field pushoff along the boundary circle of the hole `a`. -/
def holeLoop (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    C(loopCircle, ThreeStageLowSpineComplement T) :=
  ⟨fun θ => ⟨blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (fieldN (T.sign 1 v) 1 (holePoint a θ))
      (holeSrc a θ)),
    pushOff_mem T v _ (fieldN_ne_zero _ _ _ (holePoint_good a θ)) _ (fun a' => holePoint_ne_center a a' θ)⟩,
   (((blockIn T 1 v).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
      ((continuous_holeSrc a).prodMk (continuous_fieldN_hole _ a)))).subtype_mk _)⟩

/-- The radii of the hole-loop deformation onto the face-B torus. -/
def rPath (b : Bool) (t : ℝ) : ℝ × ℝ :=
  if b then ((1 - t) * portRadius + t * faceRadius, (1 - t) * meridianRadius + t * normalRadius)
  else (max normalRadius (portRadius - 2 * (portRadius - normalRadius) * t),
    max meridianRadius (meridianRadius + 2 * (faceRadius - meridianRadius) * (t - 1 / 2)))

theorem continuous_rPath (b : Bool) : Continuous (rPath b) := by
  show Continuous fun t => rPath b t
  cases b
  · simp only [rPath, Bool.false_eq_true, ↓reduceIte]
    fun_prop
  · simp only [rPath, ↓reduceIte]
    fun_prop

theorem radii_val : normalRadius = 1 / 8 ∧ portRadius = 1 / 4 ∧ meridianRadius = 1 / 16 ∧ faceRadius = 3 / 16 := by
  refine ⟨by norm_num [normalRadius], by norm_num [portRadius], by norm_num [meridianRadius, normalRadius], ?_⟩
  rw [faceRadius, gap_val]
  norm_num [normalRadius]

theorem rPath_zero (b : Bool) : rPath b 0 = (portRadius, meridianRadius) := by
  obtain ⟨h1, h2, h3, h4⟩ := radii_val
  cases b <;> simp only [rPath, Bool.false_eq_true, ↓reduceIte] <;> rw [h1, h2, h3, h4] <;> norm_num

theorem rPath_one_false : rPath false 1 = (normalRadius, faceRadius) := by
  obtain ⟨h1, h2, h3, h4⟩ := radii_val
  simp only [rPath, Bool.false_eq_true, ↓reduceIte]
  rw [h1, h2, h3, h4]
  norm_num

theorem rPath_one_true : rPath true 1 = (faceRadius, normalRadius) := by
  simp only [rPath, ↓reduceIte]
  norm_num

theorem rPath_pos (b : Bool) (t : I) : 0 < (rPath b t).1 ∧ 0 < (rPath b t).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := radii_val
  have ht0 := t.2.1
  have ht1 := t.2.2
  cases b
  · simp only [rPath, Bool.false_eq_true, ↓reduceIte]
    rw [h1, h2, h3, h4]
    exact ⟨lt_max_of_lt_left (by norm_num), lt_max_of_lt_left (by norm_num)⟩
  · simp only [rPath, ↓reduceIte]
    rw [h1, h2, h3, h4]
    constructor <;> nlinarith

theorem rPath_cross (b : Bool) (t : I) :
    ((rPath b t).1 ≤ portRadius ∧ (rPath b t).2 ≤ normalRadius) ∨
      ((rPath b t).1 ≤ normalRadius ∧ (rPath b t).2 ≤ portRadius) := by
  obtain ⟨h1, h2, h3, h4⟩ := radii_val
  have ht0 := t.2.1
  have ht1 := t.2.2
  cases b
  · simp only [rPath, Bool.false_eq_true, ↓reduceIte]
    rw [h1, h2, h3, h4]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · left
      constructor
      · exact max_le (by norm_num) (by nlinarith)
      · rw [max_eq_left (by nlinarith)]
        norm_num
    · right
      constructor
      · rw [max_eq_left (by nlinarith)]
      · exact max_le (by norm_num) (by nlinarith)
  · simp only [rPath, ↓reduceIte]
    rw [h1, h2, h3, h4]
    left
    constructor <;> nlinarith

/-- The shrunk point `c + (1 - t) pR φ` of the hole disk. -/
def shrunkPoint (a : Label n) (t : I) (θ : loopCircle) : Plane :=
  center a + (1 - (t : ℝ)) • portRadius • (phaseCoordinate θ : Plane)

theorem dist_shrunkPoint (a : Label n) (t : I) (θ : loopCircle) :
    dist (shrunkPoint a t θ) (center a) ≤ portRadius := by
  rw [dist_eq_norm, shrunkPoint, add_sub_cancel_left, norm_smul, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - (t : ℝ)),
    Real.norm_of_nonneg (by norm_num [portRadius] : (0 : ℝ) ≤ portRadius)]
  have hp : (0 : ℝ) ≤ portRadius := by norm_num [portRadius]
  nlinarith [t.2.1, t.2.2]

theorem continuous_shrunkPoint (a : Label n) : Continuous fun p : I × loopCircle => shrunkPoint a p.1 p.2 := by
  unfold shrunkPoint
  exact continuous_const.add (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    ((continuous_subtype_val.comp (phaseCoordinate.continuous.comp continuous_snd)).const_smul portRadius)))

/-- The realization coordinates of the hole-loop deformation. -/
def holeCoords (sign : Fin n → Bool) (a : Label n) (p : I × loopCircle) : Plane × Plane :=
  ((rPath a.2 p.1).1 • (phaseCoordinate p.2 : Plane),
    (rPath a.2 p.1).2 • ((phaseCoordinate p.2 : Plane) ^ holeExp sign a * otherField sign a (shrunkPoint a p.1 p.2)))

theorem norm_holeCoords (sign : Fin n → Bool) (a : Label n) (p : I × loopCircle) :
    ‖(holeCoords sign a p).1‖ = (rPath a.2 p.1).1 ∧ ‖(holeCoords sign a p).2‖ = (rPath a.2 p.1).2 := by
  obtain ⟨h1, h2⟩ := rPath_pos a.2 p.1
  constructor
  · rw [holeCoords, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h1.le]
  · rw [holeCoords, norm_smul, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul,
      norm_otherField sign a _ (dist_shrunkPoint a p.1 p.2), mul_one, Real.norm_of_nonneg h2.le]

theorem holeCoords_cross (sign : Fin n → Bool) (a : Label n) (p : I × loopCircle) :
    CrossR (holeCoords sign a p).1 (holeCoords sign a p).2 := by
  obtain ⟨e1, e2⟩ := norm_holeCoords sign a p
  unfold CrossR
  rw [e1, e2]
  exact rPath_cross a.2 p.1

theorem continuous_holeCoords (sign : Fin n → Bool) (a : Label n) : Continuous (holeCoords sign a) := by
  have hr : Continuous fun p : I × loopCircle => rPath a.2 (p.1 : ℝ) :=
    (continuous_rPath a.2).comp (continuous_subtype_val.comp continuous_fst)
  have hφ : Continuous fun p : I × loopCircle => (phaseCoordinate p.2 : Plane) :=
    continuous_subtype_val.comp (phaseCoordinate.continuous.comp continuous_snd)
  have hG : Continuous fun p : I × loopCircle => otherField sign a (shrunkPoint a p.1 p.2) :=
    (continuousOn_otherField sign a).comp_continuous (continuous_shrunkPoint a)
      (fun p => mem_closedBall.mpr (dist_shrunkPoint a p.1 p.2))
  have hpow : Continuous fun p : I × loopCircle => (phaseCoordinate p.2 : Plane) ^ holeExp sign a := by
    have : Continuous fun p : I × loopCircle => ((phaseCoordinate p.2 ^ holeExp sign a : Circle) : Plane) :=
      continuous_subtype_val.comp ((continuous_phase_zpow _).comp continuous_snd)
    simpa only [Circle.coe_zpow] using this
  exact ((continuous_fst.comp hr).smul hφ).prodMk ((continuous_snd.comp hr).smul (hpow.mul hG))

/-- The deformation of the hole loop of `(j, b)` onto a face-B torus line. -/
def holeHomotopy (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool) :
    C(I × loopCircle, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨sheetPoint T v j b ⟨holeCoords (T.sign 1 v) (j, b) p, holeCoords_cross _ _ p⟩,
      sheetPoint_mem T v j b _
        (by
          intro h0
          have := (norm_holeCoords (T.sign 1 v) (j, b) p).1
          rw [show (holeCoords (T.sign 1 v) (j, b) p).1 = 0 from h0, norm_zero] at this
          exact (rPath_pos b p.1).1.ne this)
        (by
          intro h0
          have := (norm_holeCoords (T.sign 1 v) (j, b) p).2
          rw [show (holeCoords (T.sign 1 v) (j, b) p).2 = 0 from h0, norm_zero] at this
          exact (rPath_pos b p.1).2.ne this)⟩,
    ((continuous_sheetPoint T v j b).comp ((continuous_holeCoords _ _).subtype_mk _)).subtype_mk _⟩

theorem holeCoords_zero (sign : Fin n → Bool) (a : Label n) (θ : loopCircle) :
    holeCoords sign a (0, θ) = (portRadius • (phaseCoordinate θ : Plane),
      meridianRadius • ((phaseCoordinate θ : Plane) ^ holeExp sign a * otherField sign a (holePoint a θ))) := by
  have hs : shrunkPoint a 0 θ = holePoint a θ := by simp [shrunkPoint, holePoint]
  have hr : rPath a.2 ((0 : I) : ℝ) = (portRadius, meridianRadius) := by
    rw [Set.Icc.coe_zero]
    exact rPath_zero a.2
  simp only [holeCoords, hs, hr]

theorem holeHomotopy_zero (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool)
    (θ : loopCircle) : holeHomotopy T v j b (0, θ) = holeLoop T v (j, b) θ := by
  apply Subtype.ext
  have hcross : CrossR ((holeSrc (j, b) θ : Plane) - center (j, b))
      ((fieldN (T.sign 1 v) 1 (holePoint (j, b) θ) : GlobalPlumbingPushOff.NormalDisk) : Plane) :=
    Or.inl ⟨by rw [← dist_eq_norm]; exact (dist_holePoint (j, b) θ).le,
      mem_closedBall_zero_iff.mp (fieldN (T.sign 1 v) 1 (holePoint (j, b) θ)).2⟩
  change sheetPoint T v j b _ = blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
    (fieldN (T.sign 1 v) 1 (holePoint (j, b) θ)) (holeSrc (j, b) θ))
  rw [pushOff_eq_sheet T v j b _ _ (dist_holePoint (j, b) θ).le hcross]
  congr 1
  apply Subtype.ext
  change holeCoords (T.sign 1 v) (j, b) (0, θ) = _
  rw [holeCoords_zero]
  refine Prod.ext ?_ ?_
  · change portRadius • (phaseCoordinate θ : Plane) = holePoint (j, b) θ - center (j, b)
    rw [holePoint, add_sub_cancel_left]
  · change meridianRadius • _ = meridianRadius • fieldAt (T.sign 1 v) 1 (holePoint (j, b) θ)
    rw [fieldAt_one_split _ (j, b), unitAt_holePoint]

theorem planeTwist_circle (negative : Bool) (r : ℝ) (u : Circle) :
    KinkyPlumbing.planeTwist negative (r • (u : ℂ)) = r • ((u ^ epsZ negative : Circle) : ℂ) := by
  cases negative
  · simp [KinkyPlumbing.planeTwist, epsZ]
  · simp only [KinkyPlumbing.planeTwist, epsZ, ↓reduceIte, zpow_neg, zpow_one]
    rw [Circle.coe_inv_eq_conj]
    simp [Complex.real_smul]

theorem epsZ_mul_self (s : Bool) : epsZ s * epsZ s = 1 := by cases s <;> rfl

theorem epsZ_cases (s : Bool) : epsZ s = 1 ∨ epsZ s = -1 := by cases s <;> simp [epsZ]

/-- The phase of the other factors at the hole centre. -/
def centrePhase (sign : Fin n → Bool) (a : Label n) : Circle :=
  ⟨otherField sign a (center a), by
    simpa [Submonoid.unitSphere] using
      norm_otherField sign a (center a) (by rw [dist_self]; norm_num [portRadius])⟩

theorem holeCoords_one (sign : Fin n → Bool) (a : Label n) (θ : loopCircle) :
    holeCoords sign a (1, θ) = ((rPath a.2 1).1 • (phaseCoordinate θ : Plane),
      (rPath a.2 1).2 • (((phaseCoordinate θ ^ holeExp sign a * centrePhase sign a : Circle)) : Plane)) := by
  have hs : shrunkPoint a 1 θ = center a := by simp [shrunkPoint]
  simp only [holeCoords, hs, Set.Icc.coe_one, Circle.coe_mul, Circle.coe_zpow]
  rfl

/-- The vertex transfer of the local nullity. -/
theorem child_lineLoop_null' (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α β : Circle) (k : ℤ)
    (hk : k = 1 ∨ k = -1) :
    (lineLoop (childTor T v j) α β (-(epsZ (T.sign 1 v j)) * k) k).Nullhomotopic := by
  have h := child_lineLoop_null T ((T.children 1).symm ⟨v, j⟩) α β k hk
  rwa [Equiv.apply_symm_apply] at h

/-- The end of the hole-loop deformation is a face-B torus line of slope `±(-ε, 1)`. -/
theorem holeHomotopy_one (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool) :
    ∃ α β : Circle, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ θ, holeHomotopy T v j b (1, θ) =
      lineLoop (childTor T v j) α β (-(epsZ (T.sign 1 v j)) * k) k θ := by
  set ε := epsZ (T.sign 1 v j) with hε
  set γ := centrePhase (T.sign 1 v) (j, b)
  cases b
  · refine ⟨1, γ, -ε, by rcases epsZ_cases (T.sign 1 v j) with h | h <;> simp [hε, h], fun θ => ?_⟩
    apply Subtype.ext
    change sheetPoint T v j false ⟨holeCoords (T.sign 1 v) (j, false) (1, θ), _⟩ = childTorPoint T v j _
    unfold sheetPoint childTorPoint circlePatch
    congr 3
    apply Subtype.ext
    change holeCoords (T.sign 1 v) (j, false) (1, θ) = circleAmbient _
    rw [holeCoords_one, rPath_one_false, circleAmbient]
    have hee : -ε * -ε = 1 := by rw [neg_mul_neg]; exact epsZ_mul_self _
    refine Prod.ext ?_ ?_
    · change normalRadius • (phaseCoordinate θ : Plane) = normalRadius • (((1 * phaseCoordinate θ ^ (-ε * -ε) : Circle)) : Plane)
      rw [hee, one_mul, zpow_one]
    · change faceRadius • ((phaseCoordinate θ ^ holeExp (T.sign 1 v) (j, false) * γ : Circle) : Plane) =
        faceRadius • ((γ * phaseCoordinate θ ^ (-ε) : Circle) : Plane)
      rw [mul_comm]
      rfl
  · refine ⟨γ ^ ε, 1, ε, epsZ_cases _, fun θ => ?_⟩
    apply Subtype.ext
    change sheetPoint T v j true ⟨holeCoords (T.sign 1 v) (j, true) (1, θ), _⟩ = childTorPoint T v j _
    unfold sheetPoint childTorPoint circlePatch
    congr 3
    apply Subtype.ext
    change sheetAmbient (T.sign 1 v j) true (holeCoords (T.sign 1 v) (j, true) (1, θ)).1
      (holeCoords (T.sign 1 v) (j, true) (1, θ)).2 = circleAmbient _
    rw [holeCoords_one, rPath_one_true, circleAmbient]
    simp only [sheetAmbient, ↓reduceIte, KinkyPlumbing.signedSwap_apply]
    rw [planeTwist_circle, planeTwist_circle]
    refine Prod.ext ?_ ?_
    · change normalRadius • (((phaseCoordinate θ ^ holeExp (T.sign 1 v) (j, true) * γ) ^ ε : Circle) : Plane) =
        normalRadius • ((γ ^ ε * phaseCoordinate θ ^ (-ε * ε) : Circle) : Plane)
      rw [mul_zpow, ← zpow_mul, mul_comm (phaseCoordinate θ ^ _) _]
      rfl
    · change faceRadius • ((phaseCoordinate θ ^ ε : Circle) : Plane) =
        faceRadius • ((1 * phaseCoordinate θ ^ ε : Circle) : Plane)
      rw [one_mul]

/-- **Each hole loop is null in `T₃ − C₁₋₂`.** -/
theorem holeLoop_null (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    (holeLoop T v a).Nullhomotopic := by
  obtain ⟨j, b⟩ := a
  obtain ⟨α, β, k, hk, h1⟩ := holeHomotopy_one T v j b
  let F : ContinuousMap.Homotopy (holeLoop T v (j, b)) (lineLoop (childTor T v j) α β (-(epsZ (T.sign 1 v j)) * k) k) :=
    { toContinuousMap := holeHomotopy T v j b
      map_zero_left := holeHomotopy_zero T v j b
      map_one_left := h1 }
  exact nullhomotopic_of_homotopic ⟨F⟩ (child_lineLoop_null' T v j α β k hk)

/-! ### The pushoff disk -/

theorem hole_sphere_norm (a : Label n) (x : sphere (center a) portRadius) :
    ‖((x : Plane) - center a) / (portRadius : ℂ)‖ = 1 := by
  have hx : ‖(x : Plane) - center a‖ = portRadius := by rw [← dist_eq_norm]; exact mem_sphere.mp x.2
  rw [norm_div, hx, Complex.norm_real, Real.norm_of_nonneg (by norm_num [portRadius]),
    div_self (by norm_num [portRadius])]

theorem mem_unitSphere_of_norm {z : ℂ} (h : ‖z‖ = 1) : z ∈ Submonoid.unitSphere ℂ := by
  simpa [Submonoid.unitSphere] using h

/-- The unit direction of a boundary point of the hole `a`. -/
def holeUnit (a : Label n) (x : sphere (center a) portRadius) : Circle :=
  ⟨((x : Plane) - center a) / (portRadius : ℂ), mem_unitSphere_of_norm (hole_sphere_norm a x)⟩

theorem continuous_holeUnit (a : Label n) : Continuous (holeUnit (n := n) a) :=
  (((continuous_subtype_val.sub continuous_const).div_const (portRadius : ℂ))).subtype_mk _

/-- The angle parameter of the boundary sphere of the hole `a`. -/
def holeAngle (a : Label n) : C(sphere (center a) portRadius, loopCircle) :=
  ⟨fun x => phaseCoordinate.symm (holeUnit a x), phaseCoordinate.symm.continuous.comp (continuous_holeUnit a)⟩

theorem holePoint_holeAngle (a : Label n) (x : sphere (center a) portRadius) :
    holePoint a (holeAngle a x) = x := by
  change center a + portRadius • ((phaseCoordinate (phaseCoordinate.symm _) : Circle) : Plane) = x
  rw [Homeomorph.apply_symm_apply]
  change center a + portRadius • (((x : Plane) - center a) / (portRadius : ℂ)) = x
  rw [Complex.real_smul, mul_div_cancel₀ _ (by norm_num [portRadius] : (portRadius : ℂ) ≠ 0), add_sub_cancel]

/-- The hole loop on the actual boundary sphere of the hole. -/
def holeSphereLoop (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    C(sphere (center a) portRadius, ThreeStageLowSpineComplement T) :=
  (holeLoop T v a).comp (holeAngle a)

theorem exists_holeFill (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    ∃ u : C(closedBall (center a) portRadius, ThreeStageLowSpineComplement T),
      u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = holeSphereLoop T v a :=
  exists_continuous_closedBall_of_nullhomotopic ((holeLoop_null T v a).comp_left (holeAngle a))

/-- A filling disk of the hole loop, from its nullity. -/
def holeFill (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    C(closedBall (center a) portRadius, ThreeStageLowSpineComplement T) :=
  Classical.choose (exists_holeFill T v a)

theorem pushOffPoint_mem (T : LevelTree) (v : Vertex T 1) (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v))
    (hx : ∀ a : Label (T.kinkCount 1 v), (x : Plane) ≠ center a) :
    blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (fieldN (T.sign 1 v) 1 (x : Plane)) x) ∈
      threeStagePrefix T \ lowSpine T :=
  pushOff_mem T v _ (fieldN_ne_zero _ _ _ (fun a => by rw [one_smul]; exact hx a)) x hx

theorem holeFill_sphere (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v))
    (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (hx : dist (x : Plane) (center a) = portRadius) :
    (holeFill T v a ⟨x, mem_closedBall.mpr hx.le⟩).val =
      blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (fieldN (T.sign 1 v) 1 (x : Plane)) x) := by
  have h := congrArg (fun g => (g ⟨(x : Plane), mem_sphere.mpr hx⟩).val) (Classical.choose_spec (exists_holeFill T v a))
  change (holeFill T v a ⟨x, _⟩).val = (holeLoop T v a (holeAngle a ⟨(x : Plane), mem_sphere.mpr hx⟩)).val at h
  rw [h]
  change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
      (fieldN (T.sign 1 v) 1 (holePoint a (holeAngle a ⟨(x : Plane), _⟩))) (holeSrc a (holeAngle a ⟨(x : Plane), _⟩))) = _
  have hp := holePoint_holeAngle a ⟨(x : Plane), mem_sphere.mpr hx⟩
  have hs : holeSrc a (holeAngle a ⟨(x : Plane), mem_sphere.mpr hx⟩) = x := Subtype.ext hp
  rw [hs, hp]

theorem outer_ne_center {m : ℕ} (x : FiniteKinkCore.SourceDisk m) (hx : x ∈ FiniteKinkCore.outerPiece m)
    (a : Label m) : (x : Plane) ≠ center a := by
  intro he
  apply hx.2
  exact mem_iUnion.mpr ⟨a, by rw [he]; exact mem_ball_self (by norm_num [portRadius])⟩

/-- The pieces of the pushoff disk: the field pushoff outside the holes and the fillings inside. -/
def diskPiece (T : LevelTree) (v : Vertex T 1) :
    (i : Option (Label (T.kinkCount 1 v))) →
      C(FiniteKinkCore.closedPiece (T.kinkCount 1 v) i, ThreeStageLowSpineComplement T)
  | none => ⟨fun x => ⟨_, pushOffPoint_mem T v x.1 (outer_ne_center x.1 x.2)⟩, by
      have hf : Continuous fun x : FiniteKinkCore.closedPiece (T.kinkCount 1 v) none =>
          fieldN (T.sign 1 v) 1 ((x.1 : FiniteKinkCore.SourceDisk _) : Plane) := by
        have h : Continuous fun x : FiniteKinkCore.closedPiece (T.kinkCount 1 v) none =>
            fieldAt (T.sign 1 v) 1 ((x.1 : FiniteKinkCore.SourceDisk _) : Plane) :=
          (continuousOn_fieldAt (T.sign 1 v)).comp_continuous
            (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))
            (fun x a => by rw [one_smul]; exact outer_ne_center x.1 x.2 a)
        exact (h.const_smul meridianRadius).subtype_mk _
      exact (((blockIn T 1 v).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
        (continuous_subtype_val.prodMk hf))).subtype_mk _)⟩
  | some a => ⟨fun x => holeFill T v a ⟨(x.1 : Plane), mem_closedBall.mpr x.2⟩,
      (holeFill T v a).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

theorem diskPiece_compatible (T : LevelTree) (v : Vertex T 1) (i i' : Option (Label (T.kinkCount 1 v)))
    (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (hi : x ∈ FiniteKinkCore.closedPiece _ i)
    (hi' : x ∈ FiniteKinkCore.closedPiece _ i') :
    diskPiece T v i ⟨x, hi⟩ = diskPiece T v i' ⟨x, hi'⟩ := by
  have key : ∀ (a : Label (T.kinkCount 1 v)) (ho : x ∈ FiniteKinkCore.outerPiece _)
      (hh : x ∈ FiniteKinkCore.holePiece a),
      diskPiece T v none ⟨x, ho⟩ = diskPiece T v (some a) ⟨x, hh⟩ := by
    intro a ho hh
    apply Subtype.ext
    exact (holeFill_sphere T v a x (FiniteKinkCore.outer_hole_radius a ho hh)).symm
  cases i with
  | none =>
    cases i' with
    | none => rfl
    | some a => exact key a hi hi'
  | some a =>
    cases i' with
    | none => exact (key a hi' hi).symm
    | some b =>
      by_cases hab : a = b
      · subst hab; rfl
      · exact (disjoint_left.mp (FiniteKinkCore.disjoint_holePieces _ hab) hi hi').elim

/-- **The pushoff disk** of the child `v`, in `T₃ − C₁₋₂`. -/
def pushDisk (T : LevelTree) (v : Vertex T 1) :
    C(FiniteKinkCore.SourceDisk (T.kinkCount 1 v), ThreeStageLowSpineComplement T) :=
  ContinuousMap.liftClosedCover (FiniteKinkCore.closedPiece _) (diskPiece T v) (diskPiece_compatible T v)
    (FiniteKinkCore.closedPiece_cover _) (FiniteKinkCore.isClosed_closedPiece _) (locallyFinite_of_finite _)

theorem pushDisk_outer (T : LevelTree) (v : Vertex T 1) (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v))
    (hx : x ∈ FiniteKinkCore.outerPiece _) :
    (pushDisk T v x).val =
      blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (fieldN (T.sign 1 v) 1 (x : Plane)) x) := by
  have h := ContinuousMap.liftClosedCover_coe (S := FiniteKinkCore.closedPiece (T.kinkCount 1 v))
    (φ := diskPiece T v) (hφ := diskPiece_compatible T v) (hcov := FiniteKinkCore.closedPiece_cover _)
    (hclosed := FiniteKinkCore.isClosed_closedPiece _) (hfinite := locallyFinite_of_finite _) (i := none)
    (⟨x, hx⟩ : FiniteKinkCore.closedPiece (T.kinkCount 1 v) none)
  exact congrArg Subtype.val h

/-! ### The corrected parallel bounds the pushoff disk -/

theorem holeExp_sum (sign : Fin n → Bool) :
    ∑ a : Label n, holeExp sign a = FiniteCorrectedOuterMark.correction sign := by
  unfold holeExp FiniteCorrectedOuterMark.correction epsZ
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.sum_bool]
  cases sign k <;> norm_num

theorem prod_zpow_eq {ι : Type*} (u : ℂ) (hu : u ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ a ∈ s, u ^ e a = u ^ (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

/-- The outer-circle point at parameter `θ₀ + θ`. -/
def bdry (m : ℕ) (θ₀ θ : loopCircle) : sphere (0 : Plane) (outerRadius m) :=
  (FiniteOuterCoordinates.circleCoordinate m).symm (θ₀ + θ)

theorem bdry_coe (m : ℕ) (θ₀ θ : loopCircle) :
    (bdry m θ₀ θ : Plane) = outerRadius m • ((phaseCoordinate (θ₀ + θ) : Circle) : Plane) :=
  FiniteOuterCoordinates.circleCoordinate_symm_coe m _

theorem continuous_bdry (m : ℕ) (θ₀ : loopCircle) : Continuous (bdry m θ₀) :=
  (FiniteOuterCoordinates.circleCoordinate m).symm.continuous.comp (continuous_const.add continuous_id)

theorem norm_smul_center_lt {m : ℕ} (a : Label m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖t • center a‖ < outerRadius m := by
  rw [norm_smul, Real.norm_of_nonneg ht0]
  have h1 := norm_center_le a
  have h2 : 0 ≤ ‖center a‖ := norm_nonneg _
  have hR : outerRadius m = 4 * ((m : ℝ) + 1) := rfl
  rw [hR]
  nlinarith

theorem sphere_ne_smul_center {m : ℕ} (b : sphere (0 : Plane) (outerRadius m)) (a : Label m) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (b : Plane) ≠ t • center a := by
  intro h
  have h1 := norm_smul_center_lt a t ht0 ht1
  rw [← h, mem_sphere_zero_iff_norm.mp b.2] at h1
  exact lt_irrefl _ h1

/-- An outer-mark point with nonzero normal lies in `T₃ − C₁₋₂`. -/
theorem outerMarkPoint_mem (T : LevelTree) (v : Vertex T 1) (b : sphere (0 : Plane) (outerRadius (T.kinkCount 1 v)))
    (w : GlobalPlumbingPushOff.NormalDisk) (hw : (w : Plane) ≠ 0) :
    blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) (b, w)) ∈ threeStagePrefix T \ lowSpine T := by
  rw [← FiniteNormalPushOff.pushOff_outerCircle]
  refine pushOff_mem T v w hw _ (fun a h => sphere_ne_smul_center b a 1 zero_le_one le_rfl ?_)
  rw [one_smul]
  exact h

theorem fieldAt_zero_bdry (sign : Fin n → Bool) (θ₀ θ : loopCircle) :
    fieldAt sign 0 (bdry n θ₀ θ) =
      ((phaseCoordinate (θ₀ + θ) ^ FiniteCorrectedOuterMark.correction sign : Circle) : Plane) := by
  have hu : unitAt 0 (bdry n θ₀ θ : Plane) = ((phaseCoordinate (θ₀ + θ) : Circle) : Plane) := by
    unfold unitAt
    rw [sub_zero, mem_sphere_zero_iff_norm.mp (bdry n θ₀ θ).2, bdry_coe, Complex.real_smul]
    field_simp [(FiniteKinkPorts.outerRadius_pos n).ne']
  unfold fieldAt
  simp only [zero_smul, hu]
  rw [prod_zpow_eq _ (Circle.coe_ne_zero _), holeExp_sum, Circle.coe_zpow]

/-- The corrected parallel of the child, starting at parameter `θ₀`. -/
def correctedParallelLoop (T : LevelTree) (v : Vertex T 1) (θ₀ : loopCircle) :
    C(loopCircle, ThreeStageLowSpineComplement T) :=
  ⟨fun θ => ⟨blockIn T 1 v (FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) (bdry _ θ₀ θ, longitudeNormal)),
      by
        change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (FiniteCorrectedOuterMark.markingTwist (T.sign 1 v) (bdry _ θ₀ θ, longitudeNormal))) ∈ _
        have hb := FiniteCorrectedOuterMark.markingTwist_base (T.sign 1 v) (bdry _ θ₀ θ, longitudeNormal)
        have hn : ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v) (bdry _ θ₀ θ, longitudeNormal)).2 : Plane) ≠ 0 := by
          intro h0
          have := FiniteCorrectedOuterMark.markingTwist_norm (T.sign 1 v) (bdry _ θ₀ θ, longitudeNormal)
          rw [h0, norm_zero] at this
          have hl : ‖((longitudeNormal : closedBall (0 : Plane) normalRadius) : Plane)‖ = meridianRadius := by
            change ‖((meridianRadius : ℝ) : ℂ)‖ = meridianRadius
            rw [Complex.norm_real, Real.norm_of_nonneg meridianRadius_pos.le]
          rw [hl] at this
          exact meridianRadius_pos.ne this
        exact outerMarkPoint_mem T v _ _ hn⟩,
    ((blockIn T 1 v).continuous.comp ((FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous.comp
      ((continuous_bdry _ θ₀).prodMk continuous_const))).subtype_mk _⟩

/-- The source-disk point of an outer-circle point. -/
def bdrySrc (m : ℕ) (θ₀ θ : loopCircle) : FiniteKinkCore.SourceDisk m :=
  ⟨(bdry m θ₀ θ : Plane), sphere_subset_closedBall (bdry m θ₀ θ).2⟩

theorem bdrySrc_outer (m : ℕ) (θ₀ θ : loopCircle) : bdrySrc m θ₀ θ ∈ FiniteKinkCore.outerPiece m :=
  FiniteKinkPorts.outer_band_mem_base (mem_sphere_zero_iff_norm.mp (bdry m θ₀ θ).2).le (by
    change FiniteKinkPorts.bandRadius m ≤ ‖(bdry m θ₀ θ : Plane)‖
    rw [mem_sphere_zero_iff_norm.mp (bdry m θ₀ θ).2]
    dsimp [FiniteKinkPorts.bandRadius]
    linarith)

theorem continuous_bdrySrc (m : ℕ) (θ₀ : loopCircle) : Continuous (bdrySrc m θ₀) := by
  unfold bdrySrc
  exact (continuous_subtype_val.comp (continuous_bdry m θ₀)).subtype_mk _

/-- The outer-circle homotopy from the corrected parallel to the boundary of the pushoff disk: the hole
centres slide from the origin to their places. -/
def boundaryHomotopy (T : LevelTree) (v : Vertex T 1) (θ₀ : loopCircle) :
    C(I × loopCircle, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (bdry _ θ₀ p.2, fieldN (T.sign 1 v) (p.1 : ℝ) (bdry _ θ₀ p.2))),
      outerMarkPoint_mem T v _ _ (fieldN_ne_zero _ _ _ (fun a =>
        sphere_ne_smul_center (bdry _ θ₀ p.2) a (p.1 : ℝ) p.1.2.1 p.1.2.2))⟩, by
    have hf : Continuous fun p : I × loopCircle => fieldAt (T.sign 1 v) (p.1 : ℝ) (bdry _ θ₀ p.2 : Plane) :=
      (continuousOn_fieldAt (T.sign 1 v)).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp ((continuous_bdry _ θ₀).comp continuous_snd)))
        (fun p a => sphere_ne_smul_center (bdry _ θ₀ p.2) a (p.1 : ℝ) p.1.2.1 p.1.2.2)
    exact ((blockIn T 1 v).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outerMark _).continuous.comp
      (((continuous_bdry _ θ₀).comp continuous_snd).prodMk ((hf.const_smul meridianRadius).subtype_mk _)))).subtype_mk _⟩

theorem boundary_zero_point (sign : Fin n → Bool) (θ₀ θ : loopCircle) :
    ((bdry n θ₀ θ, fieldN sign 0 (bdry n θ₀ θ)) : FiniteKinkPorts.OuterTorus n) =
      FiniteCorrectedOuterMark.markingTwist sign (bdry n θ₀ θ, longitudeNormal) := by
  have hb := FiniteCorrectedOuterMark.markingTwist_base sign (bdry n θ₀ θ, longitudeNormal)
  refine Prod.ext ?_ ?_
  · change bdry n θ₀ θ = _
    exact hb.symm
  apply Subtype.ext
  change meridianRadius • fieldAt sign 0 (bdry n θ₀ θ) = _
  rw [fieldAt_zero_bdry, bdry, FiniteCorrectedOuterMark.markingTwist_normal_parameter]
  change _ = _ * ((meridianRadius : ℝ) : ℂ)
  rw [Complex.real_smul, mul_comm]

theorem boundaryHomotopy_zero (T : LevelTree) (v : Vertex T 1) (θ₀ θ : loopCircle) :
    boundaryHomotopy T v θ₀ (0, θ) = correctedParallelLoop T v θ₀ θ := by
  apply Subtype.ext
  have h := boundary_zero_point (T.sign 1 v) θ₀ θ
  change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (bdry _ θ₀ θ, fieldN (T.sign 1 v) ((0 : I) : ℝ) (bdry _ θ₀ θ))) =
    blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (FiniteCorrectedOuterMark.markingTwist (T.sign 1 v) (bdry _ θ₀ θ, longitudeNormal)))
  rw [Set.Icc.coe_zero, h]

theorem boundaryHomotopy_one (T : LevelTree) (v : Vertex T 1) (θ₀ θ : loopCircle) :
    boundaryHomotopy T v θ₀ (1, θ) = pushDisk T v (bdrySrc _ θ₀ θ) := by
  apply Subtype.ext
  rw [pushDisk_outer T v _ (bdrySrc_outer _ θ₀ θ)]
  change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (bdry _ θ₀ θ, fieldN (T.sign 1 v) ((1 : I) : ℝ) (bdry _ θ₀ θ))) = _
  rw [Set.Icc.coe_one, ← FiniteNormalPushOff.pushOff_outerCircle]
  rfl

/-- **L4c.** The child's corrected parallel is null in `T₃ − C₁₋₂`: it bounds the pushoff disk. -/
theorem correctedParallel_null (T : LevelTree) (v : Vertex T 1) (θ₀ : loopCircle) :
    (correctedParallelLoop T v θ₀).Nullhomotopic := by
  let D : C(loopCircle, ThreeStageLowSpineComplement T) :=
    (pushDisk T v).comp ⟨bdrySrc _ θ₀, continuous_bdrySrc _ θ₀⟩
  let G : ContinuousMap.Homotopy (correctedParallelLoop T v θ₀) D :=
    { toContinuousMap := boundaryHomotopy T v θ₀
      map_zero_left := boundaryHomotopy_zero T v θ₀
      map_one_left := boundaryHomotopy_one T v θ₀ }
  refine nullhomotopic_of_homotopic ⟨G⟩ ⟨pushDisk T v (shrinkSource _ 1 (bdrySrc _ θ₀ 0)), ⟨?_⟩⟩
  exact
    { toFun := fun p => pushDisk T v (shrinkSource _ p.1 (bdrySrc _ θ₀ p.2))
      continuous_toFun := (pushDisk T v).continuous.comp ((continuous_shrinkSource _).comp
        (continuous_fst.prodMk ((continuous_bdrySrc _ θ₀).comp continuous_snd)))
      map_zero_left := fun θ => by
        change pushDisk T v (shrinkSource _ 0 (bdrySrc _ θ₀ θ)) = pushDisk T v (bdrySrc _ θ₀ θ)
        congr 1
        exact Subtype.ext (by simp [shrinkSource])
      map_one_left := fun θ => by
        change pushDisk T v (shrinkSource _ 1 (bdrySrc _ θ₀ θ)) = pushDisk T v (shrinkSource _ 1 (bdrySrc _ θ₀ 0))
        congr 1
        exact Subtype.ext (by simp [shrinkSource]) }

end Poincare4D.ThreeStageMeridian
