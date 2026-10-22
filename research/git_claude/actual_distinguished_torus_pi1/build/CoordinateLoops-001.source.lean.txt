import TorusAlgebraSplit
import MeridianDisk

/-!
# CL-ACTUAL-DISTINGUISHED-TORUS-PI1, CP1: both coordinate loops of the actual child torus are null

We prove the frozen `coordinateLoopsTarget`, for the existing actual `childTor T v j`.

**The w-generator (`wLoop_null_base`).** It is the transported CP2 meridian.
- The CP2 disk (`lemma41_meridian_filling`, proved in `actual_three_stage_meridian`) makes the
  second-core meridian null.
- That meridian is the child's actual joint pushoff, with normal `meridianRadius • z`, over `2i`.
- Move the base along the straight path from `2i` to `c + normalRadius·i`, where `c` is the real centre
  of the hole `(j, false)` (`transportBase`). The imaginary part stays positive, so the path misses
  every (real) hole centre. Each normal circle on the way lies in `T₃ − C₁₋₂` (`pushOff_mem`, from the
  existing `pushOff_eq_core_iff`).
- At the end the circle is the local sheet point `(normalRadius·i, meridianRadius·z)` of sheet `false`
  (`pushOff_eq_sheet`).
- Moving its radius through positive values to `faceRadius` (`faceCircle`) lands on the face-B torus
  circle `u ↦ childTor (i, u)`. That circle is the `(0, 1)` line at base `(i, 1)`.
- Translation (`lineLoop_homotopic`) gives every base.

**The z-generator.** The proved local nullity `child_lineLoop_null'` makes the `(-ε, 1)` line null.
With the w-generator null, line splitting gives the z-generator null (`zLoop_null_of_line`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.DistinguishedTorus

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian

/-! ### The meridian transport path in the child source disk -/

/-- The end of the transport: the point at height `normalRadius` above the centre of the hole `(j, false)`. -/
def sheetBase {n : ℕ} (j : Fin n) : Plane := center (j, false) + (normalRadius : ℂ) * Complex.I

theorem dist_sheetBase {n : ℕ} (j : Fin n) : dist (sheetBase j) (center (j, false)) = normalRadius := by
  rw [dist_eq_norm, sheetBase, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg normalRadius_pos.le]

theorem center_im {n : ℕ} (a : Label n) : (center a).im = 0 := by
  simp [FiniteKinkPorts.center]

/-- The straight transport path from the meridian base `2i` to `sheetBase j`. -/
def transportBase {n : ℕ} (j : Fin n) (τ : I) : FiniteKinkCore.SourceDisk n :=
  ⟨(1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • sheetBase j, by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖meridianBase‖ ≤ outerRadius n := by
      rw [meridianBase, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
      exact two_le_outerRadius n
    have h2 : ‖sheetBase j‖ ≤ outerRadius n :=
      hole_ball_subset (j, false) ((dist_sheetBase j).le.trans (by norm_num [normalRadius, portRadius]))
    have ht0 := τ.2.1
    have ht1 := τ.2.2
    calc ‖(1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • sheetBase j‖
        ≤ ‖(1 - (τ : ℝ)) • meridianBase‖ + ‖(τ : ℝ) • sheetBase j‖ := norm_add_le _ _
      _ = (1 - (τ : ℝ)) * ‖meridianBase‖ + (τ : ℝ) * ‖sheetBase j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ ≤ (1 - (τ : ℝ)) * outerRadius n + (τ : ℝ) * outerRadius n := by
          gcongr
      _ = outerRadius n := by ring⟩

theorem transportBase_im {n : ℕ} (j : Fin n) (τ : I) :
    ((transportBase j τ : Plane)).im = (1 - (τ : ℝ)) * 2 + (τ : ℝ) * normalRadius := by
  change ((1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • sheetBase j).im = _
  simp [meridianBase, sheetBase, center_im]

theorem transportBase_ne_center {n : ℕ} (j : Fin n) (τ : I) (a : Label n) :
    (transportBase j τ : Plane) ≠ center a := by
  intro h
  have him := congrArg Complex.im h
  rw [transportBase_im, center_im] at him
  have ht0 := τ.2.1
  have ht1 := τ.2.2
  have hn : normalRadius = 1 / 8 := by norm_num [normalRadius]
  rw [hn] at him
  linarith

theorem continuous_transportBase {n : ℕ} (j : Fin n) : Continuous (transportBase (n := n) j) := by
  unfold transportBase
  apply Continuous.subtype_mk
  fun_prop

/-! ### Transport of the CP2 meridian onto the face-B torus -/

/-- The meridian normal `meridianRadius • z`. -/
def merNormal (n : ℕ) (z : sphere (0 : ℂ) 1) : GlobalPlumbingPushOff.NormalDisk := (meridianOutside n z).2

theorem merNormal_ne_zero (n : ℕ) (z : sphere (0 : ℂ) 1) : ((merNormal n z : GlobalPlumbingPushOff.NormalDisk) : Plane) ≠ 0 :=
  meridianOutside_normal_ne (n := n) z

/-- The meridian pushed along the transport path, in the child's actual joint pushoff. -/
def meridianTransport (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (merNormal (T.kinkCount 1 v) p.2) (transportBase j p.1)),
      pushOff_mem T v _ (merNormal_ne_zero (T.kinkCount 1 v) p.2) _ (transportBase_ne_center j p.1)⟩,
    ((blockIn T 1 v).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
      (((continuous_transportBase j).comp continuous_fst).prodMk
        (continuous_snd.comp ((continuous_meridianOutside (T.kinkCount 1 v)).comp continuous_snd))))).subtype_mk _⟩

theorem meridianTransport_zero (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (z : sphere (0 : ℂ) 1) :
    meridianTransport T v j (0, z) = secondCoreMeridian T v z := by
  apply Subtype.ext
  have hb : transportBase j 0 = ⟨meridianBase, (meridianBase_mem (T.kinkCount 1 v)).1⟩ :=
    Subtype.ext (by change (1 - ((0 : I) : ℝ)) • meridianBase + ((0 : I) : ℝ) • sheetBase j = meridianBase; simp)
  change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (merNormal (T.kinkCount 1 v) z) (transportBase j 0)) =
    meridianPoint T v z
  rw [hb, FiniteNormalPushOff.pushOff_on_outerPiece (T.sign 1 v) (merNormal (T.kinkCount 1 v) z)
    ⟨⟨meridianBase, (meridianBase_mem (T.kinkCount 1 v)).1⟩, meridianBase_mem (T.kinkCount 1 v)⟩]
  rfl

/-- The radii of the face-B normal circle: from `meridianRadius` to `faceRadius`. -/
def faceRho (τ : I) : ℝ := (1 - (τ : ℝ)) * meridianRadius + (τ : ℝ) * faceRadius

theorem faceRho_bounds (τ : I) : 0 < faceRho τ ∧ faceRho τ ≤ portRadius := by
  obtain ⟨h1, h2, h3, h4⟩ := radii_val
  have ht0 := τ.2.1
  have ht1 := τ.2.2
  unfold faceRho
  rw [h2, h3, h4]
  constructor <;> nlinarith

theorem faceCross (τ : I) (z : sphere (0 : ℂ) 1) :
    CrossR ((normalRadius : ℂ) * Complex.I) (faceRho τ • (z : ℂ)) := by
  right
  constructor
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg normalRadius_pos.le]
  · rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one, Real.norm_of_nonneg (faceRho_bounds τ).1.le]
    exact (faceRho_bounds τ).2

/-- The normal circle over `sheetBase`, with its radius moved to the face-B torus. -/
def faceCircle (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨sheetPoint T v j false ⟨((normalRadius : ℂ) * Complex.I, faceRho p.1 • (p.2 : ℂ)), faceCross p.1 p.2⟩,
      sheetPoint_mem T v j false _
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr normalRadius_pos.ne') Complex.I_ne_zero)
        (smul_ne_zero (faceRho_bounds p.1).1.ne' (ne_zero_of_mem_sphere (by norm_num) p.2))⟩,
    ((continuous_sheetPoint T v j false).comp
      ((continuous_const.prodMk (((by unfold faceRho; fun_prop : Continuous fun τ : I => faceRho τ).comp
        continuous_fst).smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _)).subtype_mk _⟩

theorem meridianTransport_one (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (z : sphere (0 : ℂ) 1) :
    meridianTransport T v j (1, z) = faceCircle T v j (0, z) := by
  apply Subtype.ext
  have hb : transportBase j 1 = holeSrcOf (j, false) (sheetBase j)
      ((dist_sheetBase j).le.trans (by norm_num [normalRadius, portRadius])) :=
    Subtype.ext (by change (1 - ((1 : I) : ℝ)) • meridianBase + ((1 : I) : ℝ) • sheetBase j = sheetBase j; simp)
  have hcross : CrossR ((holeSrcOf (j, false) (sheetBase j)
      ((dist_sheetBase j).le.trans (by norm_num [normalRadius, portRadius])) : Plane) - center (j, false))
      ((merNormal (T.kinkCount 1 v) z : GlobalPlumbingPushOff.NormalDisk) : Plane) := by
    have := faceCross 0 z
    change CrossR (sheetBase j - center (j, false)) _
    rw [sheetBase, add_sub_cancel_left]
    have hr : faceRho 0 = meridianRadius := by simp [faceRho]
    rw [hr] at this
    exact this
  change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (merNormal (T.kinkCount 1 v) z) (transportBase j 1)) = _
  rw [hb, pushOff_eq_sheet T v j false _ _ ((dist_sheetBase j).le.trans (by norm_num [normalRadius, portRadius]))
    hcross]
  change sheetPoint T v j false _ = sheetPoint T v j false _
  congr 1
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change sheetBase j - center (j, false) = _
    rw [sheetBase, add_sub_cancel_left]
  · change meridianRadius • (z : ℂ) = faceRho 0 • (z : ℂ)
    simp [faceRho]

/-- The unit `i`. -/
def iCirc : Circle := Circle.exp (Real.pi / 2)

theorem iCirc_coe : ((iCirc : Circle) : ℂ) = Complex.I := by
  rw [iCirc, Circle.coe_exp]
  push_cast
  rw [show ((Real.pi : ℂ) / 2 * Complex.I) = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

theorem faceCircle_one (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (z : sphere (0 : ℂ) 1) :
    faceCircle T v j (1, z) = childTor T v j (iCirc, sphereCircle z) := by
  apply Subtype.ext
  change sheetPoint T v j false _ = childTorPoint T v j _
  unfold sheetPoint childTorPoint circlePatch
  congr 3
  apply Subtype.ext
  change ((normalRadius : ℂ) * Complex.I, faceRho 1 • (z : ℂ)) = circleAmbient (iCirc, sphereCircle z)
  rw [circleAmbient]
  refine Prod.ext ?_ ?_
  · change (normalRadius : ℂ) * Complex.I = normalRadius • ((iCirc : Circle) : ℂ)
    rw [iCirc_coe, Complex.real_smul]
  · change faceRho 1 • (z : ℂ) = faceRadius • (z : ℂ)
    simp [faceRho]

/-- The parametrization of the unit circle by the loop circle. -/
def circleParam : C(loopCircle, sphere (0 : ℂ) 1) :=
  ⟨fun θ => ⟨((phaseCoordinate θ : Circle) : ℂ), by
      rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _⟩,
    (continuous_subtype_val.comp phaseCoordinate.continuous).subtype_mk (fun θ => by
      rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _)⟩

/-- **The w-generator at base `(i, 1)` is null:** it is the transported CP2 meridian. -/
theorem wLoop_null_base (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) : (lineLoop (childTor T v j) iCirc 1 0 1).Nullhomotopic := by
  obtain ⟨F, hF⟩ := lemma41_meridian_filling T hT v
  have hmer : (secondCoreMeridian T v).Nullhomotopic :=
    nullhomotopic_of_exists_continuous_closedBall (by norm_num) ⟨F, by ext z; exact congrArg Subtype.val (hF z)⟩
  let e₁ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (1, z), by fun_prop⟩
  let A : ContinuousMap.Homotopy (secondCoreMeridian T v) ((faceCircle T v j).comp e₁) :=
    ((show ContinuousMap.Homotopy (secondCoreMeridian T v) ((meridianTransport T v j).comp e₁) from
      { toContinuousMap := meridianTransport T v j
        map_zero_left := meridianTransport_zero T v j
        map_one_left := fun _ => rfl }).trans
    { toContinuousMap := faceCircle T v j
      map_zero_left := fun z => (meridianTransport_one T v j z).symm
      map_one_left := fun _ => rfl })
  have hend : ((faceCircle T v j).comp e₁).Nullhomotopic := by
    obtain ⟨x, ⟨G⟩⟩ := hmer
    exact ⟨x, ⟨A.symm.trans G⟩⟩
  have he : lineLoop (childTor T v j) iCirc 1 0 1 = ((faceCircle T v j).comp e₁).comp circleParam := by
    refine ContinuousMap.ext fun θ => ?_
    change childTor T v j (iCirc * phaseCoordinate θ ^ (0 : ℤ), 1 * phaseCoordinate θ ^ (1 : ℤ)) =
      faceCircle T v j (1, circleParam θ)
    rw [faceCircle_one, zpow_zero, mul_one, zpow_one, one_mul]
    rfl
  rw [he]
  exact hend.comp_left _

/-- **CP1.** -/
theorem coordinateLoops_holds : coordinateLoopsTarget := by
  intro T hT v j α β
  have hW : ∀ α' β' : Circle, (lineLoop (childTor T v j) α' β' 0 1).Nullhomotopic := fun α' β' =>
    nullhomotopic_of_homotopic (lineLoop_homotopic _ α' β' iCirc 1 0 1) (wLoop_null_base T hT v j)
  refine ⟨?_, hW α β⟩
  have hline := child_lineLoop_null' T v j α β 1 (Or.inl rfl)
  rw [mul_one] at hline
  exact zLoop_null_of_line _ α β _ (epsZ_mul_self _) hline (hW α β)

end Poincare4D.DistinguishedTorus
