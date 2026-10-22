import IncomingMeridian

/-!
# CL-ACTUAL-INCOMING-NATIVE-CUT-NULLITY, part B: the strict W-generator of the ORIGINAL inner torus

The old route `CoordinateLoops.meridianTransport` ends at first radius `normalRadius = 1/8`, where parts of the
face torus are physical-boundary points of block `v`; it is NOT coerced into `ieSet`. Instead, on the SAME
source disk, joint pushoff and quotient:
- **strict transport (`strictTransport`).** The straight path from the ORIGINAL meridian base `2i` to
  `center (j, false) + (7/64) i`, with the SAME meridian normal `meridianRadius • z`. Its imaginary part stays
  positive (misses every real hole centre) and it stays strictly inside the outer radius, so every point is a
  non-boundary point of block `v` (`pushOffInterior_holds`): M1.
- **strict end.** By `pushOff_eq_sheet` (sheet `false`) the end is the local point `((7/64) i, meridianRadius z)`.
- **radius interpolation (`radCircle`).** First radius kept at `7/64 < normalRadius`, second radius from
  `meridianRadius` to `faceRadius = 24/128`: non-boundary (`localInclusion_interior_iff`) and off the core
  (both coordinates nonzero), M1.
- **comparison (`radCircle_one`).** The end is the ORIGINAL `innerTorPoint (i, z)` (radii `(7/64, 24/128)`),
  via `InteriorLine.torAt_one`.
So the w-line of the original inner torus is the meridian, which is null in `ieSet` (`ieMeridian_null`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualIncomingNativeCutNextSpec

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian
open ThreeStageSmoothAtlas (blockInterior saSet saVal)
open ThreeStageSmoothAtlas.Incoming (ieSet fVal footprint_sub)

/-! ### The strict transport base -/

/-- The strict end: height `7/64` above the centre of the hole `(j, false)`. -/
def strictTop {n : ℕ} (j : Fin n) : Plane := center (j, false) + ((7 / 64 : ℝ) : ℂ) * Complex.I

theorem dist_strictTop {n : ℕ} (j : Fin n) : dist (strictTop j) (center (j, false)) = 7 / 64 := by
  rw [dist_eq_norm, strictTop, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

theorem dist_strictTop_le {n : ℕ} (j : Fin n) : dist (strictTop j) (center (j, false)) ≤ portRadius := by
  rw [dist_strictTop]; norm_num [portRadius]

theorem norm_strictTop_lt {n : ℕ} (j : Fin n) : ‖strictTop j‖ < outerRadius n := by
  have h1 := norm_center_le (j, false)
  have h2 : ‖strictTop j‖ ≤ ‖center (j, false)‖ + 7 / 64 := by
    have := norm_add_le (center (j, false)) (((7 / 64 : ℝ) : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at this
    exact this
  have hR : outerRadius n = 4 * ((n : ℝ) + 1) := rfl
  rw [hR]
  linarith

theorem norm_meridianBase_lt (n : ℕ) : ‖meridianBase‖ < outerRadius n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [meridianBase, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have hR : outerRadius n = 4 * ((n : ℝ) + 1) := rfl
  rw [hR]; linarith

theorem norm_strictBase_lt {n : ℕ} (j : Fin n) (τ : I) :
    ‖(1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • strictTop j‖ < outerRadius n := by
  have ht0 := τ.2.1
  have ht1 := τ.2.2
  have h1 := norm_meridianBase_lt n
  have h2 := norm_strictTop_lt j
  calc ‖(1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • strictTop j‖
      ≤ ‖(1 - (τ : ℝ)) • meridianBase‖ + ‖(τ : ℝ) • strictTop j‖ := norm_add_le _ _
    _ = (1 - (τ : ℝ)) * ‖meridianBase‖ + (τ : ℝ) * ‖strictTop j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < outerRadius n := by
        have hA := mul_le_mul_of_nonneg_left h1.le (by linarith : (0 : ℝ) ≤ 1 - (τ : ℝ))
        rcases eq_or_lt_of_le ht0 with h | h
        · rw [← h]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact h1
        · have hB := mul_lt_mul_of_pos_left h2 h
          linarith

/-- The straight strict transport path from the ORIGINAL meridian base `2i` to `strictTop j`. -/
def strictBase {n : ℕ} (j : Fin n) (τ : I) : FiniteKinkCore.SourceDisk n :=
  ⟨(1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • strictTop j,
    mem_closedBall_zero_iff.mpr (norm_strictBase_lt j τ).le⟩

theorem strictBase_im {n : ℕ} (j : Fin n) (τ : I) :
    ((strictBase j τ : Plane)).im = (1 - (τ : ℝ)) * 2 + (τ : ℝ) * (7 / 64) := by
  change ((1 - (τ : ℝ)) • meridianBase + (τ : ℝ) • strictTop j).im = _
  simp [meridianBase, strictTop, DistinguishedTorus.center_im]

theorem strictBase_ne_center {n : ℕ} (j : Fin n) (τ : I) (a : Label n) :
    (strictBase j τ : Plane) ≠ center a := by
  intro h
  have him := congrArg Complex.im h
  rw [strictBase_im, DistinguishedTorus.center_im] at him
  have ht0 := τ.2.1
  have ht1 := τ.2.2
  linarith

theorem continuous_strictBase {n : ℕ} (j : Fin n) : Continuous (strictBase (n := n) j) := by
  unfold strictBase
  apply Continuous.subtype_mk
  fun_prop

/-! ### The strict transport of the ORIGINAL meridian, in `ieSet` -/

section Transport

variable (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))

/-- The ORIGINAL meridian pushed along the strict transport path, in the child's actual joint pushoff. -/
def strictTransport : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
        (DistinguishedTorus.merNormal (T.kinkCount 1 v) p.2) (strictBase j p.1)),
      pushOff_mem T v _ (DistinguishedTorus.merNormal_ne_zero (T.kinkCount 1 v) p.2) _
        (strictBase_ne_center j p.1)⟩,
    ((blockIn T 1 v).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
      (((continuous_strictBase j).comp continuous_fst).prodMk
        (continuous_snd.comp ((continuous_meridianOutside (T.kinkCount 1 v)).comp continuous_snd))))).subtype_mk _⟩

/-- **Every strict transport point is a non-boundary point of block `v`** (actual `pushOffInterior_holds`). -/
theorem strictTransport_ie (p : I × sphere (0 : ℂ) 1) : strictTransport T v j p ∈ ieSet T v :=
  ie_of_childInterior T v _ _
    (ActualSeamAtlasNullityDispatch.pushOffInterior_holds (T.kinkCount 1 v) (T.sign 1 v) (strictBase j p.1)
      (DistinguishedTorus.merNormal (T.kinkCount 1 v) p.2) (norm_strictBase_lt j p.1)
      (meridianNormal_lt (T.kinkCount 1 v) p.2)) rfl

theorem strictTransport_zero (z : sphere (0 : ℂ) 1) :
    (strictTransport T v j (0, z)).val = meridianPoint T v z := by
  have hb : strictBase j 0 = ⟨meridianBase, (meridianBase_mem (T.kinkCount 1 v)).1⟩ :=
    Subtype.ext (by change (1 - ((0 : I) : ℝ)) • meridianBase + ((0 : I) : ℝ) • strictTop j = meridianBase; simp)
  change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
    (DistinguishedTorus.merNormal (T.kinkCount 1 v) z) (strictBase j 0)) = meridianPoint T v z
  rw [hb, FiniteNormalPushOff.pushOff_on_outerPiece (T.sign 1 v) (DistinguishedTorus.merNormal (T.kinkCount 1 v) z)
    ⟨⟨meridianBase, (meridianBase_mem (T.kinkCount 1 v)).1⟩, meridianBase_mem (T.kinkCount 1 v)⟩]
  rfl

/-- The strict local first coordinate `(7/64) i`. -/
def strictY : Plane := ((7 / 64 : ℝ) : ℂ) * Complex.I

theorem norm_strictY : ‖strictY‖ = 7 / 64 := by
  rw [strictY, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

theorem strictY_ne : strictY ≠ 0 := by
  intro h; have := norm_strictY; rw [h, norm_zero] at this; norm_num at this

theorem strictCross (τ : I) (z : sphere (0 : ℂ) 1) :
    CrossR strictY (DistinguishedTorus.faceRho τ • (z : ℂ)) := by
  right
  constructor
  · rw [norm_strictY]; norm_num [normalRadius]
  · rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one,
      Real.norm_of_nonneg (DistinguishedTorus.faceRho_bounds τ).1.le]
    exact (DistinguishedTorus.faceRho_bounds τ).2

/-- **The strict radius interpolation.** First radius `7/64`, second from `meridianRadius` to `faceRadius`. -/
def radCircle : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨sheetPoint T v j false ⟨(strictY, DistinguishedTorus.faceRho p.1 • (p.2 : ℂ)), strictCross p.1 p.2⟩,
      sheetPoint_mem T v j false _ strictY_ne
        (smul_ne_zero (DistinguishedTorus.faceRho_bounds p.1).1.ne' (ne_zero_of_mem_sphere (by norm_num) p.2))⟩,
    ((continuous_sheetPoint T v j false).comp
      ((continuous_const.prodMk (((by unfold DistinguishedTorus.faceRho; fun_prop :
        Continuous fun τ : I => DistinguishedTorus.faceRho τ).comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _)).subtype_mk _⟩

/-- **Strict radius interpolation points are non-boundary points of block `v`.** -/
theorem radCircle_ie (p : I × sphere (0 : ℂ) 1) : radCircle T v j p ∈ ieSet T v := by
  refine ie_of_childInterior T v _ _ ?_ rfl
  rw [ThreeStageSmoothAtlas.localInclusion_interior_iff]
  left
  have hr : KinkyPlumbing.closedRealization (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).symm
        ⟨sheetAmbient (T.sign 1 v j) false strictY (DistinguishedTorus.faceRho p.1 • (p.2 : ℂ)),
          sheetAmbient_mem _ _ (strictCross p.1 p.2)⟩) =
      sheetAmbient (T.sign 1 v j) false strictY (DistinguishedTorus.faceRho p.1 • (p.2 : ℂ)) :=
    congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)
  rw [hr]
  change ‖strictY‖ < normalRadius
  rw [norm_strictY]; norm_num [normalRadius]

/-- **Strict end of the transport is the start of the radius interpolation** (`pushOff_eq_sheet`, sheet false). -/
theorem strictTransport_one (z : sphere (0 : ℂ) 1) :
    strictTransport T v j (1, z) = radCircle T v j (0, z) := by
  apply Subtype.ext
  have hb : strictBase j 1 = holeSrcOf (j, false) (strictTop j) (dist_strictTop_le j) :=
    Subtype.ext (by change (1 - ((1 : I) : ℝ)) • meridianBase + ((1 : I) : ℝ) • strictTop j = strictTop j; simp)
  have hcross : CrossR ((holeSrcOf (j, false) (strictTop j) (dist_strictTop_le j) : Plane) - center (j, false))
      ((DistinguishedTorus.merNormal (T.kinkCount 1 v) z : GlobalPlumbingPushOff.NormalDisk) : Plane) := by
    have := strictCross 0 z
    change CrossR (strictTop j - center (j, false)) _
    rw [strictTop, add_sub_cancel_left]
    have hr : DistinguishedTorus.faceRho 0 = meridianRadius := by simp [DistinguishedTorus.faceRho]
    rw [hr] at this
    exact this
  change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
    (DistinguishedTorus.merNormal (T.kinkCount 1 v) z) (strictBase j 1)) = _
  rw [hb, pushOff_eq_sheet T v j false _ _ (dist_strictTop_le j) hcross]
  change sheetPoint T v j false _ = sheetPoint T v j false _
  congr 1
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change strictTop j - center (j, false) = strictY
    rw [strictTop, add_sub_cancel_left, strictY]
  · change meridianRadius • (z : ℂ) = DistinguishedTorus.faceRho 0 • (z : ℂ)
    simp [DistinguishedTorus.faceRho]

/-- **The interpolation ends on the ORIGINAL inner torus** `innerTorPoint (i, z)`, radii `(7/64, 24/128)`. -/
theorem radCircle_one (z : sphere (0 : ℂ) 1) :
    (radCircle T v j (1, z)).val =
      TorusNeighborhood.innerTorPoint T v j (DistinguishedTorus.iCirc, sphereCircle z) := by
  rw [← ActualCassonMarkedNullityNextSpec.torAt_one]
  change sheetPoint T v j false _ = blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
    (ActualCassonMarkedNullityNextSpec.radialPatch (T.sign 1 v j) 1 (DistinguishedTorus.iCirc, sphereCircle z)))
  unfold sheetPoint ActualCassonMarkedNullityNextSpec.radialPatch
  congr 3
  apply Subtype.ext
  change sheetAmbient (T.sign 1 v j) false strictY (DistinguishedTorus.faceRho 1 • (z : ℂ)) =
    ActualCassonMarkedNullityNextSpec.radialAmbient (ActualCassonMarkedNullityNextSpec.rad 1)
      (DistinguishedTorus.iCirc, sphereCircle z)
  have hf : faceRadius = 3 / 16 := (radii_val).2.2.2
  refine Prod.ext ?_ ?_
  · change strictY = (7 / 64 : ℝ) • ((DistinguishedTorus.iCirc : Circle) : ℂ)
    rw [DistinguishedTorus.iCirc_coe, Complex.real_smul, strictY]
  · change DistinguishedTorus.faceRho 1 • (z : ℂ) =
      ActualCassonMarkedNullityNextSpec.rad 1 • ((sphereCircle z : Circle) : ℂ)
    have h1 : DistinguishedTorus.faceRho 1 = faceRadius := by simp [DistinguishedTorus.faceRho]
    have h2 : ActualCassonMarkedNullityNextSpec.rad 1 = 3 / 16 := by
      unfold ActualCassonMarkedNullityNextSpec.rad; norm_num
    rw [h1, h2, hf]
    rfl

end Transport

/-! ### The ORIGINAL inner torus in `ieSet`, and its w-generator -/

section Generator

variable (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))

/-- The inclusion of the old seam footprint in `ieSet` (`ieSet = saSet ∪ …`). -/
def saIncl : C(saSet T v, ieSet T v) := ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- **The whole ORIGINAL inner torus as a map into `ieSet`** (radii `(7/64, 24/128)`, both original angles). -/
def ieTor : C(Circle × Circle, ieSet T v) := (saIncl T v).comp (ActualCassonMarkedNullityNextSpec.torAt T v j 1)

theorem ieTor_val (u : Circle × Circle) : fVal T v (ieTor T v j u) = TorusNeighborhood.innerTorPoint T v j u :=
  ActualCassonMarkedNullityNextSpec.torAt_one T v j u

/-- **The w-generator of the ORIGINAL inner torus at base `(i, 1)` is null in `ieSet`.** -/
theorem ieWLoop_null_base (hT : CoreCassonTarget.NoTerminalVertices T) :
    (lineLoop (ieTor T v j) DistinguishedTorus.iCirc 1 0 1).Nullhomotopic := by
  let S := liftIe T v (strictTransport T v j) (strictTransport_ie T v j)
  let R := liftIe T v (radCircle T v j) (radCircle_ie T v j)
  let e₁ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (1, z), by fun_prop⟩
  let A : ContinuousMap.Homotopy (ieMeridian T v) (R.comp e₁) :=
    ((show ContinuousMap.Homotopy (ieMeridian T v) (S.comp e₁) from
      { toContinuousMap := S
        map_zero_left := fun z => Subtype.ext (Subtype.ext (strictTransport_zero T v j z))
        map_one_left := fun _ => rfl }).trans
    { toContinuousMap := R
      map_zero_left := fun z => Subtype.ext (strictTransport_one T v j z).symm
      map_one_left := fun _ => rfl })
  have hend : (R.comp e₁).Nullhomotopic := by
    obtain ⟨x, ⟨G⟩⟩ := ieMeridian_null T v hT
    exact ⟨x, ⟨A.symm.trans G⟩⟩
  have he : lineLoop (ieTor T v j) DistinguishedTorus.iCirc 1 0 1 = (R.comp e₁).comp DistinguishedTorus.circleParam := by
    refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext ?_)
    change fVal T v (ieTor T v j (DistinguishedTorus.iCirc * phaseCoordinate θ ^ (0 : ℤ),
      1 * phaseCoordinate θ ^ (1 : ℤ))) = (radCircle T v j (1, DistinguishedTorus.circleParam θ)).val
    rw [ieTor_val, radCircle_one, zpow_zero, mul_one, zpow_one, one_mul]
    rfl
  rw [he]
  exact hend.comp_left _

end Generator

end Poincare4D.ActualIncomingNativeCutNextSpec
