import Poincare4D.BoundaryPhaseCoordinates
import Poincare4D.GlobalPlumbingBoundarySeam
import Poincare4D.GlobalPlumbingBoundaryLoop

/-!
Actual Cartesian L-corner coordinates at the two boundary ports.
These are local coordinates only; no periodic product tube or framing is
supplied as data or inferred from agreement on the central curve.
-/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.BoundaryPortFlowbox

def cornerMap (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + |p.1| + p.2) / 2, (p.1 - |p.1| - p.2) / 2)

def cornerInverse (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1 - p.2 - |p.1 + p.2|)

theorem cornerInverse_cornerMap (p : ℝ × ℝ) : cornerInverse (cornerMap p) = p := by
  have he : (cornerMap p).1 + (cornerMap p).2 = p.1 := by dsimp [cornerMap]; ring
  apply Prod.ext
  · exact he
  · change (cornerMap p).1 - (cornerMap p).2 - |(cornerMap p).1 + (cornerMap p).2| = p.2
    rw [he]
    dsimp [cornerMap]
    ring

theorem cornerMap_cornerInverse (p : ℝ × ℝ) : cornerMap (cornerInverse p) = p := by
  apply Prod.ext <;> dsimp [cornerMap, cornerInverse] <;> ring

def cornerHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := cornerMap
  invFun := cornerInverse
  left_inv := cornerInverse_cornerMap
  right_inv := cornerMap_cornerInverse
  continuous_toFun := by unfold cornerMap; fun_prop
  continuous_invFun := by unfold cornerInverse; fun_prop

def sideSign (b : Bool) : ℝ := if b then 1 else -1

def baseMap (b : Bool) (p : ℝ × ℝ) : Plane :=
  ((sideSign b * (cornerMap p).1 : ℝ) : ℂ) +
    Complex.I * ((portRadius + (cornerMap p).2 : ℝ) : ℂ)

def baseInverse (b : Bool) (z : Plane) : ℝ × ℝ :=
  cornerInverse (sideSign b * z.re, z.im - portRadius)

def baseHomeomorph (b : Bool) : (ℝ × ℝ) ≃ₜ Plane where
  toFun := baseMap b
  invFun := baseInverse b
  left_inv p := by
    change cornerInverse _ = p
    have he : (sideSign b * (baseMap b p).re, (baseMap b p).im - portRadius) = cornerMap p := by
      cases b <;> ext <;> simp [baseMap, sideSign]
    rw [he, cornerInverse_cornerMap]
  right_inv z := by
    have he := cornerMap_cornerInverse (sideSign b * z.re, z.im - portRadius)
    change ((sideSign b * (cornerMap (cornerInverse _)).1 : ℝ) : ℂ) +
      Complex.I * ((portRadius + (cornerMap (cornerInverse _)).2 : ℝ) : ℂ) = z
    rw [he]
    cases b <;> apply Complex.ext <;> simp [sideSign]
  continuous_toFun := by
    unfold baseMap
    exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_fst.comp cornerHomeomorph.continuous))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_snd.comp cornerHomeomorph.continuous))))
  continuous_invFun := cornerHomeomorph.symm.continuous.comp
    ((continuous_const.mul Complex.continuous_re).prodMk (Complex.continuous_im.sub continuous_const))

theorem cornerMap_nonpos (t : ℝ) (ht : t ≤ 0) : cornerMap (t, 0) = (0, t) := by
  ext <;> simp [cornerMap, abs_of_nonpos ht]

theorem cornerMap_nonneg (t : ℝ) (ht : 0 ≤ t) : cornerMap (t, 0) = (t, 0) := by
  ext <;> simp [cornerMap, abs_of_nonneg ht]

theorem baseMap_nonpos (b : Bool) (t : ℝ) (ht : t ≤ 0) :
    baseMap b (t, 0) = GlobalPlumbingBoundaryLoop.imaginary (portRadius + t) := by
  rw [baseMap, cornerMap_nonpos t ht]
  simp [GlobalPlumbingBoundaryLoop.imaginary]

theorem baseMap_nonneg (b : Bool) (t : ℝ) (ht : 0 ≤ t) :
    baseMap b (t, 0) = ((sideSign b * t : ℝ) : ℂ) + GlobalPlumbingBoundaryLoop.imaginary portRadius := by
  rw [baseMap, cornerMap_nonneg t ht]
  simp [GlobalPlumbingBoundaryLoop.imaginary]

def baseSource (b : Bool) : Set (ℝ × ℝ) :=
  baseHomeomorph b ⁻¹' GlobalPlumbingBoundarySeam.baseAnnulus

theorem isOpen_baseSource (b : Bool) : IsOpen (baseSource b) :=
  GlobalPlumbingBoundarySeam.isOpen_baseAnnulus.preimage (baseHomeomorph b).continuous

theorem zero_mem_baseSource (b : Bool) : (0, 0) ∈ baseSource b := by
  change portRadius - GlobalPlumbingBoundarySeam.width < ‖baseMap b (0, 0)‖ ∧
    ‖baseMap b (0, 0)‖ < portRadius + GlobalPlumbingBoundarySeam.width
  rw [baseMap_nonneg b 0 le_rfl]
  simp only [mul_zero, Complex.ofReal_zero, zero_add, GlobalPlumbingBoundaryLoop.norm_iBase]
  constructor <;> norm_num [portRadius, GlobalPlumbingBoundarySeam.width]


open BoundaryPhaseCoordinates
open GlobalPlumbingBoundaryDefs

def baseAnnulusHomeomorph (b : Bool) : baseSource b ≃ₜ GlobalPlumbingBoundarySeam.baseAnnulus :=
  (baseHomeomorph b).subtype (fun _ => Iff.rfl)

abbrev CoordinateSource (b : Bool) := baseSource b × AngleWindow

def flowboxSource (b : Bool) : Set ((ℝ × ℝ) × ℝ) :=
  baseSource b ×ˢ Ioo (-Real.pi) Real.pi

abbrev FlowboxSource (b : Bool) := flowboxSource b

theorem isOpen_flowboxSource (b : Bool) : IsOpen (flowboxSource b) :=
  (isOpen_baseSource b).prod isOpen_Ioo

def sourceProductHomeomorph (b : Bool) : FlowboxSource b ≃ₜ CoordinateSource b :=
  Homeomorph.Set.prod (baseSource b) (Ioo (-Real.pi) Real.pi)

def zeroSource (b : Bool) : CoordinateSource b := (⟨(0, 0), zero_mem_baseSource b⟩, zeroAngle)

def seamCoordinates (b : Bool) : CoordinateSource b →
    GlobalPlumbingBoundarySeam.baseAnnulus × sphere (0 : Plane) normalRadius :=
  Prod.map (baseAnnulusHomeomorph b)
    (radiusWindow normalRadius (by norm_num) (Real.pi / 2))

theorem isOpenEmbedding_seamCoordinates (b : Bool) : IsOpenEmbedding (seamCoordinates b) :=
  (baseAnnulusHomeomorph b).isOpenEmbedding.prodMap
    (isOpenEmbedding_radiusWindow normalRadius (by norm_num) (Real.pi / 2))

def seamSource (b : Bool) (p : CoordinateSource b) : GlobalPlumbingBoundarySeam.Source :=
  GlobalPlumbingBoundarySeam.sourceHomeomorph.symm (seamCoordinates b p)

theorem seamSource_coe (b : Bool) (p : CoordinateSource b) :
    (seamSource b p : KinkyPlumbing.Ambient) =
      (baseMap b p.1, (radiusWindow normalRadius (by norm_num) (Real.pi / 2) p.2 : Plane)) := rfl

/-- Exact product coordinates, including every transverse parameter. -/
def flowboxMap (negative b : Bool) : CoordinateSource b → BoundarySpace negative :=
  GlobalPlumbingBoundarySeam.boundarySeamChart negative b ∘ seamCoordinates b

theorem isOpenEmbedding_flowboxMap (negative b : Bool) : IsOpenEmbedding (flowboxMap negative b) :=
  (GlobalPlumbingBoundarySeam.isOpenEmbedding_boundarySeamChart negative b).comp
    (isOpenEmbedding_seamCoordinates b)

/-- An actual open embedding from an explicit open subset of real three-space. -/
def flowbox (negative b : Bool) : FlowboxSource b → BoundarySpace negative :=
  flowboxMap negative b ∘ sourceProductHomeomorph b

theorem isOpenEmbedding_flowbox (negative b : Bool) : IsOpenEmbedding (flowbox negative b) :=
  (isOpenEmbedding_flowboxMap negative b).comp (sourceProductHomeomorph b).isOpenEmbedding

theorem flowboxMap_eq_seam (negative b : Bool) (p : CoordinateSource b) :
    flowboxMap negative b p = GlobalPlumbingBoundarySeam.boundarySeamMap negative b (seamSource b p) := rfl

theorem flowboxMap_low_val (negative b : Bool) (p : CoordinateSource b)
    (hp : ‖baseMap b p.1‖ ≤ portRadius) :
    (flowboxMap negative b p : Space negative) = localInclusion negative
      (GlobalPlumbingBoundarySeam.tubeMap negative b
        (GlobalPlumbingBoundarySeam.lowTube ⟨seamSource b p, hp⟩)) :=
  GlobalPlumbingBoundarySeam.boundarySeamMap_low_val negative b ⟨seamSource b p, hp⟩

theorem flowboxMap_high_val (negative b : Bool) (p : CoordinateSource b)
    (hp : portRadius ≤ ‖baseMap b p.1‖) :
    (flowboxMap negative b p : Space negative) = outsideInclusion negative
      (GlobalPlumbingBoundarySeam.highOutside b ⟨seamSource b p, hp⟩) :=
  GlobalPlumbingBoundarySeam.boundarySeamMap_high_val negative b ⟨seamSource b p, hp⟩

theorem flowboxMap_low_realization (negative b : Bool) (p : CoordinateSource b)
    (hp : ‖baseMap b p.1‖ ≤ portRadius) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundarySeam.tubeMap negative b
        (GlobalPlumbingBoundarySeam.lowTube ⟨seamSource b p, hp⟩)) =
    if b then KinkyPlumbing.signedSwap negative
      (baseMap b p.1, (radiusWindow normalRadius (by norm_num) (Real.pi / 2) p.2 : Plane))
    else (baseMap b p.1, (radiusWindow normalRadius (by norm_num) (Real.pi / 2) p.2 : Plane)) :=
  GlobalPlumbingBoundarySeam.tubeMap_realization negative b _

theorem flowboxMap_high_coordinates (b : Bool) (p : CoordinateSource b)
    (hp : portRadius ≤ ‖baseMap b p.1‖) :
    ((GlobalPlumbingBoundarySeam.highOutside b ⟨seamSource b p, hp⟩).1 : Plane) =
        GlobalSelfPlumbing.center b + baseMap b p.1 ∧
      ((GlobalPlumbingBoundarySeam.highOutside b ⟨seamSource b p, hp⟩).2 : Plane) =
        (radiusWindow normalRadius (by norm_num) (Real.pi / 2) p.2 : Plane) := ⟨rfl, rfl⟩

/-- Membership retains both actual annulus inequalities and the actual
angular window; no full unrestricted box is asserted to cross a deleted hole. -/
theorem mem_flowboxSource_iff (b : Bool) (p : (ℝ × ℝ) × ℝ) :
    p ∈ flowboxSource b ↔
      portRadius - GlobalPlumbingBoundarySeam.width < ‖baseMap b p.1‖ ∧
      ‖baseMap b p.1‖ < portRadius + GlobalPlumbingBoundarySeam.width ∧
      -Real.pi < p.2 ∧ p.2 < Real.pi := by
  change (_ ∧ _) ∧ (_ ∧ _) ↔ _
  tauto

theorem flowboxMap_zero (negative b : Bool) :
    flowboxMap negative b (zeroSource b) = GlobalPlumbingBoundaryLoop.boundaryPort negative b := by
  apply Subtype.ext
  change GlobalPlumbingBoundarySeam.seamMap negative b (seamSource b (zeroSource b)) = _
  have he : seamSource b (zeroSource b) =
      GlobalPlumbingBoundarySeam.portSource GlobalPlumbingBoundaryLoop.markedPort
        GlobalPlumbingBoundaryLoop.norm_iNormal := by
    apply Subtype.ext
    apply Prod.ext
    · change baseMap b (0, 0) = GlobalPlumbingBoundaryLoop.imaginary portRadius
      rw [baseMap_nonneg b 0 le_rfl]
      simp
    · exact radiusWindow_pi_div_two_zero normalRadius (by norm_num)
  rw [he]
  exact GlobalPlumbingBoundarySeam.seamMap_port negative b _ _


def centralPoint (b : Bool) (t : ℝ) (ht : (t, 0) ∈ baseSource b) : CoordinateSource b :=
  (⟨(t, 0), ht⟩, zeroAngle)

theorem central_mem_source_nonpos (b : Bool) (t : ℝ)
    (ht : -GlobalPlumbingBoundarySeam.width < t) (ht0 : t ≤ 0) :
    (t, 0) ∈ baseSource b := by
  change portRadius - GlobalPlumbingBoundarySeam.width < ‖baseMap b (t, 0)‖ ∧
    ‖baseMap b (t, 0)‖ < portRadius + GlobalPlumbingBoundarySeam.width
  rw [baseMap_nonpos b t ht0, GlobalPlumbingBoundaryLoop.norm_imaginary (by
    norm_num [portRadius, GlobalPlumbingBoundarySeam.width] at ht ⊢
    linarith)]
  constructor <;> norm_num [portRadius, GlobalPlumbingBoundarySeam.width] at * <;> linarith

theorem central_mem_source_nonneg (b : Bool) (t : ℝ)
    (ht0 : 0 ≤ t) (ht : t < GlobalPlumbingBoundarySeam.width) :
    (t, 0) ∈ baseSource b := by
  have hbase := baseMap_nonneg b t ht0
  have hi : (baseMap b (t, 0)).im = portRadius := by rw [hbase]; simp [GlobalPlumbingBoundaryLoop.imaginary]
  have hlo := Complex.im_le_norm (baseMap b (t, 0))
  rw [hi] at hlo
  have hup := norm_add_le (((sideSign b * t : ℝ) : ℂ)) (GlobalPlumbingBoundaryLoop.imaginary portRadius)
  rw [← hbase, GlobalPlumbingBoundaryLoop.norm_iBase, Complex.norm_real, Real.norm_eq_abs] at hup
  have he : |sideSign b * t| = t := by cases b <;> simp [sideSign, abs_of_nonneg ht0]
  rw [he] at hup
  change portRadius - GlobalPlumbingBoundarySeam.width < ‖baseMap b (t, 0)‖ ∧
    ‖baseMap b (t, 0)‖ < portRadius + GlobalPlumbingBoundarySeam.width
  constructor <;> norm_num [portRadius, GlobalPlumbingBoundarySeam.width] at * <;> linarith

theorem baseMap_deviation_le (b : Bool) (p : ℝ × ℝ) :
    ‖baseMap b p - GlobalPlumbingBoundaryLoop.imaginary portRadius‖ ≤ 2 * |p.1| + |p.2| := by
  have hx := abs_add_le (p.1 + |p.1|) p.2
  have hx' := abs_add_le p.1 |p.1|
  have hy := abs_sub (p.1 - |p.1|) p.2
  have hy' := abs_sub p.1 |p.1|
  have he := Complex.norm_le_abs_re_add_abs_im (baseMap b p - GlobalPlumbingBoundaryLoop.imaginary portRadius)
  have he' : |(baseMap b p - GlobalPlumbingBoundaryLoop.imaginary portRadius).re| +
      |(baseMap b p - GlobalPlumbingBoundaryLoop.imaginary portRadius).im| =
      |(p.1 + |p.1| + p.2) / 2| + |(p.1 - |p.1| - p.2) / 2| := by
    cases b <;> simp [baseMap, sideSign, cornerMap, GlobalPlumbingBoundaryLoop.imaginary]
  rw [he', abs_div, abs_div] at he
  simp only [abs_abs] at hx' hy'
  norm_num at he
  linarith

/-- A concrete Cartesian box around the corner stays inside the actual annulus. -/
theorem box_mem_baseSource (b : Bool) (p : ℝ × ℝ)
    (ht : |p.1| < GlobalPlumbingBoundarySeam.width / 4)
    (hu : |p.2| < GlobalPlumbingBoundarySeam.width / 4) : p ∈ baseSource b := by
  have hd := baseMap_deviation_le b p
  have hd' : ‖baseMap b p - GlobalPlumbingBoundaryLoop.imaginary portRadius‖ <
      GlobalPlumbingBoundarySeam.width := by
    norm_num [GlobalPlumbingBoundarySeam.width] at *
    linarith
  have hlo := norm_sub_norm_le (GlobalPlumbingBoundaryLoop.imaginary portRadius) (baseMap b p)
  have hup := norm_add_le (baseMap b p - GlobalPlumbingBoundaryLoop.imaginary portRadius)
    (GlobalPlumbingBoundaryLoop.imaginary portRadius)
  rw [GlobalPlumbingBoundaryLoop.norm_iBase, norm_sub_rev] at hlo
  rw [sub_add_cancel, GlobalPlumbingBoundaryLoop.norm_iBase] at hup
  change portRadius - GlobalPlumbingBoundarySeam.width < ‖baseMap b p‖ ∧
    ‖baseMap b p‖ < portRadius + GlobalPlumbingBoundarySeam.width
  constructor <;> linarith

theorem radial_center_mem_source (b : Bool) (a : unitInterval)
    (ha : (a : ℝ) < 1 / 4) :
    (GlobalPlumbingBoundaryLoop.radialScale a - portRadius, 0) ∈ baseSource b := by
  apply central_mem_source_nonpos
  · have h0 := a.2.1
    norm_num [GlobalPlumbingBoundaryLoop.radialScale, portRadius, normalRadius,
      GlobalPlumbingBoundarySeam.width] at *
    linarith
  · exact sub_nonpos.mpr (GlobalPlumbingBoundaryLoop.radialScale_bounds a).2


def radialSource (b : Bool) (a : unitInterval) (ha : (a : ℝ) < 1 / 4) : CoordinateSource b :=
  centralPoint b (GlobalPlumbingBoundaryLoop.radialScale a - portRadius) (radial_center_mem_source b a ha)

theorem seamSource_radial (b : Bool) (a : unitInterval) (ha : (a : ℝ) < 1 / 4) :
    (seamSource b (radialSource b a ha) : KinkyPlumbing.Ambient) =
      (GlobalPlumbingBoundaryLoop.leftPhysical a : KinkyPlumbing.Ambient) := by
  apply Prod.ext
  · change baseMap b (GlobalPlumbingBoundaryLoop.radialScale a - portRadius, 0) =
      GlobalPlumbingBoundaryLoop.imaginary (GlobalPlumbingBoundaryLoop.radialScale a)
    rw [baseMap_nonpos b _ (sub_nonpos.mpr (GlobalPlumbingBoundaryLoop.radialScale_bounds a).2)]
    congr 1
    ring
  · exact radiusWindow_pi_div_two_zero normalRadius (by norm_num)

private theorem realization_localBoundaryPoint (negative : Bool)
    (p : GlobalPlumbingBoundaryLoop.PhysicalBoundary) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative p) = (p : KinkyPlumbing.Ambient) :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- On either canonical seam, the radial branch is exactly the original
physical radial path; the right port uses the actual signed swap. -/
theorem flowboxMap_radial (negative b : Bool) (a : unitInterval) (ha : (a : ℝ) < 1 / 4) :
    flowboxMap negative b (radialSource b a ha) =
      GlobalPlumbingBoundaryLoop.localBoundaryMap negative
        (if b then GlobalPlumbingBoundaryLoop.physicalSwap negative
          (GlobalPlumbingBoundaryLoop.leftPhysical a)
        else GlobalPlumbingBoundaryLoop.leftPhysical a) := by
  let p := radialSource b a ha
  have hcoords := seamSource_radial b a ha
  have hbase : baseMap b p.1 =
      GlobalPlumbingBoundaryLoop.imaginary (GlobalPlumbingBoundaryLoop.radialScale a) :=
    congrArg Prod.fst hcoords
  have hn : ‖baseMap b p.1‖ ≤ portRadius := by
    rw [hbase, GlobalPlumbingBoundaryLoop.norm_imaginary
      ((show 0 ≤ normalRadius by norm_num).trans (GlobalPlumbingBoundaryLoop.radialScale_bounds a).1)]
    exact (GlobalPlumbingBoundaryLoop.radialScale_bounds a).2
  let l : GlobalPlumbingBoundarySeam.lowPiece := ⟨seamSource b p, hn⟩
  have ht : (GlobalPlumbingBoundarySeam.lowTube l : KinkyPlumbing.Ambient) =
      (GlobalPlumbingBoundaryLoop.leftPhysical a : KinkyPlumbing.Ambient) := hcoords
  have hq : GlobalPlumbingBoundarySeam.tubeMap negative b (GlobalPlumbingBoundarySeam.lowTube l) =
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (if b then GlobalPlumbingBoundaryLoop.physicalSwap negative
          (GlobalPlumbingBoundaryLoop.leftPhysical a)
        else GlobalPlumbingBoundaryLoop.leftPhysical a) : LocalPatch negative) := by
    apply (Subtype.val_injective.comp
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective)
    change KinkyPlumbing.closedRealization negative (by norm_num)
      (GlobalPlumbingBoundarySeam.tubeMap negative b (GlobalPlumbingBoundarySeam.lowTube l)) = _
    rw [GlobalPlumbingBoundarySeam.tubeMap_realization, ht]
    cases b
    · exact (realization_localBoundaryPoint negative (GlobalPlumbingBoundaryLoop.leftPhysical a)).symm
    · exact (realization_localBoundaryPoint negative
        (GlobalPlumbingBoundaryLoop.physicalSwap negative (GlobalPlumbingBoundaryLoop.leftPhysical a))).symm
  apply Subtype.ext
  rw [flowboxMap_low_val negative b p hn]
  change localInclusion negative _ = localInclusion negative _
  rw [hq]

theorem flowboxMap_leftRadial (negative : Bool) (a : unitInterval) (ha : (a : ℝ) < 1 / 4) :
    flowboxMap negative false (radialSource false a ha) =
      GlobalPlumbingBoundaryLoop.localBoundaryMap negative (GlobalPlumbingBoundaryLoop.leftRadial a) :=
  flowboxMap_radial negative false a ha

theorem right_near_symm_lt (a : unitInterval) (ha : (3 : ℝ) / 4 < (a : ℝ)) :
    (unitInterval.symm a : ℝ) < 1 / 4 := by
  change 1 - (a : ℝ) < 1 / 4
  linarith

theorem flowboxMap_rightRadial (negative : Bool) (a : unitInterval) (ha : (3 : ℝ) / 4 < (a : ℝ)) :
    flowboxMap negative true (radialSource true (unitInterval.symm a) (right_near_symm_lt a ha)) =
      GlobalPlumbingBoundaryLoop.localBoundaryMap negative (GlobalPlumbingBoundaryLoop.rightRadial negative a) :=
  flowboxMap_radial negative true (unitInterval.symm a) (right_near_symm_lt a ha)

def outsideOffset (b : Bool) (a : unitInterval) : ℝ :=
  if b then 2 * (1 - (a : ℝ)) else 2 * (a : ℝ)

def outsideNear (b : Bool) (a : unitInterval) : Prop :=
  if b then 1 - GlobalPlumbingBoundarySeam.width / 2 < (a : ℝ)
  else (a : ℝ) < GlobalPlumbingBoundarySeam.width / 2

theorem outsideOffset_nonneg (b : Bool) (a : unitInterval) : 0 ≤ outsideOffset b a := by
  cases b <;> dsimp [outsideOffset] <;> linarith [a.2.1, a.2.2]

theorem outsideOffset_lt_width (b : Bool) (a : unitInterval) (ha : outsideNear b a) :
    outsideOffset b a < GlobalPlumbingBoundarySeam.width := by
  cases b <;> dsimp [outsideNear] at ha <;> dsimp [outsideOffset] <;> linarith

def outsideSource (b : Bool) (a : unitInterval) (ha : outsideNear b a) : CoordinateSource b :=
  centralPoint b (outsideOffset b a)
    (central_mem_source_nonneg b _ (outsideOffset_nonneg b a) (outsideOffset_lt_width b a ha))

theorem outsideSource_base (b : Bool) (a : unitInterval) (ha : outsideNear b a) :
    GlobalSelfPlumbing.center b + baseMap b (outsideSource b a ha).1 =
      GlobalPlumbingBoundaryLoop.outsideBasePath a := by
  change GlobalSelfPlumbing.center b + baseMap b (outsideOffset b a, 0) = _
  rw [baseMap_nonneg b _ (outsideOffset_nonneg b a)]
  cases b <;> apply Complex.ext <;>
    simp [outsideOffset, sideSign, GlobalSelfPlumbing.center,
      GlobalPlumbingBoundaryLoop.outsideBasePath, GlobalPlumbingBoundaryLoop.imaginary] <;> ring

/-- At either end of the outside segment, the other central branch is
exactly the original outside path, in its original parameter. -/
theorem flowboxMap_outsidePath (negative b : Bool) (a : unitInterval) (ha : outsideNear b a) :
    flowboxMap negative b (outsideSource b a ha) =
      GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative a := by
  let p := outsideSource b a ha
  have hi : (baseMap b p.1).im = portRadius := by
    change (baseMap b (outsideOffset b a, 0)).im = _
    rw [baseMap_nonneg b _ (outsideOffset_nonneg b a)]
    simp [GlobalPlumbingBoundaryLoop.imaginary]
  have hn : portRadius ≤ ‖baseMap b p.1‖ := by
    rw [← hi]
    exact Complex.im_le_norm _
  have hq : GlobalPlumbingBoundarySeam.highOutside b ⟨seamSource b p, hn⟩ =
      (GlobalPlumbingBoundaryLoop.outsideBoundaryPoint a : Outside) := by
    apply Prod.ext
    · apply Subtype.ext
      exact outsideSource_base b a ha
    · apply Subtype.ext
      exact radiusWindow_pi_div_two_zero normalRadius (by norm_num)
  apply Subtype.ext
  rw [flowboxMap_high_val negative b p hn, hq]
  rfl


theorem zero_mem_flowboxSource (b : Bool) : ((0, 0), 0) ∈ flowboxSource b :=
  ⟨zero_mem_baseSource b, by constructor <;> linarith [Real.pi_pos]⟩

theorem box_mem_flowboxSource (b : Bool) (p : (ℝ × ℝ) × ℝ)
    (ht : |p.1.1| < GlobalPlumbingBoundarySeam.width / 4)
    (hu : |p.1.2| < GlobalPlumbingBoundarySeam.width / 4)
    (hv : |p.2| < Real.pi) : p ∈ flowboxSource b :=
  ⟨box_mem_baseSource b p.1 ht hu, abs_lt.mp hv⟩

theorem flowbox_zero (negative b : Bool) :
    flowbox negative b ⟨((0, 0), 0), zero_mem_flowboxSource b⟩ =
      GlobalPlumbingBoundaryLoop.boundaryPort negative b :=
  flowboxMap_zero negative b

end Poincare4D.BoundaryPortFlowbox
