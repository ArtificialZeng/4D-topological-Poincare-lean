import Poincare4D.GeneralFiniteNormalSection
import Poincare4D.FiniteKinkOutsideAtlas
import Poincare4D.GlobalPushOffCoordinates

/-! Genuine open ambient and source charts for the finite-kink normal
push-off. Every local formula is on an entire open source neighborhood.
The ordered crossing frame is read from those actual affine formulas. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteNormalGerms
open Set Metric Topology Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk localSheet)
open FiniteKinkCore
open FiniteKinkPorts (Label)
open FiniteNormalPushOff
variable {n : ℕ}

def outsideSource (n : ℕ) : Set Ambient :=
  {p | p.1 ∈ FiniteKinkAtlas.freeBase n ∧ ‖p.2‖ < normalRadius}

theorem isOpen_outsideSource (n : ℕ) : IsOpen (outsideSource n) :=
  ((FiniteKinkAtlas.isOpen_freeBase n).preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm continuous_const)

def outsideLift : outsideSource n → FiniteKinkPorts.Outside n := fun p =>
  (⟨p.1.1, FiniteKinkAtlas.freeBase_subset n p.2.1⟩,
    ⟨p.1.2, mem_closedBall_zero_iff.mpr p.2.2.le⟩)

theorem continuous_outsideLift : Continuous (outsideLift (n := n)) :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

def outsideCoordinates : FiniteKinkPorts.Outside n → Ambient := fun p => (p.1, p.2)

theorem isEmbedding_outsideCoordinates : IsEmbedding (outsideCoordinates (n := n)) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

theorem isEmbedding_outsideLift : IsEmbedding (outsideLift (n := n)) :=
  .of_comp continuous_outsideLift isEmbedding_outsideCoordinates.continuous IsEmbedding.subtypeVal

def outsideRegion (n : ℕ) : Set (FiniteKinkPorts.Outside n) :=
  outsideCoordinates ⁻¹' outsideSource n

theorem isOpen_outsideRegion (n : ℕ) : IsOpen (outsideRegion n) :=
  (isOpen_outsideSource n).preimage isEmbedding_outsideCoordinates.continuous

theorem range_outsideLift : range (outsideLift (n := n)) = outsideRegion n := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hp
    exact ⟨⟨outsideCoordinates p, hp⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩

theorem isOpenEmbedding_outsideLift : IsOpenEmbedding (outsideLift (n := n)) := by
  refine ⟨isEmbedding_outsideLift, ?_⟩
  rw [range_outsideLift]
  exact isOpen_outsideRegion n

theorem outsideLift_misses_ports (p : outsideSource n) :
    outsideLift p ∉ range (FiniteKinkPorts.outsidePort (n := n)) := by
  rintro ⟨a, ha⟩
  have he : FiniteKinkPorts.center a.1 + (a.2.1 : Plane) = p.1.1 :=
    congrArg (fun q : FiniteKinkPorts.Outside n => (q.1 : Plane)) ha
  have hgt := p.2.1.2 a.1
  rw [← he, dist_eq_norm, add_sub_cancel_left, mem_sphere_zero_iff_norm.mp a.2.1.2] at hgt
  exact lt_irrefl _ hgt

def outsideChart (sign : Fin n → Bool) : outsideSource n → FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ outsideLift

theorem isOpenEmbedding_outsideChart (sign : Fin n → Bool) : IsOpenEmbedding (outsideChart sign) := by
  let j : outsideSource n → AdjunctionOffTrace.ParentAway (FiniteKinkPorts.outsidePort (n := n)) :=
    fun p => ⟨outsideLift p, outsideLift_misses_ports p⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp _
      (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact isOpenEmbedding_outsideLift
  exact (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range).comp hj

def outsideRangeHomeomorph (sign : Fin n → Bool) :
    outsideSource n ≃ₜ range (outsideChart sign) :=
  (isOpenEmbedding_outsideChart sign).isEmbedding.toHomeomorph

theorem isOpenEmbedding_localLift (negative : Bool) :
    IsOpenEmbedding (GlobalPlumbingInteriorCharts.localLift negative) := by
  refine ⟨GlobalPlumbingInteriorCharts.isEmbedding_localLift negative, ?_⟩
  rw [GlobalPlumbingInteriorCharts.range_localLift]
  exact GlobalPlumbingInteriorCharts.isOpen_localRegion negative

theorem localLift_misses_ports (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalPlumbingInteriorCharts.localSource) :
    (⟨k, GlobalPlumbingInteriorCharts.localLift (sign k) p⟩ : FiniteKinkPlumbing.LocalPatches sign) ∉
      range (FiniteKinkPlumbing.localPorts sign) := by
  rintro ⟨⟨⟨j, b⟩, q⟩, he⟩
  have hj : j = k := congrArg Sigma.fst he
  subst j
  have hm : GlobalPlumbingInteriorCharts.localLift (sign k) p ∈
      GlobalPlumbingInteriorCharts.localRegion (sign k) := by
    rw [← GlobalPlumbingInteriorCharts.range_localLift]
    exact mem_range_self p
  have heq : GlobalSelfPlumbing.localPorts (sign k) (b, q) =
      GlobalPlumbingInteriorCharts.localLift (sign k) p := eq_of_heq (Sigma.mk.inj he).2
  exact GlobalPlumbingInteriorCharts.localPorts_not_mem_localRegion (sign k) (b, q) (heq ▸ hm)

def localChart (sign : Fin n → Bool) (k : Fin n) :
    GlobalPlumbingInteriorCharts.localSource → FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.localInclusion sign k ∘ GlobalPlumbingInteriorCharts.localLift (sign k)

theorem isOpenEmbedding_localChart (sign : Fin n → Bool) (k : Fin n) :
    IsOpenEmbedding (localChart sign k) := by
  let j : GlobalPlumbingInteriorCharts.localSource →
      AdjunctionOffTrace.CellAway (FiniteKinkPlumbing.localPorts sign) :=
    fun p => ⟨⟨k, GlobalPlumbingInteriorCharts.localLift (sign k) p⟩, localLift_misses_ports sign k p⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp _
      (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.sigmaMk.comp (isOpenEmbedding_localLift (sign k))
  exact (AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
    (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range).comp hj

def localRangeHomeomorph (sign : Fin n → Bool) (k : Fin n) :
    GlobalPlumbingInteriorCharts.localSource ≃ₜ range (localChart sign k) :=
  (isOpenEmbedding_localChart sign k).isEmbedding.toHomeomorph

theorem holeCoordinate_sourceHolePoint (a : Label n) (z : SmallDisk) :
    holeCoordinate a ⟨sourceHolePoint a z, sourceHolePoint_mem_hole a z⟩ = z := by
  apply Subtype.ext
  change FiniteKinkPorts.center a + (z : Plane) - FiniteKinkPorts.center a = (z : Plane)
  abel

def holeSourceChart (r : ℝ) (hr : r ≤ portRadius) (a : Label n) (z : ball (0 : Plane) r) :
    SourceDisk n := sourceHolePoint a ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp z.property).le.trans hr)⟩

theorem isOpenEmbedding_holeSourceChart (r : ℝ) (hr : r ≤ portRadius) (a : Label n) :
    IsOpenEmbedding (holeSourceChart r hr a) := by
  have hm : MapsTo (Homeomorph.addLeft (FiniteKinkPorts.center a))
      (ball (0 : Plane) r) (closedBall (0 : Plane) (FiniteKinkPorts.outerRadius n)) := by
    intro z hz
    exact (holeSourceChart r hr a ⟨z, hz⟩).property
  exact (Homeomorph.addLeft (FiniteKinkPorts.center a)).isOpenEmbedding.restrict hm isOpen_ball

@[simp] theorem holeSourceChart_zero (r : ℝ) (hr : r ≤ portRadius) (hp : 0 < r) (a : Label n) :
    holeSourceChart r hr a ⟨0, mem_ball_self hp⟩ = sourceCenter a := by
  apply Subtype.ext
  simp [holeSourceChart, sourceHolePoint, sourceCenter]

theorem pushOff_holeSourceChart (sign : Fin n → Bool) (a : Label n) (w : NormalDisk)
    (z : ball (0 : Plane) normalRadius) :
    pushOff sign w (holeSourceChart normalRadius (by norm_num) a z) =
      localChart sign a.1 ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 w z,
        GlobalPushOffCoordinates.affineSheet_mem_localSource (sign a.1) a.2 w
          (mem_ball_zero_iff.mp z.property)⟩ := by
  let v : SmallDisk := ⟨(z : Plane), mem_closedBall_zero_iff.mpr
    ((mem_ball_zero_iff.mp z.property).le.trans (by norm_num : normalRadius ≤ portRadius))⟩
  change pushOff sign w (sourceHolePoint a v) = _
  rw [pushOff_on_holePiece sign a w ⟨_, sourceHolePoint_mem_hole a v⟩]
  simp only [holePush, holeCoordinate_sourceHolePoint]
  exact congrArg (FiniteKinkPlumbing.localInclusion sign a.1)
    (GlobalPushOffCoordinates.localSheet_eq_localLift (sign a.1) a.2 w v _)

theorem core_holeSourceChart (sign : Fin n → Bool) (a : Label n)
    (z : ball (0 : Plane) portRadius) :
    coreDisk sign (holeSourceChart portRadius le_rfl a z) =
      localChart sign a.1 ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 0 z,
        GlobalPushOffCoordinates.affineCore_mem_localSource (sign a.1) a.2
          (mem_ball_zero_iff.mp z.property)⟩ := by
  let v : SmallDisk := ⟨(z : Plane), mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp z.property).le⟩
  change coreDisk sign (sourceHolePoint a v) = _
  rw [core_on_holePiece sign a ⟨_, sourceHolePoint_mem_hole a v⟩]
  simp only [holeCore, holeCoordinate_sourceHolePoint]
  apply congrArg (FiniteKinkPlumbing.localInclusion sign a.1)
  rw [← GlobalPlumbingPushOff.localSheet_zero]
  exact GlobalPushOffCoordinates.localSheet_eq_localLift (sign a.1) a.2 GlobalPlumbingCore.normalZero v _

theorem pushOff_hole_inverse (sign : Fin n → Bool) (a : Label n) (w : NormalDisk)
    (z : ball (0 : Plane) normalRadius) :
    (localRangeHomeomorph sign a.1).symm
      ⟨pushOff sign w (holeSourceChart normalRadius (by norm_num) a z),
        ⟨_, (pushOff_holeSourceChart sign a w z).symm⟩⟩ =
      ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 w z,
        GlobalPushOffCoordinates.affineSheet_mem_localSource (sign a.1) a.2 w
          (mem_ball_zero_iff.mp z.property)⟩ := by
  apply (localRangeHomeomorph sign a.1).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (pushOff_holeSourceChart sign a w z)

theorem core_hole_inverse (sign : Fin n → Bool) (a : Label n)
    (z : ball (0 : Plane) portRadius) :
    (localRangeHomeomorph sign a.1).symm
      ⟨coreDisk sign (holeSourceChart portRadius le_rfl a z),
        ⟨_, (core_holeSourceChart sign a z).symm⟩⟩ =
      ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 0 z,
        GlobalPushOffCoordinates.affineCore_mem_localSource (sign a.1) a.2
          (mem_ball_zero_iff.mp z.property)⟩ := by
  apply (localRangeHomeomorph sign a.1).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (core_holeSourceChart sign a z)

theorem displacedCorePoint_holeSourceChart (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) :
    displacedCorePoint sign a w = holeSourceChart portRadius le_rfl a
      (GlobalPushOffCoordinates.displacedCoordinate (sign a.1) w) := rfl

theorem crossing_in_open_chart (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) :
    crossing sign w a ∈ range (localChart sign a.1) := by
  have h := pushOff_holeSourceChart sign a w ⟨0, mem_ball_self (by norm_num : 0 < normalRadius)⟩
  rw [holeSourceChart_zero normalRadius (by norm_num) (by norm_num)] at h
  exact ⟨_, h.symm⟩

def intersectionFrame (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 (w : Plane)) 0).coprod
    (fderiv ℝ (GlobalPushOffCoordinates.affineSheet (sign a.1) (!a.2) 0)
      (KinkyPlumbing.planeTwist (sign a.1) (w : Plane)))

theorem bijective_intersectionFrame (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) :
    Bijective (intersectionFrame sign a w) :=
  GlobalPushOffCoordinates.bijective_intersectionFrame (sign a.1) a.2 w

theorem det_intersectionFrame (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) :
    (intersectionFrame sign a w).toLinearMap.det = if sign a.1 then (-1 : ℝ) else 1 :=
  GlobalPushOffCoordinates.det_intersectionFrame (sign a.1) a.2 w

end Poincare4D.FiniteNormalGerms
