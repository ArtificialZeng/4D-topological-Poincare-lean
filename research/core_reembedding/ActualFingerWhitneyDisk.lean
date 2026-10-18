import ActualFingerPair
import FingerWhitneyDisk

/-! The explicit Whitney disk placed in the original finite plumbing space.
All its boundary and interior points are tested against the actual two sheet
images.  The whole disk has a genuine open normal-neighborhood chart.  No
Whitney framing, arbitrary disk construction, or global cancellation follows
merely from these conclusions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualFingerWhitneyDisk
open Set Metric Topology KinkyPlumbing
open FingerWhitneyDisk ActualFingerPair
variable {n : ℕ} {s : ℝ}

/-- The nonzero parameter is small enough for the same fixed actual chart. -/
def positiveTime (hs0 : 0 < s) (hs : s ≤ 1 / 128) : Time :=
  ⟨s ^ 2, by constructor <;> nlinarith⟩

def basePoint (hs0 : 0 < s) (hs : s ≤ 1 / 128) (z : lens s) : Source :=
  ⟨((z : Plane).re : Plane), mem_ball_zero_iff.mpr (by
    have hb := (coordinate_bounds hs0.le z.2).1
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith)⟩

def normalPoint (hs0 : 0 < s) (hs : s ≤ 1 / 128) (z : lens s) : NormalSource :=
  ⟨((z : Plane).im : Plane), mem_ball_zero_iff.mpr (by
    have hb := (coordinate_bounds hs0.le z.2).2
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num [GlobalSelfPlumbing.normalRadius]
    nlinarith)⟩

def diskCoordinatesActual (hs0 : 0 < s) (hs : s ≤ 1 / 128) (z : lens s) :
    FiniteNormalGerms.outsideSource n :=
  ambientCoordinates (basePoint hs0 hs z, normalPoint hs0 hs z)

def actualDisk (sign : Fin n → Bool) (hs0 : 0 < s) (hs : s ≤ 1 / 128) (z : lens s) :
    FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign (diskCoordinatesActual hs0 hs z)

theorem continuous_actualDisk (sign : Fin n → Bool) (hs0 : 0 < s) (hs : s ≤ 1 / 128) :
    Continuous (actualDisk sign hs0 hs) :=
  (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp
    ((continuous_planeInclusion.comp continuous_subtype_val).subtype_mk _)

theorem isClosedEmbedding_actualDisk (sign : Fin n → Bool)
    (hs0 : 0 < s) (hs : s ≤ 1 / 128) : IsClosedEmbedding (actualDisk sign hs0 hs) := by
  let : CompactSpace (lens s) := isCompact_iff_compactSpace.mp (isCompact_lens hs0.le)
  apply (continuous_actualDisk sign hs0 hs).isClosedEmbedding
  intro z v h
  have he := (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective h
  apply Subtype.ext
  exact isClosedEmbedding_planeInclusion.injective (congrArg Subtype.val he)

/-- Complete inverse-chart coordinates on the entire closed disk. -/
theorem actualDisk_chart_read (sign : Fin n → Bool) (hs0 : 0 < s) (hs : s ≤ 1 / 128)
    (z : lens s) :
    ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm
      ⟨actualDisk sign hs0 hs z, ⟨diskCoordinatesActual hs0 hs z, rfl⟩⟩ : Ambient) =
      planeInclusion z :=
  congrArg Subtype.val ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm_apply_apply
    (diskCoordinatesActual hs0 hs z))

/-- The entire upper arc, including both double-point endpoints. -/
theorem actualDisk_upper (sign : Fin n → Bool) (hs0 : 0 < s) (hs : s ≤ 1 / 128)
    (z : lens s) (hz : (z : Plane).im = 0) :
    actualDisk sign hs0 hs z = fixed sign (basePoint hs0 hs z) := by
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  exact Prod.ext rfl (by simp [diskCoordinatesActual, ambientCoordinates, fixedCoordinates,
    normalPoint, hz])

/-- The entire lower arc agrees with the actual cutoff sheet, with all
source parameters retained rather than only equality of images. -/
theorem actualDisk_lower (sign : Fin n → Bool) (hs0 : 0 < s) (hs : s ≤ 1 / 128)
    (z : lens s) (hz : (z : Plane).im = (z : Plane).re ^ 2 - s ^ 2) :
    actualDisk sign hs0 hs z = moving sign (positiveTime hs0 hs) (basePoint hs0 hs z) := by
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  change planeInclusion z = RelativeFingerPair.sheet (s ^ 2) ((z : Plane).re : Plane)
  have he := lower_arc_relative (s := s) (by linarith)
    ((coordinate_bounds hs0.le z.2).1)
  have hz' : ((z : Plane).re : Plane) +
      (((z : Plane).re ^ 2 - s ^ 2 : ℝ) : Plane) * Complex.I = (z : Plane) := by
    exact Complex.ext (by simp [pow_two]) (by simpa [pow_two] using hz.symm)
  rwa [hz'] at he

theorem actualDisk_mem_fixed_iff (sign : Fin n → Bool) (hs0 : 0 < s)
    (hs : s ≤ 1 / 128) (z : lens s) :
    actualDisk sign hs0 hs z ∈ range (fixed sign) ↔ (z : Plane).im = 0 := by
  change ambient sign (basePoint hs0 hs z, normalPoint hs0 hs z) ∈ _ ↔ _
  rw [mem_fixed_range_iff]
  exact Complex.ofReal_eq_zero

theorem actualDisk_mem_moving_iff (sign : Fin n → Bool) (hs0 : 0 < s)
    (hs : s ≤ 1 / 128) (z : lens s) :
    actualDisk sign hs0 hs z ∈ range (moving sign (positiveTime hs0 hs)) ↔
      (z : Plane).im = (z : Plane).re ^ 2 - s ^ 2 := by
  constructor
  · rintro ⟨v, hv⟩
    have he := (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective hv
    have hp : RelativeFingerPair.sheet (s ^ 2) v = planeInclusion z := congrArg Subtype.val he
    exact (mem_relative_moving_iff hs0 (by linarith) z.2).mp ⟨v, hp⟩
  · intro h
    exact ⟨basePoint hs0 hs z, (actualDisk_lower sign hs0 hs z h).symm⟩

/-- The whole actual closed disk intersects the whole actual sheet images
exactly at its boundary, including the two shared corners. -/
theorem actualDisk_meets_sheets_iff_frontier (sign : Fin n → Bool) (hs0 : 0 < s)
    (hs : s ≤ 1 / 128) (z : lens s) :
    actualDisk sign hs0 hs z ∈ range (fixed sign) ∪
      range (moving sign (positiveTime hs0 hs)) ↔ (z : Plane) ∈ frontier (lens s) := by
  rw [mem_union, actualDisk_mem_fixed_iff, actualDisk_mem_moving_iff, frontier_lens]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

theorem actualDisk_interior_disjoint (sign : Fin n → Bool) (hs0 : 0 < s)
    (hs : s ≤ 1 / 128) (z : lens s) (hz : (z : Plane) ∈ interior (lens s)) :
    actualDisk sign hs0 hs z ∉ range (fixed sign) ∪
      range (moving sign (positiveTime hs0 hs)) := by
  rw [actualDisk_meets_sheets_iff_frontier]
  exact fun h => h.2 hz

/-- An actual embedded closed unit disk, with the previous entire boundary
and interior statements pulled back through its proved parameterization. -/
def fromUnitDiskActual (sign : Fin n → Bool) (hs0 : 0 < s) (hs : s ≤ 1 / 128) :
    closedBall (0 : Plane) 1 → FiniteKinkPlumbing.Space sign :=
  actualDisk sign hs0 hs ∘ (diskCoordinates hs0).symm

theorem isClosedEmbedding_fromUnitDiskActual (sign : Fin n → Bool)
    (hs0 : 0 < s) (hs : s ≤ 1 / 128) : IsClosedEmbedding (fromUnitDiskActual sign hs0 hs) :=
  (isClosedEmbedding_actualDisk sign hs0 hs).comp (diskCoordinates hs0).symm.isClosedEmbedding

/-- The actual disk's entire normal neighborhood, with no frozen phase. -/
def neighborhoodDomain (n : ℕ) : Set Ambient :=
  FingerWhitneyDisk.neighborhood ⁻¹' FiniteNormalGerms.outsideSource n

def actualNeighborhood (sign : Fin n → Bool) (p : neighborhoodDomain n) :
    FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign ⟨FingerWhitneyDisk.neighborhood p, p.2⟩

theorem isOpen_neighborhoodDomain (n : ℕ) : IsOpen (neighborhoodDomain n) :=
  (FiniteNormalGerms.isOpen_outsideSource n).preimage FingerWhitneyDisk.neighborhood.continuous

theorem isOpenEmbedding_actualNeighborhood (sign : Fin n → Bool) :
    IsOpenEmbedding (actualNeighborhood sign) := by
  apply (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).comp
  exact FingerWhitneyDisk.neighborhood.isOpenEmbedding.restrict
    (fun _ hp => hp) (isOpen_neighborhoodDomain n)

theorem disk_zero_mem_neighborhoodDomain (hs0 : 0 < s) (hs : s ≤ 1 / 128) (z : lens s) :
    ((z : Plane), (0 : Plane)) ∈ neighborhoodDomain n := by
  change FingerWhitneyDisk.neighborhood ((z : Plane), 0) ∈ FiniteNormalGerms.outsideSource n
  rw [FingerWhitneyDisk.neighborhood_zero]
  exact (diskCoordinatesActual (n := n) hs0 hs z).2

theorem actualNeighborhood_zero (sign : Fin n → Bool) (hs0 : 0 < s)
    (hs : s ≤ 1 / 128) (z : lens s) :
    actualNeighborhood sign ⟨((z : Plane), 0), disk_zero_mem_neighborhoodDomain hs0 hs z⟩ =
      actualDisk sign hs0 hs z := by
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  exact FingerWhitneyDisk.neighborhood_zero z

end Poincare4D.CoreReembedding.ActualFingerWhitneyDisk
