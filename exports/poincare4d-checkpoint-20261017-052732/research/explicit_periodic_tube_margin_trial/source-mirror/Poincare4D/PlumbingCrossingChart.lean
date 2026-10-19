import Poincare4D.KinkyPlumbing
import Poincare4D.KinkNormalCrossingChart

/-!
The actual compact local plumbing is embedded into the actual polynomial
sphere-core crossing chart. The complex plumbing coordinates are converted
isometrically to the two real coordinate planes. The numerical radii ensure
the entire compact crossing lies strictly inside the smooth chart domain.
The real parameter and the plumbing conjugation parameter remain independent;
no oriented-sign or framing comparison is asserted.
-/

noncomputable section

namespace Poincare4D.PlumbingCrossingChart

open Set Metric Topology
open DifferentialGeometry.Topology
open KinkyPlumbing
open ExplicitKinkCore

def normalRadius : ℝ := 1 / 8
def baseRadius : ℝ := 1 / 4

theorem radius_le : normalRadius ≤ baseRadius := by norm_num [normalRadius, baseRadius]
theorem normalRadius_pos : 0 < normalRadius := by norm_num [normalRadius]

abbrev Space (negative : Bool) := ClosedPlumbing negative radius_le
abbrev OuterTorus := sphere (0 : Plane) baseRadius × closedBall (0 : Plane) normalRadius

/-- The actual complex-to-Euclidean coordinate conversion on both factors. -/
def coordinates : Ambient ≃L[ℝ] (KinkNormalCrossingChart.E2 × KinkNormalCrossingChart.E2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.prodCongr
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

@[simp] theorem coordinates_apply (z : Ambient) :
    coordinates z =
      (Complex.orthonormalBasisOneI.repr z.1, Complex.orthonormalBasisOneI.repr z.2) := rfl

theorem radiusSq_eq_norm_sq (u : KinkNormalCrossingChart.E2) : KinkNormalCrossingChart.radiusSq u = ‖u‖ ^ 2 := by
  simpa [KinkNormalCrossingChart.radiusSq, Fin.sum_univ_succ] using (EuclideanSpace.real_norm_sq_eq u).symm

theorem planeDomain_of_norm_lt_one {u : KinkNormalCrossingChart.E2} (hu : ‖u‖ < 1) : u ∈ KinkNormalCrossingChart.planeDomain := by
  change KinkNormalCrossingChart.radiusSq u < 1
  rw [radiusSq_eq_norm_sq]
  nlinarith [norm_nonneg u]

/-- The whole compact physical crossing has a strict numerical margin from
the square-root singularity of the actual normal chart. -/
theorem norm_sum_coordinates_le {z : Ambient}
    (hz : z ∈ closedCrossSet normalRadius baseRadius) :
    ‖(coordinates z).1 + (coordinates z).2‖ ≤ 3 / 8 := by
  calc
    _ ≤ ‖(coordinates z).1‖ + ‖(coordinates z).2‖ := norm_add_le _ _
    _ = ‖z.1‖ + ‖z.2‖ := by simp
    _ ≤ 3 / 8 := by
      rcases hz with h | h
      · have hsum := add_le_add h.1 h.2
        norm_num [normalRadius, baseRadius] at hsum ⊢
        exact hsum
      · have hsum := add_le_add h.1 h.2
        norm_num [normalRadius, baseRadius] at hsum ⊢
        exact hsum

theorem coordinates_mem_source {z : Ambient}
    (hz : z ∈ closedCrossSet normalRadius baseRadius) : coordinates z ∈ KinkNormalCrossingChart.source :=
  planeDomain_of_norm_lt_one ((norm_sum_coordinates_le hz).trans_lt (by norm_num))

def physical (negative : Bool) : Space negative → Ambient := closedRealization negative radius_le

theorem physical_continuous (negative : Bool) : Continuous (physical negative) :=
  continuous_subtype_val.comp (closedPlumbingHomeomorph negative radius_le).continuous

theorem physical_injective (negative : Bool) : Function.Injective (physical negative) := by
  intro p q hpq
  exact (closedPlumbingHomeomorph negative radius_le).injective (Subtype.ext hpq)

theorem physical_mem_cross (negative : Bool) (p : Space negative) :
    physical negative p ∈ closedCrossSet normalRadius baseRadius :=
  (closedPlumbingHomeomorph negative radius_le p).2

theorem range_physical (negative : Bool) :
    Set.range (physical negative) = closedCrossSet normalRadius baseRadius := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact physical_mem_cross negative p
  · intro hz
    obtain ⟨p, hp⟩ := (closedPlumbingHomeomorph negative radius_le).surjective ⟨z, hz⟩
    exact ⟨p, congrArg Subtype.val hp⟩

/-- An actual map from the actual signed compact quotient into real four-space. -/
def embedding (s : ℝ) (negative : Bool) (p : Space negative) : E4 :=
  KinkNormalCrossingChart.crossingMap s (coordinates (physical negative p))

theorem embedding_continuous (s : ℝ) (negative : Bool) : Continuous (embedding s negative) :=
  (KinkNormalCrossingChart.crossingMap_contDiffOn s).continuousOn.comp_continuous
    (coordinates.continuous.comp (physical_continuous negative))
    (fun p => coordinates_mem_source (physical_mem_cross negative p))

/-- The actual inverse chart recovers the physical plumbing coordinates. -/
theorem inverse_embedding (s : ℝ) (hs : s ≠ 0) (negative : Bool) (p : Space negative) :
    KinkNormalCrossingChart.crossingInverse s (embedding s negative p) = coordinates (physical negative p) :=
  KinkNormalCrossingChart.crossing_left_inv s hs (coordinates_mem_source (physical_mem_cross negative p))

theorem embedding_injective (s : ℝ) (hs : s ≠ 0) (negative : Bool) :
    Function.Injective (embedding s negative) := by
  intro p q hpq
  have h := congrArg (KinkNormalCrossingChart.crossingInverse s) hpq
  rw [inverse_embedding s hs, inverse_embedding s hs] at h
  exact physical_injective negative (coordinates.injective h)

/-- Compactness of the actual quotient and the actual chart inverse prove a
closed embedding; no embedding or manifold conclusion is an input. -/
theorem isClosedEmbedding_embedding (s : ℝ) (hs : s ≠ 0) (negative : Bool) :
    IsClosedEmbedding (embedding s negative) :=
  (embedding_continuous s negative).isClosedEmbedding (embedding_injective s hs negative)

theorem embedding_mem_target (s : ℝ) (negative : Bool) (p : Space negative) :
    embedding s negative p ∈ KinkNormalCrossingChart.target := by
  change KinkNormalCrossingChart.base (KinkNormalCrossingChart.crossingMap s (coordinates (physical negative p))) ∈ KinkNormalCrossingChart.planeDomain
  rw [KinkNormalCrossingChart.base_crossingMap]
  exact coordinates_mem_source (physical_mem_cross negative p)

/-- The entire physical compact crossing is represented, with no smaller
unspecified subset substituted for the actual quotient realization. -/
theorem range_embedding (s : ℝ) (negative : Bool) :
    Set.range (embedding s negative) = KinkNormalCrossingChart.crossingMap s ''
      (coordinates '' closedCrossSet normalRadius baseRadius) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨coordinates (physical negative p),
      ⟨physical negative p, physical_mem_cross negative p, rfl⟩, rfl⟩
  · rintro ⟨uv, ⟨z, hz, rfl⟩, rfl⟩
    have hzrange : z ∈ Set.range (physical negative) := by rwa [range_physical]
    obtain ⟨p, hp⟩ := hzrange
    refine ⟨p, ?_⟩
    change KinkNormalCrossingChart.crossingMap s (coordinates (physical negative p)) = _
    rw [hp]

@[simp] theorem embedding_left (s : ℝ) (negative : Bool)
    (p : closedTube normalRadius baseRadius) :
    embedding s negative
      (adjunctionLower (i := closedPortInclusion radius_le) (closedPortTransition negative radius_le) p) =
      KinkNormalCrossingChart.crossingMap s (Complex.orthonormalBasisOneI.repr (p : Ambient).1,
        Complex.orthonormalBasisOneI.repr (p : Ambient).2) := rfl

@[simp] theorem embedding_right (s : ℝ) (negative : Bool)
    (p : closedTube normalRadius baseRadius) :
    embedding s negative
      (adjunctionCell (closedPortInclusion radius_le) (closedPortTransition negative radius_le) p) =
      KinkNormalCrossingChart.crossingMap s (Complex.orthonormalBasisOneI.repr (planeTwist negative (p : Ambient).2),
        Complex.orthonormalBasisOneI.repr (planeTwist negative (p : Ambient).1)) := rfl

def coreTube (z : closedBall (0 : Plane) baseRadius) : closedTube normalRadius baseRadius :=
  ⟨(z, 0), ⟨mem_closedBall_zero_iff.mp z.2, by norm_num [normalRadius]⟩⟩

def leftCore (negative : Bool) (z : closedBall (0 : Plane) baseRadius) : Space negative :=
  adjunctionLower (i := closedPortInclusion radius_le) (closedPortTransition negative radius_le) (coreTube z)

def rightCore (negative : Bool) (z : closedBall (0 : Plane) baseRadius) : Space negative :=
  adjunctionCell (closedPortInclusion radius_le) (closedPortTransition negative radius_le) (coreTube z)

def branchParameter (z : closedBall (0 : Plane) baseRadius) : KinkNormalCrossingChart.planeDomain :=
  ⟨Complex.orthonormalBasisOneI.repr (z : Plane), planeDomain_of_norm_lt_one (by
    rw [LinearIsometryEquiv.norm_map]
    exact (mem_closedBall_zero_iff.mp z.2).trans_lt (by norm_num [baseRadius]))⟩

def twistDisk (negative : Bool) (z : closedBall (0 : Plane) baseRadius) :
    closedBall (0 : Plane) baseRadius :=
  ⟨planeTwist negative z, mem_closedBall_zero_iff.mpr (by
    rw [norm_planeTwist]; exact mem_closedBall_zero_iff.mp z.2)⟩

@[simp] theorem twistDisk_false (z : closedBall (0 : Plane) baseRadius) :
    twistDisk false z = z := rfl

@[simp] theorem twistDisk_true_val (z : closedBall (0 : Plane) baseRadius) :
    (twistDisk true z : Plane) = star (z : Plane) := rfl

/-- The left physical core is exactly the actual northern sphere branch. -/
theorem embedding_leftCore (s : ℝ) (negative : Bool) (z : closedBall (0 : Plane) baseRadius) :
    embedding s negative (leftCore negative z) = core s (KinkNormalCrossingChart.northSphere (branchParameter z)) := by
  change KinkNormalCrossingChart.crossingMap s (Complex.orthonormalBasisOneI.repr (z : Plane),
    Complex.orthonormalBasisOneI.repr 0) = _
  rw [map_zero]
  exact KinkNormalCrossingChart.crossingMap_north_axis s (branchParameter z)

/-- The signed swap sends the right core to the actual southern branch with
its explicit conjugated parameter. The independent real parameter is retained. -/
theorem embedding_rightCore (s : ℝ) (negative : Bool) (z : closedBall (0 : Plane) baseRadius) :
    embedding s negative (rightCore negative z) =
      core s (KinkNormalCrossingChart.southSphere (branchParameter (twistDisk negative z))) := by
  change KinkNormalCrossingChart.crossingMap s (Complex.orthonormalBasisOneI.repr (planeTwist negative 0),
    Complex.orthonormalBasisOneI.repr (planeTwist negative z)) = _
  rw [map_zero, map_zero]
  exact KinkNormalCrossingChart.crossingMap_south_axis s (branchParameter (twistDisk negative z))

def leftOuter (negative : Bool) : OuterTorus → Space negative := outerSolidTorus radius_le negative

def rightOuter (negative : Bool) (p : OuterTorus) : Space negative :=
  adjunctionCell (closedPortInclusion radius_le) (closedPortTransition negative radius_le)
    ⟨(p.1, p.2),
      ⟨(mem_sphere_zero_iff_norm.mp p.1.2).le, mem_closedBall_zero_iff.mp p.2.2⟩⟩

theorem embedding_leftOuter (s : ℝ) (negative : Bool) (p : OuterTorus) :
    embedding s negative (leftOuter negative p) =
      KinkNormalCrossingChart.crossingMap s (Complex.orthonormalBasisOneI.repr (p.1 : Plane),
        Complex.orthonormalBasisOneI.repr (p.2 : Plane)) := rfl

theorem embedding_rightOuter (s : ℝ) (negative : Bool) (p : OuterTorus) :
    embedding s negative (rightOuter negative p) = KinkNormalCrossingChart.crossingMap s
      (Complex.orthonormalBasisOneI.repr (planeTwist negative (p.2 : Plane)),
        Complex.orthonormalBasisOneI.repr (planeTwist negative (p.1 : Plane))) := rfl

theorem inverse_leftOuter_coordinates (s : ℝ) (hs : s ≠ 0) (negative : Bool) (p : OuterTorus) :
    KinkNormalCrossingChart.crossingInverse s (embedding s negative (leftOuter negative p)) =
      (Complex.orthonormalBasisOneI.repr (p.1 : Plane),
        Complex.orthonormalBasisOneI.repr (p.2 : Plane)) :=
  inverse_embedding s hs negative (leftOuter negative p)

theorem inverse_rightOuter_coordinates (s : ℝ) (hs : s ≠ 0) (negative : Bool) (p : OuterTorus) :
    KinkNormalCrossingChart.crossingInverse s (embedding s negative (rightOuter negative p)) =
      (Complex.orthonormalBasisOneI.repr (planeTwist negative (p.2 : Plane)),
        Complex.orthonormalBasisOneI.repr (planeTwist negative (p.1 : Plane))) :=
  inverse_embedding s hs negative (rightOuter negative p)

end Poincare4D.PlumbingCrossingChart
