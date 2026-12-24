import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Handle.Defs
import Submission.P4D.DifferentialGeometry.Topology.Attachment.Union
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

/-!
# A signed local plumbing with an actual Hausdorff realization

Two copies of an open tubular polydisk are glued along their smaller open
polydisk by a signed exchange of base and normal coordinates.  The quotient
is proved homeomorphic to the corresponding open crossing in `ℂ × ℂ`.
Thus Hausdorffness and the local manifold geometry are consequences of an
explicit realization, not assumptions about a raw open-port quotient.

`negative = true` conjugates both exchanged complex coordinates.  On the
second core branch this reverses its real orientation; the crossing frame
below detects that sign by its determinant.

This is a local plumbing primitive.  It is not a complete self-plumbing of
one connected disk, or a kinky handle with marked attaching region.
-/

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace Poincare4D.KinkyPlumbing

abbrev Plane := ℂ
abbrev Ambient := Plane × Plane

theorem finrank_ambient : Module.finrank ℝ Ambient = 4 := by
  simp [Ambient, Plane, Module.finrank_prod, Complex.finrank_real_complex]

/-- Conjugation in the negative plumbing and identity in the positive one. -/
def planeTwist (negative : Bool) : Plane ≃L[ℝ] Plane :=
  if negative then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ Plane

@[simp] theorem planeTwist_involutive (negative : Bool) (z : Plane) :
    planeTwist negative (planeTwist negative z) = z := by
  cases negative <;> simp [planeTwist]

@[simp] theorem norm_planeTwist (negative : Bool) (z : Plane) :
    ‖planeTwist negative z‖ = ‖z‖ := by
  cases negative <;> simp [planeTwist]

/-- The actual signed coordinate interchange used in the open-port gluing. -/
def signedSwap (negative : Bool) : Ambient ≃L[ℝ] Ambient :=
  (ContinuousLinearEquiv.prodComm ℝ Plane Plane).trans
    ((planeTwist negative).prodCongr (planeTwist negative))

@[simp] theorem signedSwap_apply (negative : Bool) (z : Ambient) :
    signedSwap negative z = (planeTwist negative z.2, planeTwist negative z.1) := rfl

@[simp] theorem signedSwap_involutive (negative : Bool) (z : Ambient) :
    signedSwap negative (signedSwap negative z) = z := by
  simp only [signedSwap_apply, planeTwist_involutive]

/-- A long base disk with a smaller normal disk. -/
def tube (r R : ℝ) : Set Ambient := {z | ‖z.1‖ < R ∧ ‖z.2‖ < r}

/-- The actual open overlap port in either copy of the tube. -/
def port (r : ℝ) : Set Ambient := {z | ‖z.1‖ < r ∧ ‖z.2‖ < r}

/-- The ambient crossing of the two tubular neighborhoods. -/
def crossSet (r R : ℝ) : Set Ambient := tube r R ∪ tube R r

theorem isOpen_tube (r R : ℝ) : IsOpen (tube r R) :=
  (isOpen_lt (continuous_fst.norm) continuous_const).inter
    (isOpen_lt (continuous_snd.norm) continuous_const)

theorem isOpen_port (r : ℝ) : IsOpen (port r) := isOpen_tube r r

theorem isOpen_crossSet (r R : ℝ) : IsOpen (crossSet r R) :=
  (isOpen_tube r R).union (isOpen_tube R r)

def portInclusion {r R : ℝ} (hrR : r ≤ R) : port r → tube r R :=
  fun p => ⟨p, p.2.1.trans_le hrR, p.2.2⟩

def portTransition (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    port r → tube r R :=
  fun p => ⟨signedSwap negative p, by
    exact ⟨by simpa using p.2.2.trans_le hrR, by simpa using p.2.1⟩⟩

/-- The second tube's physical embedding into the same ambient four-space. -/
def rightTubeMap (negative : Bool) (r R : ℝ) : tube r R → Ambient :=
  fun p => signedSwap negative p

theorem continuous_rightTubeMap (negative : Bool) (r R : ℝ) :
    Continuous (rightTubeMap negative r R) :=
  (signedSwap negative).continuous.comp continuous_subtype_val

theorem isOpenMap_rightTubeMap (negative : Bool) (r R : ℝ) :
    IsOpenMap (rightTubeMap negative r R) :=
  (signedSwap negative).toHomeomorph.isOpenMap.comp (isOpen_tube r R).isOpenMap_subtype_val

theorem range_rightTubeMap (negative : Bool) (r R : ℝ) :
    range (rightTubeMap negative r R) = tube R r := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨by simpa [rightTubeMap, tube] using p.2.2,
      by simpa [rightTubeMap, tube] using p.2.1⟩
  · intro hz
    refine ⟨⟨signedSwap negative z, ?_⟩, ?_⟩
    · exact ⟨by simpa [tube] using hz.2, by simpa [tube] using hz.1⟩
    · exact signedSwap_involutive negative z

/-- An actual quotient of two tube copies, with precisely the signed port identification. -/
abbrev Plumbing (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :=
  DifferentialGeometry.Topology.AdjunctionSpace (portInclusion hrR)
    (portTransition negative hrR)

private theorem port_coherence (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (p : port r) :
    (portTransition negative hrR p : Ambient) =
      rightTubeMap negative r R (portInclusion hrR p) := rfl

private theorem overlap_exhausted (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (p : tube r R) (hp : rightTubeMap negative r R p ∈ tube r R) :
    p ∈ range (portInclusion hrR) := by
  have hp₁ : ‖(p : Ambient).1‖ < r := by
    simpa [rightTubeMap, tube] using hp.2
  exact ⟨⟨p, hp₁, p.2.2⟩, rfl⟩

/-- The quotient's canonical realization.  The next theorem proves this is a
homeomorphism; it is not an imposed topology on the quotient. -/
def quotientRealization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    Plumbing negative hrR → (tube r R ∪ range (rightTubeMap negative r R) : Set Ambient) :=
  DifferentialGeometry.Topology.adjunctionRealization (tube r R)
    (portInclusion hrR) (rightTubeMap negative r R) (portTransition negative hrR)
    (port_coherence negative hrR)

theorem bijective_quotientRealization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    Function.Bijective (quotientRealization negative hrR) := by
  refine ⟨?_, DifferentialGeometry.Topology.adjunctionRealization_surjective _ _ _ _⟩
  apply DifferentialGeometry.Topology.adjunctionRealization_injective
  · exact (signedSwap negative).injective.comp Subtype.val_injective
  · exact overlap_exhausted negative hrR

theorem continuous_quotientRealization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    Continuous (quotientRealization negative hrR) :=
  DifferentialGeometry.Topology.continuous_adjunctionRealization _ _ _ _
    (continuous_rightTubeMap negative r R)

theorem isOpenMap_quotientRealization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    IsOpenMap (quotientRealization negative hrR) := by
  apply IsOpenMap.of_comp
    (DifferentialGeometry.Topology.continuous_adjunctionMk (portInclusion hrR)
      (portTransition negative hrR))
    (DifferentialGeometry.Topology.isQuotientMap_adjunctionMk (portInclusion hrR)
      (portTransition negative hrR)).surjective
  exact ((isOpenMap_rightTubeMap negative r R).subtype_mk _).sumElim
    ((isOpen_tube r R).isOpenMap_subtype_val.subtype_mk _)

/-- The actual open-port quotient is the actual crossing open subset of real four-space. -/
def plumbingHomeomorph (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    Plumbing negative hrR ≃ₜ crossSet r R :=
  ((Equiv.ofBijective (quotientRealization negative hrR)
    (bijective_quotientRealization negative hrR)).toHomeomorphOfContinuousOpen
      (continuous_quotientRealization negative hrR) (isOpenMap_quotientRealization negative hrR)).trans
    (Homeomorph.setCongr (by rw [range_rightTubeMap]; rfl))

theorem t2Space_plumbing (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    T2Space (Plumbing negative hrR) :=
  (plumbingHomeomorph negative hrR).symm.t2Space

/-- Local coordinates from the genuine quotient into ambient four-space. -/
def realization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    Plumbing negative hrR → Ambient :=
  fun p => plumbingHomeomorph negative hrR p

theorem isOpenEmbedding_realization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    IsOpenEmbedding (realization negative hrR) :=
  (isOpen_crossSet r R).isOpenEmbedding_subtypeVal.comp
    (plumbingHomeomorph negative hrR).isOpenEmbedding

@[simp] theorem realization_left (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (p : tube r R) :
    realization negative hrR
      (DifferentialGeometry.Topology.adjunctionLower (i := portInclusion hrR)
        (portTransition negative hrR) p) = p := rfl

@[simp] theorem realization_right (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (p : tube r R) :
    realization negative hrR
      (DifferentialGeometry.Topology.adjunctionCell (portInclusion hrR)
        (portTransition negative hrR) p) = signedSwap negative p := rfl

theorem isOpenEmbedding_left (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    IsOpenEmbedding (DifferentialGeometry.Topology.adjunctionLower
      (i := portInclusion hrR) (portTransition negative hrR)) := by
  apply Topology.IsOpenEmbedding.of_comp _ (isOpenEmbedding_realization negative hrR)
  exact (isOpen_tube r R).isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_right (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    IsOpenEmbedding (DifferentialGeometry.Topology.adjunctionCell
      (portInclusion hrR) (portTransition negative hrR)) := by
  apply Topology.IsOpenEmbedding.of_comp _ (isOpenEmbedding_realization negative hrR)
  exact (signedSwap negative).toHomeomorph.isOpenEmbedding.comp
    (isOpen_tube r R).isOpenEmbedding_subtypeVal

/-- The quotient glues exactly the two physical overlap ports, with no
additional identifications of points in the same tube. -/
theorem left_eq_right_iff (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (x y : tube r R) :
    DifferentialGeometry.Topology.adjunctionLower (i := portInclusion hrR)
      (portTransition negative hrR) x =
        DifferentialGeometry.Topology.adjunctionCell (portInclusion hrR)
          (portTransition negative hrR) y ↔
      (x : Ambient) = signedSwap negative y := by
  exact (isOpenEmbedding_realization negative hrR).injective.eq_iff.symm

/-- The first oriented core plane. -/
def leftBranch : Plane →L[ℝ] Ambient := (ContinuousLinearMap.id ℝ Plane).prod 0

/-- The other core plane, with its actual orientation reversed in the negative case. -/
def rightBranch (negative : Bool) : Plane →L[ℝ] Ambient :=
  (0 : Plane →L[ℝ] Plane).prod (planeTwist negative).toContinuousLinearMap

@[simp] theorem leftBranch_apply (z : Plane) : leftBranch z = (z, 0) := rfl

@[simp] theorem rightBranch_apply (negative : Bool) (z : Plane) :
    rightBranch negative z = (0, planeTwist negative z) := rfl

theorem contDiff_leftBranch : ContDiff ℝ ∞ (leftBranch : Plane → Ambient) :=
  leftBranch.contDiff

theorem contDiff_rightBranch (negative : Bool) :
    ContDiff ℝ ∞ (rightBranch negative : Plane → Ambient) :=
  (rightBranch negative).contDiff

theorem leftBranch_eq_rightBranch_iff (negative : Bool) (z w : Plane) :
    leftBranch z = rightBranch negative w ↔ z = 0 ∧ w = 0 := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, ?_⟩
    apply (planeTwist negative).injective
    simpa using (congrArg Prod.snd h).symm
  · rintro ⟨rfl, rfl⟩
    simp

/-- The direct sum of the two tangent-plane parametrizations is a genuine
linear isomorphism, proving the normal-crossing condition. -/
def crossingFrame (negative : Bool) : Ambient ≃L[ℝ] Ambient :=
  (ContinuousLinearEquiv.refl ℝ Plane).prodCongr (planeTwist negative)

@[simp] theorem crossingFrame_apply (negative : Bool) (z : Ambient) :
    crossingFrame negative z = leftBranch z.1 + rightBranch negative z.2 := by
  simp [crossingFrame]

theorem derivatives_transverse (negative : Bool) (z w : Plane) :
    Function.Bijective (fun v : Ambient =>
      fderiv ℝ (leftBranch : Plane → Ambient) z v.1 +
        fderiv ℝ (rightBranch negative : Plane → Ambient) w v.2) := by
  have he : (fun v : Ambient =>
      fderiv ℝ (leftBranch : Plane → Ambient) z v.1 +
        fderiv ℝ (rightBranch negative : Plane → Ambient) w v.2) = crossingFrame negative := by
    funext v
    simp only [ContinuousLinearMap.fderiv, crossingFrame_apply]
  rw [he]
  exact (crossingFrame negative).bijective

theorem det_planeTwist (negative : Bool) :
    (planeTwist negative).toLinearMap.det = if negative then (-1 : ℝ) else 1 := by
  cases negative
  · exact LinearMap.det_id
  · exact Complex.det_conjAe

/-- The actual determinant of the ordered crossing frame is the plumbing
sign. This sign changes the parametrized second plane, not just a label. -/
theorem det_crossingFrame (negative : Bool) :
    (crossingFrame negative).toLinearMap.det = if negative then (-1 : ℝ) else 1 := by
  change (LinearMap.prodMap (LinearMap.id : Plane →ₗ[ℝ] Plane)
    (planeTwist negative).toLinearMap).det = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_planeTwist]

def tubeCore {r : ℝ} (hr : 0 < r) (R : ℝ) : ball (0 : Plane) R → tube r R :=
  fun z => ⟨(z, 0), by
    exact ⟨mem_ball_zero_iff.mp z.2, by simpa using hr⟩⟩

theorem continuous_tubeCore {r : ℝ} (hr : 0 < r) (R : ℝ) :
    Continuous (tubeCore hr R) := by
  exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def leftCore (negative : Bool) {r R : ℝ} (hrR : r ≤ R) (hr : 0 < r) :
    ball (0 : Plane) R → Plumbing negative hrR :=
  DifferentialGeometry.Topology.adjunctionLower (i := portInclusion hrR)
    (portTransition negative hrR) ∘ tubeCore hr R

def rightCore (negative : Bool) {r R : ℝ} (hrR : r ≤ R) (hr : 0 < r) :
    ball (0 : Plane) R → Plumbing negative hrR :=
  DifferentialGeometry.Topology.adjunctionCell (portInclusion hrR)
    (portTransition negative hrR) ∘ tubeCore hr R

@[simp] theorem realization_leftCore (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) (z : ball (0 : Plane) R) :
    realization negative hrR (leftCore negative hrR hr z) = leftBranch z := rfl

@[simp] theorem realization_rightCore (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) (z : ball (0 : Plane) R) :
    realization negative hrR (rightCore negative hrR hr z) = rightBranch negative z := by
  simp [rightCore, tubeCore]

theorem continuous_leftCore (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) : Continuous (leftCore negative hrR hr) :=
  (DifferentialGeometry.Topology.continuous_adjunctionLower _ _).comp (continuous_tubeCore hr R)

theorem continuous_rightCore (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) : Continuous (rightCore negative hrR hr) :=
  (DifferentialGeometry.Topology.continuous_adjunctionCell _ _).comp (continuous_tubeCore hr R)

/-- Exactly one point of each core is identified with a point of the other core. -/
theorem leftCore_eq_rightCore_iff (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) (z w : ball (0 : Plane) R) :
    leftCore negative hrR hr z = rightCore negative hrR hr w ↔
      (z : Plane) = 0 ∧ (w : Plane) = 0 := by
  rw [← (isOpenEmbedding_realization negative hrR).injective.eq_iff,
    realization_leftCore, realization_rightCore, leftBranch_eq_rightBranch_iff]

/-- The unique transverse crossing really occurs: both distinct source
copies have a center and their centers are identified in the quotient. -/
theorem core_double_point_exists (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) :
    ∃ z w : ball (0 : Plane) R,
      leftCore negative hrR hr z = rightCore negative hrR hr w := by
  let z : ball (0 : Plane) R := ⟨0, mem_ball_self (hr.trans_le hrR)⟩
  exact ⟨z, z, (leftCore_eq_rightCore_iff negative hrR hr z z).mpr ⟨rfl, rfl⟩⟩

theorem injective_leftCore (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) : Function.Injective (leftCore negative hrR hr) := by
  intro z w h
  apply Subtype.ext
  exact congrArg Prod.fst (congrArg (realization negative hrR) h)

theorem injective_rightCore (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (hr : 0 < r) : Function.Injective (rightCore negative hrR hr) := by
  intro z w h
  apply Subtype.ext
  apply (planeTwist negative).injective
  simpa using congrArg Prod.snd (congrArg (realization negative hrR) h)

theorem left_outside_port_ne_right (negative : Bool) {r R : ℝ}
    (hrR : r ≤ R) (x y : tube r R) (hx : r ≤ ‖(x : Ambient).1‖) :
    DifferentialGeometry.Topology.adjunctionLower (i := portInclusion hrR)
      (portTransition negative hrR) x ≠
        DifferentialGeometry.Topology.adjunctionCell (portInclusion hrR)
          (portTransition negative hrR) y := by
  intro h
  have he := congrArg Prod.fst ((left_eq_right_iff negative hrR x y).mp h)
  have hy : ‖(x : Ambient).1‖ < r := by
    rw [he, signedSwap_apply, norm_planeTwist]
    exact y.2.2
  exact (not_lt_of_ge hx) hy

/-! The compact version retains the actual outer boundary solid-torus
markings of the two pieces.  The exchange is still realized in ambient
coordinates; arbitrary closed codimension-zero subsets are not identified. -/

def closedTube (r R : ℝ) : Set Ambient := {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ r}
def closedPort (r : ℝ) : Set Ambient := closedTube r r
def closedCrossSet (r R : ℝ) : Set Ambient := closedTube r R ∪ closedTube R r

theorem isCompact_closedTube (r R : ℝ) : IsCompact (closedTube r R) := by
  have he : closedTube r R = closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) r := by
    ext z
    simp [closedTube]
  rw [he]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

instance compactSpace_closedTube (r R : ℝ) : CompactSpace (closedTube r R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedTube r R)

def closedPortInclusion {r R : ℝ} (hrR : r ≤ R) : closedPort r → closedTube r R :=
  fun p => ⟨p, p.2.1.trans hrR, p.2.2⟩

def closedPortTransition (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    closedPort r → closedTube r R :=
  fun p => ⟨signedSwap negative p,
    ⟨by simpa using p.2.2.trans hrR, by simpa using p.2.1⟩⟩

def rightClosedTubeMap (negative : Bool) (r R : ℝ) : closedTube r R → Ambient :=
  fun p => signedSwap negative p

theorem range_rightClosedTubeMap (negative : Bool) (r R : ℝ) :
    range (rightClosedTubeMap negative r R) = closedTube R r := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨by simpa [rightClosedTubeMap, closedTube] using p.2.2,
      by simpa [rightClosedTubeMap, closedTube] using p.2.1⟩
  · intro hz
    refine ⟨⟨signedSwap negative z,
      ⟨by simpa [closedTube] using hz.2, by simpa [closedTube] using hz.1⟩⟩,
      signedSwap_involutive negative z⟩

abbrev ClosedPlumbing (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :=
  DifferentialGeometry.Topology.AdjunctionSpace (closedPortInclusion hrR)
    (closedPortTransition negative hrR)

/-- The compact port quotient is the compact ambient crossing. In
particular there is no assumed Hausdorffness of the quotient. -/
def closedPlumbingHomeomorph (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    ClosedPlumbing negative hrR ≃ₜ closedCrossSet r R := by
  let H := DifferentialGeometry.Topology.adjunctionHomeomorphUnionImage
    (closedPortInclusion hrR) (closedPortTransition negative hrR)
    (rightClosedTubeMap negative r R) (fun _ => rfl)
    ((signedSwap negative).injective.comp Subtype.val_injective)
    ((signedSwap negative).continuous.comp continuous_subtype_val)
    (fun p hp => by
      have hp₁ : ‖(p : Ambient).1‖ ≤ r := by
        simpa [rightClosedTubeMap, closedTube] using hp.2
      exact ⟨⟨p, hp₁, p.2.2⟩, rfl⟩)
    (isCompact_closedTube r R).isClosed
  exact H.trans (Homeomorph.setCongr (by rw [range_rightClosedTubeMap]; rfl))

theorem t2Space_closedPlumbing (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    T2Space (ClosedPlumbing negative hrR) :=
  (closedPlumbingHomeomorph negative hrR).symm.t2Space

def closedRealization (negative : Bool) {r R : ℝ} (hrR : r ≤ R) :
    ClosedPlumbing negative hrR → Ambient := fun p => closedPlumbingHomeomorph negative hrR p

@[simp] theorem closedRealization_left (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (p : closedTube r R) :
    closedRealization negative hrR
      (DifferentialGeometry.Topology.adjunctionLower (i := closedPortInclusion hrR)
        (closedPortTransition negative hrR) p) = p := rfl

@[simp] theorem closedRealization_right (negative : Bool) {r R : ℝ} (hrR : r ≤ R)
    (p : closedTube r R) :
    closedRealization negative hrR
      (DifferentialGeometry.Topology.adjunctionCell (closedPortInclusion hrR)
        (closedPortTransition negative hrR) p) = signedSwap negative p := rfl

/-- The actual outer boundary solid torus of the first tubular piece. -/
def outerSolidTorus {r R : ℝ} (hrR : r ≤ R) (negative : Bool) :
    sphere (0 : Plane) R × closedBall (0 : Plane) r → ClosedPlumbing negative hrR :=
  fun p => DifferentialGeometry.Topology.adjunctionLower (i := closedPortInclusion hrR)
    (closedPortTransition negative hrR)
    ⟨(p.1, p.2),
      ⟨(mem_sphere_zero_iff_norm.mp p.1.2).le, mem_closedBall_zero_iff.mp p.2.2⟩⟩

@[simp] theorem closedRealization_outerSolidTorus {r R : ℝ} (hrR : r ≤ R)
    (negative : Bool) (p : sphere (0 : Plane) R × closedBall (0 : Plane) r) :
    closedRealization negative hrR (outerSolidTorus hrR negative p) =
      ((p.1 : Plane), (p.2 : Plane)) := rfl

theorem isClosedEmbedding_outerSolidTorus {r R : ℝ} (hrR : r ≤ R) (negative : Bool) :
    IsClosedEmbedding (outerSolidTorus hrR negative) := by
  let : T2Space (ClosedPlumbing negative hrR) := t2Space_closedPlumbing negative hrR
  have hc : Continuous (outerSolidTorus hrR negative) :=
    (DifferentialGeometry.Topology.continuous_adjunctionLower _ _).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _)
  apply hc.isClosedEmbedding
  intro x y h
  have he := congrArg (closedRealization negative hrR) h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

/-- The first outer solid torus really lies on the frontier of the actual
compact crossing; this is a boundary marking, not a decorative subset. -/
theorem outerSolidTorus_mem_frontier {r R : ℝ} (hrR : r ≤ R) (negative : Bool)
    (p : sphere (0 : Plane) R × closedBall (0 : Plane) r) :
    closedRealization negative hrR (outerSolidTorus hrR negative p) ∈
      frontier (closedCrossSet r R) := by
  have hpR : ‖(p.1 : Plane)‖ = R := mem_sphere_zero_iff_norm.mp p.1.2
  have hp : ((p.1 : Plane), (p.2 : Plane)) ∈ closedCrossSet r R :=
    Or.inl ⟨hpR.le, mem_closedBall_zero_iff.mp p.2.2⟩
  apply (mem_frontier_iff_notMem_interior hp).mpr
  intro hi
  have hsub : closedCrossSet r R ⊆ closedBall (0 : Plane) R ×ˢ (univ : Set Plane) := by
    intro z hz
    exact ⟨mem_closedBall_zero_iff.mpr (hz.elim And.left (fun h => h.1.trans hrR)), mem_univ _⟩
  have himem := interior_mono hsub hi
  rw [interior_prod_eq, interior_closedBall', interior_univ] at himem
  have hlt := mem_ball_zero_iff.mp himem.1
  exact (not_lt_of_ge hpR.ge) hlt

/-- The outer boundary marking is untouched by the other tube's plumbing
port whenever the base radius is strictly larger than the normal radius. -/
theorem outerSolidTorus_disjoint_right {r R : ℝ} (hrR : r < R) (negative : Bool) :
    Disjoint (range (outerSolidTorus hrR.le negative))
      (range (DifferentialGeometry.Topology.adjunctionCell (closedPortInclusion hrR.le)
        (closedPortTransition negative hrR.le))) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have he := congrArg Prod.fst (congrArg (closedRealization negative hrR.le) hq)
  change planeTwist negative (q : Ambient).2 = (p.1 : Plane) at he
  have hnorm : ‖(p.1 : Plane)‖ ≤ r := by
    rw [← he, norm_planeTwist]
    exact q.2.2
  rw [mem_sphere_zero_iff_norm.mp p.1.2] at hnorm
  exact (not_le_of_gt hrR) hnorm

end Poincare4D.KinkyPlumbing
