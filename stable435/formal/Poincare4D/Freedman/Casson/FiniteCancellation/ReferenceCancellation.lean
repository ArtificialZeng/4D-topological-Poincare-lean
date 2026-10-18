import Poincare4D.StandardCapAttachment
import Poincare4D.AttachmentAdjunctionProduct
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph
import DifferentialGeometry.Topology.Attachment.Homeomorph

/-! Actual cancellation at the independent standard dotted-handle model.
The disk plus its annular collar is constructed by a quotient homeomorphism;
the normal disk parameter is retained throughout. No cancellation oracle,
ball recognition assumption, or attaching-map comparison is an input. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ReferenceCancellation

open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology
open FiniteOuterTorusTwist

abbrev Disk := closedBall (0 : ℂ) 1
abbrev LargeDisk := closedBall (0 : ℂ) 2
abbrev Annulus := Circle × I

def diskBoundary (z : Circle) : Disk := ⟨z, by simp⟩
def collarEnd (z : Circle) : Annulus := (z, 1)

private def diskMap (z : Disk) : LargeDisk :=
  ⟨z, (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) z.property⟩

private theorem collar_radius_pos (p : Annulus) : 0 < 2 - (p.2 : ℝ) := by
  have := p.2.property.2
  linarith

private theorem collar_norm (p : Annulus) :
    ‖((2 - (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ)‖ = 2 - (p.2 : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (collar_radius_pos p), Circle.norm_coe, mul_one]

private def collarMap (p : Annulus) : LargeDisk :=
  ⟨((2 - (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ), by
    rw [mem_closedBall_zero_iff, collar_norm]
    have := p.2.property.1
    linarith⟩

private def diskCollarRep : Disk ⊕ Annulus → LargeDisk := Sum.elim diskMap collarMap

private theorem continuous_diskCollarRep : Continuous diskCollarRep := by
  apply Continuous.sumElim
  · exact continuous_subtype_val.subtype_mk _
  · apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).mul
        (continuous_subtype_val.comp continuous_fst)

private theorem injective_diskMap : Injective diskMap := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : LargeDisk => (z : ℂ)) h)

private theorem injective_collarMap : Injective collarMap := by
  intro p q h
  have hc : ((2 - (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) =
      ((2 - (q.2 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ) := congrArg Subtype.val h
  have hn := congrArg norm hc
  rw [collar_norm, collar_norm] at hn
  have ht : p.2 = q.2 := Subtype.ext (by linarith)
  apply Prod.ext _ ht
  apply Subtype.ext
  rw [ht] at hc
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (collar_radius_pos q).ne') hc

private theorem diskCollar_cross (x : Disk) (p : Annulus) :
    diskMap x = collarMap p ↔ ∃ z : Circle, diskBoundary z = x ∧ collarEnd z = p := by
  constructor
  · intro h
    have hc : (x : ℂ) = ((2 - (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) :=
      congrArg Subtype.val h
    have hn : ‖(x : ℂ)‖ = 2 - (p.2 : ℝ) := by rw [hc, collar_norm]
    have hx := mem_closedBall_zero_iff.mp x.property
    have ht : (p.2 : ℝ) = 1 := by have := p.2.property.2; linarith
    refine ⟨p.1, Subtype.ext ?_, Prod.ext rfl (Subtype.ext ht.symm)⟩
    norm_num [ht] at hc
    exact hc.symm
  · rintro ⟨z, rfl, rfl⟩
    apply Subtype.ext
    norm_num [diskMap, collarMap, diskBoundary, collarEnd]

private theorem surjective_diskCollarRep : Surjective diskCollarRep := by
  intro z
  by_cases hz : ‖(z : ℂ)‖ ≤ 1
  · exact ⟨Sum.inl ⟨z, mem_closedBall_zero_iff.mpr hz⟩, rfl⟩
  · have hpos : 0 < ‖(z : ℂ)‖ := lt_trans zero_lt_one (lt_of_not_ge hz)
    have hbound := mem_closedBall_zero_iff.mp z.property
    let t : I := ⟨2 - ‖(z : ℂ)‖, by constructor <;> linarith⟩
    refine ⟨Sum.inr (FramingInvariant.phase (z : ℂ) (norm_pos_iff.mp hpos), t), ?_⟩
    apply Subtype.ext
    change ((2 - (2 - ‖(z : ℂ)‖) : ℝ) : ℂ) *
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
    rw [show (2 - (2 - ‖(z : ℂ)‖) : ℝ) = ‖(z : ℂ)‖ by ring]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- A disk with an annular collar attached along its inner end is an actual
larger disk. The formula fixes the complete disk and retains the angle. -/
def diskCollarHomeomorph : AdjunctionSpace diskBoundary collarEnd ≃ₜ LargeDisk :=
  adjunctionHomeomorphOfFibers diskBoundary collarEnd diskCollarRep
    (continuous_diskCollarRep.isClosedMap.isQuotientMap
      continuous_diskCollarRep surjective_diskCollarRep)
    injective_diskMap injective_collarMap diskCollar_cross

@[simp] theorem diskCollarHomeomorph_cell (z : Disk) :
    (diskCollarHomeomorph (adjunctionCell diskBoundary collarEnd z) : ℂ) = z := rfl

@[simp] theorem diskCollarHomeomorph_collar (p : Annulus) :
    (diskCollarHomeomorph (adjunctionLower (i := diskBoundary) collarEnd p) : ℂ) =
      ((2 - (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ) := rfl

abbrev NormalDisk (r : ℝ) := closedBall (0 : ℂ) r

/-- Actual four-dimensional cancellation in product coordinates. -/
def productCancellation (r : ℝ) :
    AttachmentManifoldRoute.AdjunctionProduct.ProductSpace diskBoundary collarEnd
      (NormalDisk r) ≃ₜ LargeDisk × NormalDisk r :=
  (AttachmentManifoldRoute.AdjunctionProduct.productHomeomorph diskBoundary collarEnd).trans
    (diskCollarHomeomorph.prodCongr (Homeomorph.refl _))

@[simp] theorem productCancellation_cell (r : ℝ) (z : Disk) (w : NormalDisk r) :
    productCancellation r (adjunctionCell (Prod.map diskBoundary id)
      (Prod.map collarEnd id) (z, w)) = (diskMap z, w) := rfl

@[simp] theorem productCancellation_parent (r : ℝ) (p : Annulus) (w : NormalDisk r) :
    productCancellation r (adjunctionLower (i := Prod.map diskBoundary id)
      (Prod.map collarEnd id) (p, w)) = (collarMap p, w) := rfl

open StandardDottedComplement StandardCapAttachment

/-- Coordinates on the entire independently defined dotted complement. -/
def parentCoordinates {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hεr : ε ^ 2 + r ^ 2 < 1) :
    Space ε ≃ₜ Annulus × NormalDisk r :=
  ((coordinates hε).trans ((Homeomorph.refl Circle).prodCongr
    (markedCoordinates hε hε1 hr hεr))).trans (Homeomorph.prodAssoc _ _ _).symm

/-- The full attaching solid torus, with its complex normal coordinate,
is sent to the terminal face. -/
theorem parentCoordinates_referenceTube {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hεr : ε ^ 2 + r ^ 2 < 1)
    (p : loopCircle × NormalDisk r) :
    parentCoordinates hε hε1 hr hεr (referenceTube hε hr hr1 hεr.le p) =
      ((phaseCoordinate p.1, 1), p.2) := by
  have he : (coordinates hε (referenceTube hε hr hr1 hεr.le p)).2 =
      domeDisk hε hr hεr p.2 := by
    apply Subtype.ext
    exact coordinates_referenceTube_radial hε hr hr1 hεr.le p
  change (((coordinates hε (referenceTube hε hr hr1 hεr.le p)).1,
    (markedCoordinates hε hε1 hr hεr
      (coordinates hε (referenceTube hε hr hr1 hεr.le p)).2).1),
    (markedCoordinates hε hε1 hr hεr
      (coordinates hε (referenceTube hε hr hr1 hεr.le p)).2).2) = _
  rw [he, markedCoordinates_domeDisk, coordinates_referenceTube_phase]

def attachingInclusion (r : ℝ) (p : loopCircle × NormalDisk r) : Disk × NormalDisk r :=
  (diskBoundary (phaseCoordinate p.1), p.2)

/-- Fill the actual, geometrically specified reference tube with a standard
two-handle. This is an adjunction over the independent Euclidean complement. -/
abbrev Filled {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hεr : ε ^ 2 + r ^ 2 < 1) :=
  AdjunctionSpace (attachingInclusion r) (referenceTube hε hr hr1 hεr.le)

private def filledCoordinates {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hεr : ε ^ 2 + r ^ 2 < 1) :
    Filled hε hr hr1 hεr ≃ₜ
      AttachmentManifoldRoute.AdjunctionProduct.ProductSpace diskBoundary collarEnd
        (NormalDisk r) :=
  adjunctionHomeomorph (attachingInclusion r) (referenceTube hε hr hr1 hεr.le)
    (Prod.map diskBoundary id) (Prod.map collarEnd id)
    (phaseCoordinate.toEquiv.prodCongr (Equiv.refl _)) (Homeomorph.refl _)
    (parentCoordinates hε hε1 hr hεr)
    (fun _ => rfl) (parentCoordinates_referenceTube hε hε1 hr hr1 hεr)

/-- A constructed one/two-handle cancellation: filling the independently
defined dotted complement along its entire marked tube gives a bidisk.
No homeomorphism, cancellation statement, or tube comparison is assumed. -/
def referenceCancellation {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hεr : ε ^ 2 + r ^ 2 < 1) :
    Filled hε hr hr1 hεr ≃ₜ LargeDisk × NormalDisk r :=
  (filledCoordinates hε hε1 hr hr1 hεr).trans (productCancellation r)

/-- Every parameter of the attached two-handle is retained. -/
theorem referenceCancellation_cell {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hεr : ε ^ 2 + r ^ 2 < 1)
    (z : Disk) (w : NormalDisk r) :
    referenceCancellation hε hε1 hr hr1 hεr
      (adjunctionCell (attachingInclusion r) (referenceTube hε hr hr1 hεr.le) (z, w)) =
      (diskMap z, w) := rfl

/-- Formula on the whole old parent, including its boundary. -/
theorem referenceCancellation_parent {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hεr : ε ^ 2 + r ^ 2 < 1) (x : Space ε) :
    referenceCancellation hε hε1 hr hr1 hεr
      (adjunctionLower (i := attachingInclusion r) (referenceTube hε hr hr1 hεr.le) x) =
      (collarMap (parentCoordinates hε hε1 hr hεr x).1,
        (parentCoordinates hε hε1 hr hεr x).2) := rfl

private def realLinearMap : (ℂ × ℂ) →ₗ[ℝ] StandardKirbyReference.E4 where
  toFun := StandardKirbyReference.realCoordinates
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' a p := by
    ext i
    fin_cases i
    · change (a • p.1).re = a * p.1.re
      simp
    · change (a • p.1).im = a * p.1.im
      simp
    · change (a • p.2).re = a * p.2.re
      simp
    · change (a • p.2).im = a * p.2.im
      simp

private def bidisk (r : ℝ) : Set (ℂ × ℂ) :=
  closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) r

private def euclideanBidisk (r : ℝ) : Set StandardKirbyReference.E4 :=
  StandardKirbyReference.realCoordinates '' bidisk r

private theorem compact_euclideanBidisk (r : ℝ) : IsCompact (euclideanBidisk r) :=
  ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) r)).image
    StandardKirbyReference.realCoordinates.continuous

private theorem exists_bidisk_straightening {r : ℝ} (hr : 0 < r) :
    ∃ H : StandardKirbyReference.E4 ≃ₜ StandardKirbyReference.E4,
      H '' euclideanBidisk r = closedBall 0 1 := by
  have hc : Convex ℝ (euclideanBidisk r) :=
    ((convex_closedBall (0 : ℂ) 2).prod (convex_closedBall (0 : ℂ) r)).linear_image
      realLinearMap
  have hz : ((0 : ℂ), (0 : ℂ)) ∈ interior (bidisk r) := by
    rw [bidisk, interior_prod_eq,
      interior_closedBall (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0),
      interior_closedBall (0 : ℂ) hr.ne']
    exact ⟨by norm_num, mem_ball_self hr⟩
  have hi : (interior (euclideanBidisk r)).Nonempty :=
    ⟨_, (StandardKirbyReference.realCoordinates.image_interior (bidisk r)).subset
      ⟨_, hz, rfl⟩⟩
  obtain ⟨H, _, hH, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi (compact_euclideanBidisk r).isBounded
  exact ⟨H, (compact_euclideanBidisk r).isClosed.closure_eq ▸ hH⟩

/-- The bidisk here is a genuine closed Euclidean four-ball. -/
def bidiskBall {r : ℝ} (hr : 0 < r) :
    LargeDisk × NormalDisk r ≃ₜ closedBall (0 : StandardKirbyReference.E4) 1 :=
  (((Homeomorph.Set.prod (closedBall (0 : ℂ) 2) (closedBall (0 : ℂ) r)).symm.trans
      (StandardKirbyReference.realCoordinates.image (bidisk r))).trans
      ((exists_bidisk_straightening hr).choose.image (euclideanBidisk r))).trans
    (Homeomorph.setCongr (exists_bidisk_straightening hr).choose_spec)

/-- The standard geometrically defined one/two-handle pair actually cancels
to the closed Euclidean four-ball. -/
def referenceCancellationBall {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hr1 : r < 1) (hεr : ε ^ 2 + r ^ 2 < 1) :
    Filled hε hr hr1 hεr ≃ₜ closedBall (0 : StandardKirbyReference.E4) 1 :=
  (referenceCancellation hε hε1 hr hr1 hεr).trans (bidiskBall hr)

end Poincare4D.ReferenceCancellation
