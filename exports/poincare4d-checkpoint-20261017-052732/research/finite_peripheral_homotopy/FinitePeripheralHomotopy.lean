import Poincare4D.FiniteBoundaryWinding
import Poincare4D.FreeNormalLoopClassification

/-! Actual peripheral parallels in the complement of the entire finite-kink
core, including n=0. Equal normal winding, hence equal regular normal-graph
counts, gives a genuine core-complement homotopy. Only this direction is
proved; no ambient isotopy or preferred-framing convention is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FinitePeripheralHomotopy
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkCore
open FiniteKinkPorts (Label outerRadius)
open FiniteNormalPushOff FramingInvariant
variable {n : ℕ}

theorem outerMark_not_mem_core (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) (w : PuncturedDisk normalRadius) :
    FiniteKinkPlumbing.outerMark sign (z, w.val) ∉ range (coreDisk sign) := by
  rintro ⟨x, hx⟩
  have he : pushOff sign w.val (FiniteBoundaryWinding.outerSource n z) = coreDisk sign x :=
    (pushOff_outerCircle sign w.val z).trans hx.symm
  obtain ⟨a, ha, _⟩ := (pushOff_eq_core_iff sign w.val w.property _ _).mp he
  have hn : ‖(FiniteBoundaryWinding.outerSource n z : Plane)‖ < outerRadius n := by
    rw [ha]
    exact sourceCenter_interior a
  change ‖(z : Plane)‖ < outerRadius n at hn
  rw [mem_sphere_zero_iff_norm.mp z.property] at hn
  exact lt_irrefl _ hn

abbrev CoreComplement (sign : Fin n → Bool) :=
  {p : FiniteKinkPlumbing.Space sign // p ∉ range (coreDisk sign)}

def peripheralParallel (sign : Fin n → Bool)
    (α : C(loopCircle, PuncturedDisk normalRadius)) : C(loopCircle, CoreComplement sign) where
  toFun θ := ⟨FiniteKinkPlumbing.outerMark sign
    ((FiniteOuterCoordinates.circleCoordinate n).symm θ, (α θ).val), outerMark_not_mem_core sign _ _⟩
  continuous_toFun := ((FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).continuous.comp
    ((FiniteOuterCoordinates.circleCoordinate n).symm.continuous.prodMk
      (continuous_subtype_val.comp α.continuous))).subtype_mk _

theorem peripheralParallel_apply (sign : Fin n → Bool)
    (α : C(loopCircle, PuncturedDisk normalRadius)) (θ : loopCircle) :
    (peripheralParallel sign α θ : FiniteKinkPlumbing.Space sign) =
      FiniteKinkPlumbing.outerMark sign ((FiniteOuterCoordinates.circleCoordinate n).symm θ,
        (α θ).val) := rfl

theorem isClosedEmbedding_peripheralParallel (sign : Fin n → Bool)
    (α : C(loopCircle, PuncturedDisk normalRadius)) : IsClosedEmbedding (peripheralParallel sign α) := by
  apply (peripheralParallel sign α).continuous.isClosedEmbedding
  intro θ η h
  have he := (FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).injective (congrArg Subtype.val h)
  exact (FiniteOuterCoordinates.circleCoordinate n).symm.injective (congrArg Prod.fst he)

def peripheralHomotopy (sign : Fin n → Bool)
    {α β : C(loopCircle, PuncturedDisk normalRadius)} (H : α.Homotopy β) :
    (peripheralParallel sign α).Homotopy (peripheralParallel sign β) where
  toFun q := ⟨FiniteKinkPlumbing.outerMark sign
    ((FiniteOuterCoordinates.circleCoordinate n).symm q.2, (H q).val), outerMark_not_mem_core sign _ _⟩
  continuous_toFun := ((FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).continuous.comp
    (((FiniteOuterCoordinates.circleCoordinate n).symm.continuous.comp continuous_snd).prodMk
      (continuous_subtype_val.comp H.continuous))).subtype_mk _
  map_zero_left θ := by
    apply Subtype.ext
    change FiniteKinkPlumbing.outerMark sign
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ, (H (0, θ)).val) = _
    rw [H.apply_zero]
    rfl
  map_one_left θ := by
    apply Subtype.ext
    change FiniteKinkPlumbing.outerMark sign
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ, (H (1, θ)).val) = _
    rw [H.apply_one]
    rfl

theorem peripheralHomotopy_apply (sign : Fin n → Bool)
    {α β : C(loopCircle, PuncturedDisk normalRadius)} (H : α.Homotopy β)
    (q : unitInterval × loopCircle) :
    (peripheralHomotopy sign H q : FiniteKinkPlumbing.Space sign) =
      FiniteKinkPlumbing.outerMark sign ((FiniteOuterCoordinates.circleCoordinate n).symm q.2,
        (H q).val) := rfl

theorem peripheralParallels_homotopic (sign : Fin n → Bool)
    (α β : C(loopCircle, PuncturedDisk normalRadius)) (h : α.Homotopic β) :
    (peripheralParallel sign α).Homotopic (peripheralParallel sign β) := by
  obtain ⟨H⟩ := h
  exact ⟨peripheralHomotopy sign H⟩

theorem peripheralParallels_homotopic_of_winding_eq (sign : Fin n → Bool)
    (α β : C(loopCircle, PuncturedDisk normalRadius))
    (h : normalWinding (baseCircleLoop.map α.continuous) =
      normalWinding (baseCircleLoop.map β.continuous)) :
    (peripheralParallel sign α).Homotopic (peripheralParallel sign β) :=
  peripheralParallels_homotopic sign α β
    (FreeNormalLoopClassification.normalMaps_homotopic_of_winding_eq α β h)

def fieldBoundary (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) : C(loopCircle, CoreComplement sign) :=
  peripheralParallel sign (FiniteBoundaryWinding.boundaryMap n f hf hb hn)

theorem fieldBoundary_apply (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (θ : loopCircle) :
    (fieldBoundary sign f hf hb hn θ : FiniteKinkPlumbing.Space sign) =
      fieldPush sign f hf hb
        (FiniteBoundaryWinding.outerSource n ((FiniteOuterCoordinates.circleCoordinate n).symm θ)) :=
  (FiniteBoundaryWinding.actual_push_boundary sign f hf hb hn θ).symm

theorem isClosedEmbedding_fieldBoundary (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) :
    IsClosedEmbedding (fieldBoundary sign f hf hb hn) :=
  isClosedEmbedding_peripheralParallel sign _

theorem fieldBoundaries_homotopic_of_count_eq (sign : Fin n → Bool) (f g : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hg : ContinuousOn g (closedBall (0 : Plane) (outerRadius n)))
    (hbf : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hbg : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖g z‖ ≤ normalRadius)
    (hnf : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0)
    (hng : ∀ z ∈ sphere (0 : Plane) (outerRadius n), g z ≠ 0)
    (w v : NormalDisk) (hw : (w : Plane) ≠ 0) (hv : (v : Plane) ≠ 0)
    (hhf : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hhg : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → g z = (v : Plane))
    (hfinitef : (zeroSet n f).Finite) (hfiniteg : (zeroSet n g).Finite)
    (hdf : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet n g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet n g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (hcount : FiniteSignedCount.signedCount sign f w = FiniteSignedCount.signedCount sign g v) :
    (fieldBoundary sign f hf hbf hnf).Homotopic (fieldBoundary sign g hg hbg hng) := by
  apply peripheralParallels_homotopic_of_winding_eq
  exact (FiniteBoundaryWinding.signedCount_eq_iff_winding_eq sign f g hf hg hbf hbg hnf hng
    w v hw hv hhf hhg hfinitef hfiniteg hdf hdg hdetf hdetg).mp hcount

theorem fieldBoundaries_homotopic_of_zero_counts (sign : Fin n → Bool) (f g : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hg : ContinuousOn g (closedBall (0 : Plane) (outerRadius n)))
    (hbf : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hbg : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖g z‖ ≤ normalRadius)
    (hnf : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0)
    (hng : ∀ z ∈ sphere (0 : Plane) (outerRadius n), g z ≠ 0)
    (w v : NormalDisk) (hw : (w : Plane) ≠ 0) (hv : (v : Plane) ≠ 0)
    (hhf : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hhg : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → g z = (v : Plane))
    (hfinitef : (zeroSet n f).Finite) (hfiniteg : (zeroSet n g).Finite)
    (hdf : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet n g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet n g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (hfzero : FiniteSignedCount.signedCount sign f w = 0)
    (hgzero : FiniteSignedCount.signedCount sign g v = 0) :
    (fieldBoundary sign f hf hbf hnf).Homotopic (fieldBoundary sign g hg hbg hng) :=
  fieldBoundaries_homotopic_of_count_eq sign f g hf hg hbf hbg hnf hng w v hw hv hhf hhg
    hfinitef hfiniteg hdf hdg hdetf hdetg (hfzero.trans hgzero.symm)

end Poincare4D.FinitePeripheralHomotopy
