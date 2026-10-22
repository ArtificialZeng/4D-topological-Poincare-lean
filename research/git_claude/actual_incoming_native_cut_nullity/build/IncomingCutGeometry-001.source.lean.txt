import IncomingRangeTransfer
import CoordinateLoops
import InteriorLine
import SeamNullity

/-!
# CL-ACTUAL-INCOMING-NATIVE-CUT-NULLITY, part A1: the parent torus square contracts in `ieSet`

Codomain-controlled membership in the SAME `ieSet T v`, with literal original values.
- **M1 (`ie_of_childInterior`).** A non-boundary point of the actual block `v` is in `depthOneSet ⊆ saSet`.
- **M2 (`ie_of_outerMark`).** A child outer mark with normal strictly below `normalRadius` is an ORIGINAL
  incoming corrected seam point (`outerMark = correctedMark ∘ markingTwist⁻¹`, normal norm kept), hence in the
  explicit footprint.
- **M3 (`ie_of_rootTrack`).** A positive-time SDR track of a parent boundary point off the outer marks is a
  depth-0 parent interior point (`track_props`), hence in the explicit footprint.

On these, the explicit old parent torus square at time `s` is rebuilt with codomain `ieSet`:
- the root torus points `torusLoopPoint` off the puncture (M3);
- the original transport map (`transportFun`, M3 via `transport_good`);
- the ORIGINAL longitude contraction transferred to `ieSet` (`original_longitude_nullity_in_ie`, C4).
The groupoid algebra (`q_commutator`, `square_boundary_homotopic`) is the generic existing one.
No old existential null-homotopy is used.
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
open ThreeStageMeridian
open ThreeStageSmoothAtlas (blockInterior)
open ThreeStageSmoothAtlas.Incoming (ieSet fVal footprint_sub)

/-! ### Membership kinds in the SAME `ieSet` -/

section Membership

variable (T : LevelTree) (v : Vertex T 1)

/-- Restrict the codomain of an explicit original map whose full range is proved to lie in `ieSet`. -/
def liftIe {X : Type*} [TopologicalSpace X] (F : C(X, ThreeStageLowSpineComplement T))
    (h : ∀ x, F x ∈ ieSet T v) : C(X, ieSet T v) :=
  ⟨fun x => ⟨F x, h x⟩, F.continuous.subtype_mk _⟩

theorem liftIe_val {X : Type*} [TopologicalSpace X] (F : C(X, ThreeStageLowSpineComplement T))
    (h : ∀ x, F x ∈ ieSet T v) (x : X) : fVal T v (liftIe T v F h x) = (F x).val := rfl

/-- **M1.** Non-boundary points of the actual block `v`. -/
theorem ie_of_childInterior (x : ThreeStageLowSpineComplement T) (p : FiniteKinkPlumbing.Space (T.sign 1 v))
    (hp : p ∈ blockInterior (T.sign 1 v)) (hx : x.val = blockIn T 1 v p) : x ∈ ieSet T v :=
  Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, hx.symm⟩)))

/-- **M3.** Depth-0 parent interior points. -/
theorem ie_of_rootInterior (x : ThreeStageLowSpineComplement T)
    (p : FiniteKinkPlumbing.Space (T.sign 0 (parentOf T v)))
    (hp : p ∈ blockInterior (T.sign 0 (parentOf T v))) (hx : x.val = blockIn T 0 (parentOf T v) p) :
    x ∈ ieSet T v :=
  footprint_sub T v (Or.inl (Or.inr ⟨p, hp, hx⟩))

/-- **M3, track form.** Positive-time SDR tracks of parent boundary points off the outer marks. -/
theorem ie_of_rootTrack (x : ThreeStageLowSpineComplement T)
    (y : FiniteKinkPlumbing.Space (T.sign 0 (parentOf T v)))
    (hb : y ∈ FiniteKinkBoundary.boundarySet (T.sign 0 (parentOf T v)))
    (ho : ∀ a, y ≠ FiniteKinkPlumbing.outerMark (T.sign 0 (parentOf T v)) a) (s : I) (hs0 : 0 < (s : ℝ))
    (hx : x.val = blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v)) (s, y))) :
    x ∈ ieSet T v :=
  ie_of_rootInterior T v x _ ((track_props _ y hb ho s).2 hs0) hx

/-- **M2.** Child outer marks with normal strictly inside: ORIGINAL incoming corrected seam points. -/
theorem ie_of_outerMark (x : ThreeStageLowSpineComplement T) (q : FiniteKinkPorts.OuterTorus (T.kinkCount 1 v))
    (hq : ‖(q.2 : Plane)‖ < normalRadius)
    (hx : x.val = blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) q)) : x ∈ ieSet T v := by
  have hq' : FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)
      ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm q) = q := Homeomorph.apply_symm_apply _ _
  have hb : FiniteKinkPlumbing.outerMark (T.sign 1 v) q = FiniteCorrectedOuterMark.correctedMark (T.sign 1 v)
      ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm q) := by
    change _ = FiniteKinkPlumbing.outerMark (T.sign 1 v) ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v))
      ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm q))
    rw [hq']
  have hn : ‖(((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm q).2 : Plane)‖ = ‖(q.2 : Plane)‖ := by
    have h := FiniteCorrectedOuterMark.markingTwist_normal (T.sign 1 v)
      ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm q)
    rw [hq'] at h
    rw [h, norm_mul, Circle.norm_coe, one_mul]
  exact footprint_sub T v (Or.inr ⟨_, hn ▸ hq, hx.trans (congrArg _ hb)⟩)

end Membership

/-! ### The descended face-B torus points and paths in `ieSet` -/

section RootLoops

variable (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)

theorem torusLoopPoint_ie (a : ℝ × ℝ) (ha : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a) :
    rootPt T v s hs0 hs a ha ∈ ieSet T v :=
  ie_of_rootTrack T v _ _ (faceLocal_boundary _ _ a) (faceLocal_ne_outerMark _ _ a) s hs0 rfl

/-- The descended face-B torus point, as a point of `ieSet`. -/
def ieRootPt (a : ℝ × ℝ) (ha : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a) : ieSet T v :=
  ⟨rootPt T v s hs0 hs a ha, torusLoopPoint_ie T v s hs0 hs a ha⟩

/-- A path of descended face-B torus points in `ieSet`, given by a path of angles off the puncture. -/
def ieAnglePath (a₀ a₁ : ℝ × ℝ) (h₀ : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a₀)
    (h₁ : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a₁) (f : I → ℝ × ℝ) (hf : Continuous f)
    (hoff : ∀ t, OffP (T.sign 0 (parentOf T v) (kinkOf T v)) (f t))
    (e₀ : torusLoopPoint T v s (f 0) = torusLoopPoint T v s a₀)
    (e₁ : torusLoopPoint T v s (f 1) = torusLoopPoint T v s a₁) :
    Path (ieRootPt T v s hs0 hs a₀ h₀) (ieRootPt T v s hs0 hs a₁ h₁) where
  toFun t := ieRootPt T v s hs0 hs (f t) (hoff t)
  continuous_toFun := (((continuous_torusLoopPoint T v s).comp hf).subtype_mk _).subtype_mk _
  source' := Subtype.ext (Subtype.ext e₀)
  target' := Subtype.ext (Subtype.ext e₁)

/-- The `ε`-th z-rotation at the crossing. -/
def ieZEps : Path (ieRootPt T v s hs0 hs _ (cross_off T v)) (ieRootPt T v s hs0 hs _ (cross_off T v)) :=
  ieAnglePath T v s hs0 hs _ _ (cross_off T v) (cross_off T v)
    (fun t => crossAngles T v + (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) *
      (2 * Real.pi * t), 0)) (by fun_prop)
    (fun t => by
      have h := off_snd_line T v 0 le_rfl zero_le_one
        (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (2 * Real.pi * t))
      rwa [zero_smul, add_zero] at h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by
      simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      rw [← epsZ_cast]
      exact exp_int_shift _ _) (by simp))

/-- The z-rotation at the crossing. -/
def ieZCross : Path (ieRootPt T v s hs0 hs _ (cross_off T v)) (ieRootPt T v s hs0 hs _ (cross_off T v)) :=
  ieAnglePath T v s hs0 hs _ _ (cross_off T v) (cross_off T v)
    (fun t => crossAngles T v + (2 * Real.pi * t, 0)) (by fun_prop)
    (fun t => by
      have h := off_snd_line T v 0 le_rfl zero_le_one (2 * Real.pi * t)
      rwa [zero_smul, add_zero] at h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by
      simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v).1 1
      simpa using this) (by simp))

/-- The w-rotation at the crossing. -/
def ieWCross : Path (ieRootPt T v s hs0 hs _ (cross_off T v)) (ieRootPt T v s hs0 hs _ (cross_off T v)) :=
  ieAnglePath T v s hs0 hs _ _ (cross_off T v) (cross_off T v)
    (fun t => crossAngles T v + (0, 2 * Real.pi * t)) (by fun_prop)
    (fun t => by
      have h := off_fst_line T v 0 le_rfl zero_le_one (2 * Real.pi * t)
      rwa [zero_smul, add_zero] at h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by simp) (by
      simp only [Prod.snd_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v).2 1
      simpa using this))

/-- The straight path from the crossing to the corner. -/
def ieToCorner : Path (ieRootPt T v s hs0 hs _ (cross_off T v)) (ieRootPt T v s hs0 hs _ (corner_off T v)) :=
  ieAnglePath T v s hs0 hs _ _ (cross_off T v) (corner_off T v)
    (fun τ => crossAngles T v + (τ : ℝ) • (cornerY T v - crossAngles T v)) (by fun_prop)
    (fun τ => by
      have h := off_fst_line T v τ τ.2.1 τ.2.2 0
      simpa [Prod.mk_zero_zero] using h)
    (by simp [Prod.mk_zero_zero]) (by simp)

/-- The z-rotation at the corner. -/
def ieZCorner : Path (ieRootPt T v s hs0 hs _ (corner_off T v)) (ieRootPt T v s hs0 hs _ (corner_off T v)) :=
  ieAnglePath T v s hs0 hs _ _ (corner_off T v) (corner_off T v)
    (fun t => cornerY T v + (2 * Real.pi * t, 0)) (by fun_prop)
    (fun t => by
      have h := off_snd_line T v 1 zero_le_one le_rfl (2 * Real.pi * t)
      simpa [Prod.mk_zero_zero] using h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by
      simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (cornerY T v).1 1
      simpa using this) (by simp))

/-- The w-rotation at the corner. -/
def ieWCorner : Path (ieRootPt T v s hs0 hs _ (corner_off T v)) (ieRootPt T v s hs0 hs _ (corner_off T v)) :=
  ieAnglePath T v s hs0 hs _ _ (corner_off T v) (corner_off T v)
    (fun t => cornerY T v + (0, 2 * Real.pi * t)) (by fun_prop)
    (fun t => by
      have h := off_fst_line T v 1 zero_le_one le_rfl (2 * Real.pi * t)
      simpa [Prod.mk_zero_zero] using h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by simp) (by
      simp only [Prod.snd_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (cornerY T v).2 1
      simpa using this))

/-! ### The ORIGINAL transport map, with codomain `ieSet` -/

/-- The block point of the original transport (`transportFun` at the tube scale). -/
def trPoint (p : I × loopCircle) : FiniteKinkPlumbing.Space (T.sign 0 (parentOf T v)) :=
  CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
    ((transportFun_periodic (T.sign 0 (parentOf T v) (kinkOf T v)) (tubeScale T v) (tubeScale_width T v)
      (tubeScale_pos T v) p.1).lift p.2)

theorem trPoint_good (p : I × loopCircle) :
    trPoint T v p ∈ FiniteKinkBoundary.boundarySet (T.sign 0 (parentOf T v)) ∧
      ∀ θ, (transportFun_periodic (T.sign 0 (parentOf T v) (kinkOf T v)) (tubeScale T v) (tubeScale_width T v)
        (tubeScale_pos T v) p.1).lift p.2 ≠
        (BoundaryPeriodicFamily.coreCircle (T.sign 0 (parentOf T v) (kinkOf T v)) θ : GlobalSelfPlumbing.Space _) := by
  obtain ⟨τ, θ⟩ := p
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact transport_good (T.sign 0 (parentOf T v)) (kinkOf T v) (tubeScale T v) (tubeScale_width T v)
    (tubeScale_pos T v) (tubeScale_tube T v) (τ, φ)

theorem continuous_trPoint : Continuous (trPoint T v) :=
  (CassonDesignRealization.ArbitraryFinite.block _ _).continuous.comp
    (continuous_periodic_family (continuous_transportFun _ _ (tubeScale_width T v) (tubeScale_pos T v))
      (transportFun_periodic _ _ (tubeScale_width T v) (tubeScale_pos T v)))

/-- **The original transport homotopy, rebuilt with codomain `ieSet`** (M3 at every point). -/
def ieTransport : C(I × loopCircle, ieSet T v) :=
  ⟨fun p => ⟨⟨blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v)) (s, trPoint T v p)),
      rootBlockTrack_mem T v s hs0 hs _ (trPoint_good T v p).1 (trPoint_good T v p).2⟩,
      ie_of_rootTrack T v _ _ (trPoint_good T v p).1 (block_ne_outerMark _ _ _) s hs0 rfl⟩,
    (((blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
      (continuous_const.prodMk (continuous_trPoint T v)))).subtype_mk _).subtype_mk _⟩

theorem ieTransport_zero (φ : ℝ) : fVal T v (ieTransport T v s hs0 hs (0, (φ : loopCircle))) =
    torusLoopPoint T v s (crossAngles T v +
      (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (2 * Real.pi * φ), 0)) := by
  change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
    (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
      (transportFun _ (tubeScale T v) (tubeScale_width T v) (0, φ)))) = _
  rw [transport_zero _ _ (tubeScale_width T v) (tubeScale_pos T v)]
  rfl

theorem ieTransport_one (φ : ℝ) : fVal T v (ieTransport T v s hs0 hs (1, (φ : loopCircle))) =
    torusLoopPoint T v s (crossAngles T v + (0, 2 * Real.pi * φ)) := by
  change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
    (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
      (transportFun _ (tubeScale T v) (tubeScale_width T v) (1, φ)))) = _
  rw [transport_one _ _ (tubeScale_width T v)]
  rfl

/-- The basepoint track is the ORIGINAL longitude (`transport_track`, `longitude_block`). -/
theorem ieTransport_track (τ : I) : fVal T v (ieTransport T v s hs0 hs (τ, 0)) = tubeLongitude T v s τ := by
  change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
    (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
      (transportFun _ (tubeScale T v) (tubeScale_width T v) (τ, 0)))) = _
  rw [transport_track, ← longitude_block]
  rfl

/-! ### The square relation in `ieSet` -/

include hs0 hs in
/-- **Transport + ORIGINAL longitude contraction in `ieSet`.** -/
theorem ieZEps_homotopic_wCross (hT : CoreCassonTarget.NoTerminalVertices T) :
    (ieZEps T v s hs0 hs).Homotopic (ieWCross T v s hs0 hs) := by
  let H := ieTransport T v s hs0 hs
  obtain ⟨H', h'0, h'1⟩ := original_longitude_nullity_in_ie T hT v s hs0 hs
  have hH0 : H (0, 0) = ieRootPt T v s hs0 hs _ (cross_off T v) := by
    apply Subtype.ext; apply Subtype.ext
    have := ieTransport_zero T v s hs0 hs 0
    simp only [mul_zero, Prod.mk_zero_zero, add_zero, QuotientAddGroup.mk_zero] at this
    exact this
  have hH1 : H (1, 0) = ieRootPt T v s hs0 hs _ (cross_off T v) := by
    apply Subtype.ext; apply Subtype.ext
    have := ieTransport_one T v s hs0 hs 0
    simp only [mul_zero, Prod.mk_zero_zero, add_zero, QuotientAddGroup.mk_zero] at this
    exact this
  let Λ : Path (ieRootPt T v s hs0 hs _ (cross_off T v)) (ieRootPt T v s hs0 hs _ (cross_off T v)) :=
    { toFun := fun τ => H (τ, 0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hH0
      target' := hH1 }
  have hsq := square_boundary_homotopic (ieZEps T v s hs0 hs) (ieWCross T v s hs0 hs) Λ Λ
    ⟨fun z : I × I => H (z.1, ((z.2 : ℝ) : loopCircle)), H.continuous.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd)))⟩
    (fun t => Subtype.ext (Subtype.ext (ieTransport_zero T v s hs0 hs t)))
    (fun t => Subtype.ext (Subtype.ext (ieTransport_one T v s hs0 hs t)))
    (fun t => by change H (t, (((0 : I) : ℝ) : loopCircle)) = H (t, 0); rw [coe_I_zero])
    (fun t => by change H (t, (((1 : I) : ℝ) : loopCircle)) = H (t, 0); rw [coe_I_one])
  have hΛ : Λ.Homotopic (Path.refl _) := by
    apply (pathToCircle_nullhomotopic_iff Λ).mp
    let L : C(loopCircle, ieSet T v) :=
      ⟨fun θ => H' (0, θ), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have he : pathToCircle Λ = L := by
      ext θ
      obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
      change fVal T v (pathToCircle Λ ((τ : ℝ) : loopCircle)) = fVal T v (H' (0, ((τ : ℝ) : loopCircle)))
      rw [pathToCircle_coe, h'0]
      exact ieTransport_track T v s hs0 hs τ
    rw [he]
    exact ⟨H' (1, 0), ⟨{ toContinuousMap := H', map_zero_left := fun _ => rfl, map_one_left := h'1 }⟩⟩
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr hsq
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr hΛ, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h
  exact h

/-- The z-rotation conjugates along the corner path, in `ieSet`. -/
theorem ieZCross_conj : ((ieZCross T v s hs0 hs).trans (ieToCorner T v s hs0 hs)).Homotopic
    ((ieToCorner T v s hs0 hs).trans (ieZCorner T v s hs0 hs)) := by
  apply square_boundary_homotopic _ _ _ _
    ⟨fun z : I × I => ieRootPt T v s hs0 hs
        (crossAngles T v + (z.1 : ℝ) • (cornerY T v - crossAngles T v) + (2 * Real.pi * (z.2 : ℝ), 0))
        (off_snd_line T v z.1 z.1.2.1 z.1.2.2 _),
      (((continuous_torusLoopPoint T v s).comp (by fun_prop)).subtype_mk _).subtype_mk _⟩
  · intro t; apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp [Prod.mk_zero_zero]
  · intro t
    apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    apply torusLoopPoint_congr
    · simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v + (t : ℝ) • (cornerY T v - crossAngles T v)).1 1
      simpa using this
    · simp

/-- The w-rotation conjugates along the corner path, in `ieSet`. -/
theorem ieWCross_conj : ((ieWCross T v s hs0 hs).trans (ieToCorner T v s hs0 hs)).Homotopic
    ((ieToCorner T v s hs0 hs).trans (ieWCorner T v s hs0 hs)) := by
  apply square_boundary_homotopic _ _ _ _
    ⟨fun z : I × I => ieRootPt T v s hs0 hs
        (crossAngles T v + (z.1 : ℝ) • (cornerY T v - crossAngles T v) + (0, 2 * Real.pi * (z.2 : ℝ)))
        (off_fst_line T v z.1 z.1.2.1 z.1.2.2 _),
      (((continuous_torusLoopPoint T v s).comp (by fun_prop)).subtype_mk _).subtype_mk _⟩
  · intro t; apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp [Prod.mk_zero_zero]
  · intro t
    apply Subtype.ext; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    apply torusLoopPoint_congr
    · simp
    · simp only [Prod.snd_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v + (t : ℝ) • (cornerY T v - crossAngles T v)).2 1
      simpa using this

/-- The `ε`-th z-rotation is the z-rotation or its reverse. -/
theorem ieZEps_cases : ieZEps T v s hs0 hs = ieZCross T v s hs0 hs ∨
    ieZEps T v s hs0 hs = (ieZCross T v s hs0 hs).symm := by
  rcases epsilon_cases (T.sign 0 (parentOf T v) (kinkOf T v)) with h | h
  · left
    ext t
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    simp only [h, one_mul]
  · right
    ext t
    change torusLoopPoint T v s (crossAngles T v +
        (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (2 * Real.pi * (t : ℝ)), 0)) =
      torusLoopPoint T v s (crossAngles T v + (2 * Real.pi * ((σ t : I) : ℝ), 0))
    apply torusLoopPoint_congr
    · simp only [Prod.fst_add, h, unitInterval.coe_symm_eq]
      have e : (crossAngles T v).1 + 2 * Real.pi * (1 - (t : ℝ)) =
          ((crossAngles T v).1 + -1 * (2 * Real.pi * (t : ℝ))) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [e, exp_int_shift]
    · simp

include hs0 hs in
/-- **The commutator of the corner generators is null in `ieSet`.** -/
theorem ieCornerCommutator_null (hT : CoreCassonTarget.NoTerminalVertices T) :
    (((ieZCorner T v s hs0 hs).trans (ieWCorner T v s hs0 hs)).trans
      ((ieZCorner T v s hs0 hs).symm.trans (ieWCorner T v s hs0 hs).symm)).Homotopic (Path.refl _) := by
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl]
  refine q_commutator (z := Path.Homotopic.Quotient.mk (ieZCross T v s hs0 hs))
    (w := Path.Homotopic.Quotient.mk (ieWCross T v s hs0 hs))
    (k := Path.Homotopic.Quotient.mk (ieToCorner T v s hs0 hs)) ?_ ?_ ?_
  · rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (ieZCross_conj T v s hs0 hs)
  · rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (ieWCross_conj T v s hs0 hs)
  · rw [← Path.Homotopic.Quotient.eq.mpr (ieZEps_homotopic_wCross T v s hs0 hs hT)]
    rcases ieZEps_cases T v s hs0 hs with h | h
    · left; rw [h]
    · right; rw [h, Path.Homotopic.Quotient.mk_symm]

end RootLoops

end Poincare4D.ActualIncomingNativeCutNextSpec
