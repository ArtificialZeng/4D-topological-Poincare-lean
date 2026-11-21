import A9XActualCore3
import A9AUnfoldSphere
import R3CRow3

noncomputable section
set_option autoImplicit false

namespace Poincare4D.A9X
open Set Topology
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- The declared bend neighbourhoods are in the source of the literal
extended-core parametrizations. Their closures may run to the deleted spine. -/
abbrev BendNeighborhoodR32 (Q : LevelTree) := PortIndex Q 1 → Set Plane

/-- The geometry handed to A9 and B4. The stage and the supports of the
proper tracks are fixed before the geometry is supplied. -/
structure Row3GeometryR32 (Q : LevelTree) (S : SmoothStage Q 2)
    (B : BendNeighborhoodR32 Q) where
  charts : OrientedCharts FourSpace (Handle Q)
  compatible : RootChartsCompatible S charts
  interior_covered : ∀ (x : Stage Q 2), x ∉ physicalBoundary Q 2 → x.val ∈ charts.regular
  base : Complement Q
  core : PortIndex Q 1 → C(Plane, Complement Q)
  core_proper : ∀ a, IsProperMap (core a)
  core_off_boundary : ∀ a z, (core a z).val ∉ physicalBoundary Q 2
  core_disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))
  core_track : PortIndex Q 1 → C(unitInterval × Plane, Complement Q)
  core_track_proper : ∀ a, IsProperMap (core_track a)
  core_track_zero : ∀ a z, core_track a (0,z) = actualExtendedCore Q a z
  core_track_one : ∀ a z, core_track a (1,z) = core a z
  bend_closed : ∀ a, IsClosed (B a)
  core_track_fixed : ∀ a (t : unitInterval) z, z ∉ B a →
    core_track a (t,z) = actualExtendedCore Q a z
  core_immersion : ∀ a, ImmersedSurface
    (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 charts) (core a)
  core_regular : ∀ a, (core_immersion a).source.regular = univ
  crossings : ∀ a, NormalCrossings (core_immersion a)
  core_based : ∀ a, BasedSurface (core a) base
  torus_radius : ℝ
  torus_radius_mem : torus_radius ∈ Ioo (2/3 : ℝ) 1
  torus : PortIndex Q 1 → C(S1 × S1, Complement Q)
  torus_eq : ∀ a p, torus a p = A9A.inwardTorus Q torus_radius
    ⟨by linarith [torus_radius_mem.1],torus_radius_mem.2⟩ a p
  torus_immersion : ∀ a, ImmersedSurface
    (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 charts) (torus a)
  torus_regular : ∀ a, (torus_immersion a).source.regular = univ
  single : ∀ a, TransverseSingle (torus_immersion a) (core_immersion a)
  other_core : ∀ a b, a ≠ b → Disjoint (range (torus a)) (range (core b))

namespace Row3GeometryR32
variable {Q : LevelTree} {S : SmoothStage Q 2} {B : BendNeighborhoodR32 Q}

abbrev ambient (E : Row3GeometryR32 Q S B) :=
  complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 E.charts

theorem core_track_stationary (E : Row3GeometryR32 Q S B) (a : PortIndex Q 1)
    (h : B a = ∅) (t : unitInterval) (z : Plane) :
    E.core_track a (t,z) = actualExtendedCore Q a z :=
  E.core_track_fixed a t z (h.symm ▸ notMem_empty z)

end Row3GeometryR32

abbrev OutputsR32 (Q : LevelTree) := Row3Output (SpinesR3Assembly.finiteSpines Q 2)

structure Row3WhitneyDualR32 {Q : LevelTree} {S : SmoothStage Q 2}
    {B : BendNeighborhoodR32 Q} (R : OutputsR32 Q) (E : Row3GeometryR32 Q S B) where
  sphere : PortIndex Q 1 → C(CylinderSphere, Complement Q)
  from_compression : ∀ a, ((R.compression a.1 a.2).sphere).Homotopic (sphere a)
  immersion : ∀ a, ImmersedSurface E.ambient (sphere a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (sphere a) E.base
  intersections : ∀ a b, FiniteIntersections (immersion a) (E.core_immersion b)
  point : ∀ a b, Option (Fin (intersections a b).count)
  point_isSome : ∀ a b, (point a b).isSome ↔ a = b
  paired : ∀ a b, Row4Design.WhitneyPaired (intersections a b) (based a) (E.core_based b) (point a b)

section A9
variable {Q : LevelTree} {S : SmoothStage Q 2} {B : BendNeighborhoodR32 Q}

def CapInteriorSmoothingTargetR32 (R : OutputsR32 Q) (E : Row3GeometryR32 Q S B) : Prop :=
  ∀ a : PortIndex Q 1,
    ∃ (f : C(CylinderSphere,Complement Q)) (I : ImmersedSurface E.ambient f),
      I.source.regular = univ ∧
      (A9A.row3UnfoldedRounded R a (by norm_num : (0 : ℝ) < 1/7) le_rfl).Homotopic f

def ParallelCapWhitneyPairingTargetR32 (R : OutputsR32 Q) (E : Row3GeometryR32 Q S B) : Prop :=
  (∀ a : PortIndex Q 1,
    ∃ (f : C(CylinderSphere,Complement Q)) (I : ImmersedSurface E.ambient f),
      I.source.regular = univ ∧ (R.compression a.1 a.2).sphere.Homotopic f) →
    Nonempty (Row3WhitneyDualR32 R E)

structure Row3AlgebraicDualOutputR32 (R : OutputsR32 Q)
    (E : Row3GeometryR32 Q S B) where
  sphere : PortIndex Q 1 → C(CylinderSphere, Complement Q)
  from_compression : ∀ a, ((R.compression a.1 a.2).sphere).Homotopic (sphere a)
  immersion : ∀ a, ImmersedSurface E.ambient (sphere a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (sphere a) E.base
  intersections : ∀ a b, FiniteIntersections (immersion a) (E.core_immersion b)
  pairing : ∀ a b, groupRingPairing (intersections a b) (based a) (E.core_based b) =
    if a = b then (1 : MonoidAlgebra ℤ (FundamentalGroup (Complement Q) E.base)) else 0

def Row3WhitneyDualR32.toOutput {R : OutputsR32 Q}
    {E : Row3GeometryR32 Q S B} (D : Row3WhitneyDualR32 R E) : Row3AlgebraicDualOutputR32 R E where
  sphere := D.sphere
  from_compression := D.from_compression
  immersion := D.immersion
  regular := D.regular
  based := D.based
  intersections := D.intersections
  pairing a b := by
    rw [Row4Design.pairing_of_whitneyPaired _ _ _ _ (D.paired a b)]
    by_cases h : a = b
    · rw [ite_eq_left ((D.point_isSome a b).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((D.point_isSome a b).mp h')),ite_eq_right h]

def torusCompressionBridgeTargetR32 (R : OutputsR32 Q) (E : Row3GeometryR32 Q S B) : Prop :=
  Nonempty (Row3AlgebraicDualOutputR32 R E)

/-- The exact same geometry is an index of both inputs and the output. -/
def a9TargetR32 (R : OutputsR32 Q) (E : Row3GeometryR32 Q S B) : Prop :=
  Nonempty (Row3WhitneyDualR32 R E)

theorem a9TargetR32_of_parts {R : OutputsR32 Q} {E : Row3GeometryR32 Q S B}
    (hcap : CapInteriorSmoothingTargetR32 R E) (hpair : ParallelCapWhitneyPairingTargetR32 R E) :
    a9TargetR32 R E := by
  apply hpair
  intro a
  obtain ⟨f,I,hI,hf⟩ := hcap a
  exact ⟨f,I,hI,(A9A.row3UnfoldedRounded_from_compression R a
    (by norm_num : (0 : ℝ) < 1/7) le_rfl).trans hf⟩

theorem torusCompressionBridgeTargetR32_of_parts {R : OutputsR32 Q} {E : Row3GeometryR32 Q S B}
    (hcap : CapInteriorSmoothingTargetR32 R E) (hpair : ParallelCapWhitneyPairingTargetR32 R E) :
    torusCompressionBridgeTargetR32 R E := by
  obtain ⟨W⟩ := a9TargetR32_of_parts hcap hpair
  exact ⟨W.toOutput⟩

end A9

end Poincare4D.A9X
