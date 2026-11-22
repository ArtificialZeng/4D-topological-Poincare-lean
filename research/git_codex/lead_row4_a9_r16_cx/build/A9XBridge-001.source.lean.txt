import A9XFoldHomotopy
import A9XFiniteAtlas
import GPLRow4CompressionWindows

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 Row4Design GPL.Global
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)

structure RoundedAtlas where
  geometry : Geometry (coreAmbient E)
  source : PortIndex Q 1 → OrientedCharts Plane CylinderSphere
  regular : ∀ a, (source a).regular = univ
  reads : ∀ a, FiniteNativeReads geometry.atlas (source a) (foldRepaired R a)

def roundedAtlasTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
    Nonempty (RoundedAtlas R E)

def roundedImmersion (A : RoundedAtlas R E) (a : PortIndex Q 1) :
    ImmersedSurface (coreAmbient E) (foldRepaired R a) :=
  immersionOfFiniteReads (A.reads a)

theorem roundedCompactWindow (A : RoundedAtlas R E) (a : PortIndex Q 1) :
    ∃ W : Window A.geometry (roundedImmersion R E A a), W.window = univ :=
  finiteReads_compactWindow (A.reads a) isCompact_univ (by rw [A.regular a])

def movedHomotopy {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] {C : IntersectionAmbient X} {D : Geometry C}
    {f : C(M,X)} {g : C(N,X)} {S : ImmersedSurface C f} {T : ImmersedSurface C g}
    {P : Problem D S T} {ε : ℝ} (J : Result P ε) :
    f.Homotopy (moved (J.lift 1) f) where
  toContinuousMap := ⟨fun p => J.lift p.1 (f p.2),
    J.lift_joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (f.continuous.comp continuous_snd))⟩
  map_zero_left p := by
    change J.lift 0 (f p) = f p
    rw [J.lift_initial 0 le_rfl]
    rfl
  map_one_left _ := rfl

/-- Apply the accepted general-position theorem to a repaired immersion on
the literal sphere. The original compression homotopy composes at its exact endpoint. -/
theorem foldSingleCorePosition (A : RoundedAtlas R E) (a b : PortIndex Q 1)
    (P : Problem A.geometry (roundedImmersion R E A a) (E.core_immersion b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : Result P ε, ∃ W : Window A.geometry J.immersion,
      W.window = (univ : Set CylinderSphere) ∧
      ((R.compression a.1 a.2).sphere).Homotopic (moved (J.lift 1) (foldRepaired R a)) := by
  obtain ⟨J⟩ := globalDiskTransversality_holds _ _ _ (coreAmbient E) A.geometry
    (foldRepaired R a) (E.core b) (roundedImmersion R E A a) (E.core_immersion b) P ε hε
  have hr : J.immersion.source.regular = univ := by
    rw [J.same_source]
    exact A.regular a
  obtain ⟨W,hW⟩ := compactWindow_holds J.immersion A.geometry univ isCompact_univ (by rw [hr])
  exact ⟨J,W,hW,⟨(foldFromOriginal R a).toHomotopy.trans (movedHomotopy J)⟩⟩

/-- Common terminal incidence and the geometric coefficient calculation.
One moved surface is used against every core, with one basing for all its labels. -/
structure CommonPairedPosition (a : PortIndex Q 1) where
  terminal : C(CylinderSphere,Complement Q)
  from_rounding : (foldRepaired R a).Homotopic terminal
  immersion : ImmersedSurface (coreAmbient E) terminal
  regular : immersion.source.regular = univ
  based : BasedSurface terminal E.base
  intersections : ∀ b, FiniteIntersections immersion (E.core_immersion b)
  coefficient : ∀ b, groupRingPairing (intersections b) based (E.core_based b) =
    if a = b then (1 : MonoidAlgebra ℤ (FundamentalGroup (Complement Q) E.base)) else 0

def commonPairedPositionTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
    RoundedAtlas R E → ∀ a, Nonempty (CommonPairedPosition R E a)

theorem torusCompressionBridgeTarget_of_rounding (hA : roundedAtlasTarget)
    (hP : commonPairedPositionTarget) : torusCompressionBridgeTarget := by
  intro Q R E
  obtain ⟨A⟩ := hA Q R E
  let P (a : PortIndex Q 1) := Classical.choice (hP Q R E A a)
  refine ⟨{
    sphere := fun a => (P a).terminal
    from_compression := fun a => (foldFromOriginal_homotopic R a).trans (P a).from_rounding
    immersion := fun a => (P a).immersion
    regular := fun a => (P a).regular
    based := fun a => (P a).based
    intersections := fun a => (P a).intersections
    pairing := fun a => (P a).coefficient }⟩

end Poincare4D.A9X
