import R4DAssembly

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2 Row4Design
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- Extended-core geometry on the literal complement, before adding tori. -/
structure NativeCores (Q : LevelTree) where
  charts : OrientedCharts FourSpace (Handle Q)
  base : Complement Q
  core : PortIndex Q 1 → C(Plane,Complement Q)
  proper : ∀ a, IsProperMap (core a)
  image : ∀ a, Subtype.val '' range (core a) = extendedCoreSet Q a
  immersion : ∀ a, ImmersedSurface
    (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 charts) (core a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (core a) base

/-- The distinguished tori and their full-regular reads in the same charts. -/
structure NativeTori {Q : LevelTree} (B : NativeCores Q) where
  torus : PortIndex Q 1 → C(S1 × S1,Complement Q)
  torus_eq : ∀ a p, (torus a p).val = distinguishedTorus Q 2 1 one_le_two a.1 a.2 p
  immersion : ∀ a, ImmersedSurface
    (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 B.charts) (torus a)
  regular : ∀ a, (immersion a).source.regular = univ

structure NativeTorusIncidences {Q : LevelTree} {B : NativeCores Q} (T : NativeTori B) where
  single : ∀ a, TransverseSingle (T.immersion a) (B.immersion a)
  other_core : ∀ a b, a ≠ b → Disjoint (range (T.torus a)) (range (B.core b))

def row3Geometry {Q : LevelTree} {B : NativeCores Q} {T : NativeTori B}
    (H : NativeTorusIncidences T) : Row3Geometry Q where
  charts := B.charts
  base := B.base
  core := B.core
  core_proper := B.proper
  core_image := B.image
  core_immersion := B.immersion
  core_regular := B.regular
  core_based := B.based
  torus := T.torus
  torus_eq := T.torus_eq
  torus_immersion := T.immersion
  torus_regular := T.regular
  single := H.single
  other_core := H.other_core

/-- Open input for all finite prefixes, including terminal prefixes. -/
def nativeCoreTorusTarget : Prop :=
  ∀ Q : LevelTree, ∃ (B : NativeCores Q) (T : NativeTori B), Nonempty (NativeTorusIncidences T)

/-- Open input specific to the actual pinned Row 4 smooth consumer. -/
def compatibleNativeCoreTorusTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ (B : NativeCores Q) (T : NativeTori B),
      Nonempty (NativeTorusIncidences T) ∧ RootChartsCompatible G.smoothStage B.charts ∧
      ∀ a, Nonempty (NormalCrossings (B.immersion a))

theorem torusTransverseOnceTarget_of_native (h : nativeCoreTorusTarget) :
    torusTransverseOnceTarget := by
  intro Q
  obtain ⟨B,T,⟨P⟩⟩ := h Q
  exact ⟨row3Geometry P⟩

theorem compatibleGeometry_of_native (h : compatibleNativeCoreTorusTarget)
    (Q : LevelTree) (G : GeometricTower Q 2) (pin : BlockPin G) :
    ∃ E : Row3Geometry Q, RootChartsCompatible G.smoothStage E.charts ∧
      ∀ a, Nonempty (NormalCrossings (E.core_immersion a)) := by
  obtain ⟨B,T,⟨P⟩,hc,hn⟩ := h Q G pin
  exact ⟨row3Geometry P,hc,hn⟩

end Poincare4D.A9X
