import R3CB8AnnulusExtension
import R3CB8ShadowConsumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1024
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (BlockPin FourSpace OrientedCharts RootChartsCompatible
  EmbeddedShadowCollar ImmersedSurface identityAmbient TransverseSingleOn
  rootIn closedCollar AnnulusUnionNegligible BasedImageContainment)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (theorem41Strong)
open Row34R3 (CorrectedAnnulus ImmersedCleanCollar actualCollarTorusPush annulusInterior)

/-- Boundary-preserving regularization in one common compatible atlas.
The family can be chosen jointly with its later geometric duals. -/
structure CorrectedAnnulusFamily {Q T : LevelTree} (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3)
    (A : EmbeddedShadowCollar I 3 le_rfl) where
  charts : OrientedCharts FourSpace (Handle Q)
  compatible : RootChartsCompatible S charts
  annuli : ∀ a : PortIndex Q 3, CorrectedAnnulus I charts a (A.annuli a)

/-- The residual geometric data on the chosen annuli and the SAME
actual inward track. Its torus is fixed by the real placement. -/
structure CorrectedCollarGeometry {Q T : LevelTree} {S : SmoothStage Q 3} {I : InternalTower Q 3 T 3}
    {A : EmbeddedShadowCollar I 3 le_rfl} (F : CorrectedAnnulusFamily S I A) where
  torusImm : ∀ a : PortIndex Q 3, ImmersedSurface (identityAmbient F.charts)
    ((rootIn Q 3).comp (actualCollarTorusPush S I a).inward)
  torusReg : ∀ a, (torusImm a).source.regular = univ
  incidence : ∀ a, TransverseSingleOn (F.annuli a).immersion (torusImm a)
    (annulusInterior Q a) univ
  otherRim : ∀ a b, a ≠ b → Disjoint (range (F.annuli a).annulus)
    (range (distinguishedTorus Q 3 3 le_rfl b.1 b.2))
  otherPushed : ∀ a b, a ≠ b → Disjoint (range (F.annuli a).annulus)
    (range (actualCollarTorusPush S I b).inward)
  separate : ∀ a b, a ≠ b → Disjoint (range (F.annuli a).annulus) (range (F.annuli b).annulus)
  sphere : PortIndex Q 3 → C(CylinderSphere,Stage Q 3)
  sphereCollar : ∀ a, range (sphere a) ⊆ closedCollar I
  sphereImm : ∀ a, ImmersedSurface (identityAmbient F.charts) ((rootIn Q 3).comp (sphere a))
  sphereReg : ∀ a, (sphereImm a).source.regular = univ
  dual : ∀ a, TransverseSingleOn (sphereImm a) (F.annuli a).immersion univ (annulusInterior Q a)
  otherAnnulus : ∀ a b, a ≠ b → Disjoint (range (sphere a)) (range (F.annuli b).annulus)
  negligible : AnnulusUnionNegligible {x : I.Outside | ∃ a, x.val ∈ range (F.annuli a).annulus}

def correctedCollarOfActualTori {Q T : LevelTree} {S : SmoothStage Q 3}
    {I : InternalTower Q 3 T 3} {A : EmbeddedShadowCollar I 3 le_rfl}
    (F : CorrectedAnnulusFamily S I A) (H : CorrectedCollarGeometry F) : ImmersedCleanCollar S I where
  charts := F.charts
  compatible := F.compatible
  shadows := A
  annuli := F.annuli
  torus := actualCollarTorusPush S I
  torus_immersion := H.torusImm
  torus_regular := H.torusReg
  incidence := H.incidence
  other_torus := H.otherRim
  other_inward_torus := H.otherPushed
  disjoint := H.separate
  sphere := H.sphere
  sphere_collar := H.sphereCollar
  sphere_immersion := H.sphereImm
  sphere_regular := H.sphereReg
  geometric_dual := H.dual
  other_annulus := H.otherAnnulus
  negligible_union := H.negligible

/-- The missing same-shadow correction with the actual push. Both
existential choices belong to the same collar and the same atlas. -/
def actualTorusCorrectionTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∀ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      BlockPin G' → I.IsSmooth G.smoothStage G'.smoothStage →
      I.Agreement G.spines G'.spines 2 (by decide) (by decide) → I.Negligible G.spines →
      BasedImageContainment I G.spines → ∀ A : EmbeddedShadowCollar I 3 le_rfl,
        ∃ F : CorrectedAnnulusFamily G.smoothStage I A, Nonempty (CorrectedCollarGeometry F)

theorem collarCorrectionTarget_of_actual_tori (h : actualTorusCorrectionTarget) :
    Row34R3.collarCorrectionTarget := by
  intro Q G pin T G' I pin' hs ha hn hb A
  obtain ⟨F,⟨H⟩⟩ := h Q G pin T G' I pin' hs ha hn hb A
  exact ⟨correctedCollarOfActualTori F H,rfl⟩

/-- Exact correction needed by the actual Theorem 4.3 chain, with the
shadow and both families on the same canonical placement. -/
def actualSelectedCollarTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
    let P := actualGraft h41 G pin
    ∀ A : EmbeddedShadowCollar P.I 3 le_rfl,
      ∃ F : CorrectedAnnulusFamily G.smoothStage P.I A, Nonempty (CorrectedCollarGeometry F)

theorem cleanCollarStrong_of_actual (h41 : theorem41Strong) (hs : graftTarget h41)
    (hπ : graftPi1Target h41) (hS : actualShadowTarget h41)
    (hC : actualSelectedCollarTarget h41) : Row34R3.cleanCollarStrong := by
  intro Q G pin
  obtain ⟨A⟩ := hS Q G pin
  obtain ⟨F,⟨J⟩⟩ := hC Q G pin A
  let R := smoothActualGraft h41 G pin (hs Q G pin)
  exact ⟨R,Row34R3.actualGraft_agrees h41 G pin (hs Q G pin),hπ.1 Q G pin,hπ.2 Q G pin,
    ⟨correctedCollarOfActualTori F J⟩⟩

end Poincare4D.Row34R31
