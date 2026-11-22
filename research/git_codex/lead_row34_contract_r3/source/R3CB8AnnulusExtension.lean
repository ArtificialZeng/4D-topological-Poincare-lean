import R3CCollarPushWitness

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1024
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open PlacementContractR3 Thm51Rows34 Row34R3
open Thm51Rows34.R2 (AnnulusCircle EmbeddedShadowAnnulus FourSpace ImmersedSurface
  OrientedCharts identityAmbient)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- The extension is continuous everywhere and agrees with the chosen annulus
at every parameter of the closed strip. Regularity is tested on the open strip. -/
def annulusExtension {Q : LevelTree} {a : PortIndex Q 3}
    (A : C(AnnulusCircle Q a × unitInterval,Stage Q 3)) :
    C(AnnulusCircle Q a × ℝ,Handle Q) :=
  (rootIn Q 3).comp (A.comp ⟨fun p => (p.1,projIcc 0 1 zero_le_one p.2),
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)⟩)

theorem annulusExtension_eq {Q : LevelTree} {a : PortIndex Q 3}
    (A : C(AnnulusCircle Q a × unitInterval,Stage Q 3)) (z : AnnulusCircle Q a) (t : unitInterval) :
    annulusExtension A (z,(t : ℝ)) = (A (z,t)).val := by
  change (A (z,projIcc 0 1 zero_le_one t.val)).val = _
  rw [projIcc_of_mem _ t.property]

theorem embeddedShadow_in_closedCollar {Q T : LevelTree} {I : InternalTower Q 3 T 3}
    {a : PortIndex Q 3} (A : EmbeddedShadowAnnulus I 3 le_rfl a) :
    range A.annulus ⊆ closedCollar I := by
  rintro _ ⟨⟨z,t⟩,rfl⟩
  by_cases h : (0 : ℝ) < t.val
  · exact Or.inl (A.collar z t h)
  · have et : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt h) t.property.1)
    exact Or.inr (et.symm ▸ A.bottom_mem z)

/-- A corrected annulus needs only the open-strip immersion for this
literal continuous extension. The endpoints keep the shadow reads. -/
def correctedAnnulusOfMap {Q T : LevelTree} {I : InternalTower Q 3 T 3}
    {a : PortIndex Q 3} {S : EmbeddedShadowAnnulus I 3 le_rfl a}
    {charts : OrientedCharts FourSpace (Handle Q)}
    (A : C(AnnulusCircle Q a × unitInterval,Stage Q 3))
    (F : ImmersedSurface (identityAmbient charts) (annulusExtension A))
    (hreg : annulusInterior Q a ⊆ F.source.regular)
    (he : ∀ z, A (z,0) = S.annulus (z,0) ∧ A (z,1) = S.annulus (z,1))
    (hc : range A ⊆ closedCollar I) : CorrectedAnnulus I charts a S :=
  ⟨A,annulusExtension A,annulusExtension_eq A,F,hreg,he,hc⟩

end Poincare4D.Row34R31
