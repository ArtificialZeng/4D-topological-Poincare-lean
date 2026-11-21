import R3CStatementsR31
import B7WholeExteriorRoof
import B7ExteriorVanKampen
import B7Theorem42ActualAccess

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (BlockPin BasedImageContainment CommonWordSystem ComponentAccess
  basedUpperImage circlePath upperInclusion)
open Row4Design (theorem41Strong)
open B7Theorem42Actual

section Exterior
open B7Exterior B7WholeExterior
variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

private def originalRoofTrack : RetractionTrack (lowerSpine G.spines 0)ᶜ (B7Roof.roof Q) where
  included := (B7Roof.actualDeformation G pin).off
  track := (B7Roof.actualDeformation G pin).motion
  start := (B7Roof.actualDeformation G pin).zero
  finish := (B7Roof.actualDeformation G pin).one_mem
  fixed x hx t := (B7Roof.actualDeformation G pin).fixed t x hx

/-- Actual B7c residue after the two roof retractions. -/
def actualRoofComparisonTarget : Prop :=
  PathConnectedSpace ↥(restrictedRoof h41 G pin) ∧
    ∀ x, Function.Bijective (FundamentalGroup.map (roofInclusion h41 G pin) x)

theorem actualGraft_negligible_of_roof (H : actualRoofComparisonTarget h41 G pin) :
    (actualGraft h41 G pin).I.Negligible G.spines := by
  let D := actualRestrictedDeformation h41 G pin
  let R := originalRoofTrack G pin
  let f := (actualPlacement h41 G pin).I.outsideInclusion G.spines
    (lowerSpine_subset h41 G pin)
  let := H.1
  refine ⟨lowerSpine_subset h41 G pin,isPathConnected_iff_pathConnectedSpace.mp
    D.isPathConnected_of_pathConnected,fun x => ?_⟩
  change Function.Bijective (FundamentalGroup.map f x)
  have hD : Function.Bijective (FundamentalGroup.map D.retraction x) :=
    equiv_pi1 D.equiv.symm x
  have hR : Function.Bijective (FundamentalGroup.map R.retraction (f x)) :=
    equiv_pi1 R.equiv.symm (f x)
  have hsquare : (roofInclusion h41 G pin).comp D.retraction = R.retraction.comp f :=
    retraction_comparison h41 G pin
  have hcomp : Function.Bijective (FundamentalGroup.map (R.retraction.comp f) x) := by
    rw [← hsquare,pi1_map_comp]
    exact (H.2 (D.retraction x)).comp hD
  rw [pi1_map_comp] at hcomp
  refine ⟨fun a b hab => hcomp.1 (congrArg
    (FundamentalGroup.map R.retraction (f x)) hab),fun y => ?_⟩
  obtain ⟨z,hz⟩ := hcomp.2 (FundamentalGroup.map R.retraction (f x) y)
  exact ⟨z,hR.1 hz⟩

end Exterior

section Words
variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "W" => upperWitness h41 G pin

/-- Exact marked word residue, with the actual old anchors and common root
base already fixed by the component construction. -/
structure ActualRootWords where
  Y : Type
  read : FundamentalGroup (SpineComplement G.spines 0) (W).base ≃* FreeGroup (Option Y)
  old_words : (basedUpperImage (W).oldAccess).map read.toMonoidHom =
    Subgroup.closure (range (fun y : Y => FreeGroup.of (some y)))
  meridian : C(S1,SpineComplement G.spines 0)
  meridian_eq : ∀ z, (meridian z).val = linkingCircle Q 3 0 (by decide) (rootVertex Q) z
  meridian_access : Path (W).base (meridian one)
  meridian_word : read (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((meridian_access.trans (circlePath meridian)).trans meridian_access.symm))) = FreeGroup.of none

theorem actualGraft_based_of_words (L : ActualRootWords h41 G pin) :
    BasedImageContainment (actualGraft h41 G pin).I G.spines := by
  let N := sourceUpperAccess h41 G pin
  let M : CommonWordSystem (actualPlacement h41 G pin).I G.spines :=
    ⟨(W).base,L.Y,L.read,(W).old_off,actual_upper_off h41 G pin,(W).oldAccess,N,
      L.old_words,L.meridian,L.meridian_eq,L.meridian_access,L.meridian_word⟩
  refine ⟨M,fun a => ⟨a,fun γ => ?_⟩⟩
  let e := upperHomeomorph h41 G pin
  let he := (e.apply_symm_apply ((W).newAccess.anchor a)).symm
  let δ := (γ.map e.continuous).cast he he
  have hc : N.loopClass a γ = (W).newAccess.loopClass a δ := by
    unfold ComponentAccess.loopClass
    congr 2
  exact ⟨(W).oldLoop a δ,congrArg L.read (hc.trans ((W).loopClass_eq a δ))⟩

end Words

theorem graftPi1Target_of_actual (h41 : theorem41Strong)
    (hroof : ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
      actualRoofComparisonTarget h41 G pin)
    (hword : ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G),
      Nonempty (ActualRootWords h41 G pin)) : graftPi1Target h41 :=
  ⟨fun Q G pin => actualGraft_negligible_of_roof h41 G pin (hroof Q G pin),
   fun Q G pin => (hword Q G pin).elim (actualGraft_based_of_words h41 G pin)⟩

end Poincare4D.Row34R31
