import A9XCrossingsReduction6
import A9XStandardCoreObstruction6
import A9XAttachingNeedsSeamChart6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteKinkPorts (center)
open FiniteBranchingPlumbingTower (PortIndex childCount)

abbrev positiveChildKink : Fin (childCount unaryTower 1 unaryPort) := (0 : Fin 1)
abbrev negativeChildKink : Fin (childCount negativeUnaryTower 1 negativeUnaryPort) := (0 : Fin 1)

theorem positiveChildKink_unique (j : Fin (childCount unaryTower 1 unaryPort)) :
    j = positiveChildKink := Subsingleton.elim (α := Fin 1) _ _
theorem negativeChildKink_unique (j : Fin (childCount negativeUnaryTower 1 negativeUnaryPort)) :
    j = negativeChildKink := Subsingleton.elim (α := Fin 1) _ _

/-- The positive record with its fixed core map awaits a full recharted
core, standard source germs at three marks, and exterior injectivity. -/
def positivePinnedGeometryOfRechartedCore
    (I : JoinedCoreImmersions positivePinnedAtlas)
    (hI : ∀ a, (I a).source.regular = univ)
    (hL : CoreSourceStandardAt (I unaryPort).source (center (positiveChildKink,false)))
    (hR : CoreSourceStandardAt (I unaryPort).source (center (positiveChildKink,true)))
    (hT : CoreSourceStandardAt (I unaryPort).source (rightArmSource unaryPort rightArmContactParam))
    (hE : JoinedCoreNoExteriorDoublePoints unaryPort) :
    Row3GeometryR32 unaryTower positivePinnedR32.smoothStage joinSupport := by
  let S := positivePinnedR32.smoothStage
  let C := positivePinnedAtlas
  have hX : ∀ a, NormalCrossings (I a) := by
    intro a
    rw [unaryPort_unique a]
    exact joinedCoreNormalCrossingsOfNoExterior S C positivePinnedAtlas_compatible positivePinnedAtlas_cover
      unaryPort positiveChildKink positiveChildKink_unique (I unaryPort) (hI unaryPort) hL hR hE
  let M := joinedSingleOfStandardAtContact S C positivePinnedAtlas_compatible positivePinnedAtlas_cover
    unaryPort (I unaryPort) (hI unaryPort) hT
  exact unaryGeometryR32OfParts S unaryPort unaryPort_unique C positivePinnedAtlas_compatible
    positivePinnedAtlas_cover I hI hX M.first M.second M.transverse

/-- Exact remaining inputs for the negative path with the standard source. -/
def negativePinnedGeometryOfResidues
    (hA : JoinedCoreAttachingRegular negativePinnedR32.smoothStage negativeUnaryPort)
    (hR : JoinedCoreStrictExteriorRegular negativePinnedR32.smoothStage negativeUnaryPort)
    (hE : JoinedCoreNoExteriorDoublePoints negativeUnaryPort) :
    Row3GeometryR32 negativeUnaryTower negativePinnedR32.smoothStage joinSupport := by
  let S := negativePinnedR32.smoothStage
  let C := negativePinnedAtlas
  have hI : ∀ a : PortIndex negativeUnaryTower 1, JoinedCoreStageRegular S a := by
    intro a
    rw [negativeUnaryPort_unique a]
    exact (joinedCoreStageRegular_iff_residues S negativeUnaryPort).mpr ⟨hA,hR⟩
  let I := fun a => joinedCoreImmersionOfStage S C negativePinnedAtlas_compatible negativePinnedAtlas_cover a (hI a)
  have hX : ∀ a, NormalCrossings (I a) := by
    intro a
    rw [negativeUnaryPort_unique a]
    exact joinedCoreNormalCrossingsOfNoExterior S C negativePinnedAtlas_compatible negativePinnedAtlas_cover
      negativeUnaryPort negativeChildKink negativeChildKink_unique (I negativeUnaryPort) rfl
      (coreSourceStandardAt_standard _) (coreSourceStandardAt_standard _) hE
  let M := joinedSingleOfStage S C negativePinnedAtlas_compatible negativePinnedAtlas_cover
    negativeUnaryPort (hI negativeUnaryPort)
  exact unaryGeometryR32OfParts S negativeUnaryPort negativeUnaryPort_unique C negativePinnedAtlas_compatible
    negativePinnedAtlas_cover I (fun _ => rfl) hX M.first M.second M.transverse

end Poincare4D.A9X
