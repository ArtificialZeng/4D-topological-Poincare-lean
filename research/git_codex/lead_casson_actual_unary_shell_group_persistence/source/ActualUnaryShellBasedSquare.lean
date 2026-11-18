import ActualUnaryOuterGroup
import UnaryAmalgamInclusions

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Function Topology CategoryTheory
open ActualDesignDatum
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)

/-- Every original closed shell between the indicated depths includes
literally into the original finite union. -/
theorem closedShell_subset_finiteShell (T : LevelTree) (b : End T) {d e n : ℕ}
    (hd : d ≤ n) (hn : n ≤ d+e) : signedClosedShell T b n ⊆ signedFiniteShell T b d e := by
  rintro x ⟨hx,hout⟩
  exact ⟨signedTube_antitone T b hd hx,
    fun h => hout (interior_mono (signedTube_antitone T b (by omega)) h)⟩

theorem finiteShell_subset_finiteShell (T : LevelTree) (b : End T) {d e e' : ℕ}
    (h : e ≤ e') : signedFiniteShell T b d e ⊆ signedFiniteShell T b d e' := by
  rintro x ⟨hx,hout⟩
  exact ⟨hx,fun hh => hout (interior_mono (signedTube_antitone T b (by omega)) hh)⟩

def unaryShellLeftInclusion (T : LevelTree) (b : End T) (d e : ℕ) :
    C(signedFiniteShell T b d e,signedFiniteShell T b d (e+1)) :=
  ContinuousMap.inclusion (finiteShell_subset_finiteShell T b (by omega))

def unaryShellRightInclusion (T : LevelTree) (b : End T) (d e : ℕ) :
    C(signedClosedShell T b (d+e+1),signedFiniteShell T b d (e+1)) :=
  ContinuousMap.inclusion (closedShell_subset_finiteShell T b (by omega) (by omega))

def unaryShellLeftMark (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : T.kinkCount (d+e) (b.val (d+e)) = 1) :
    C(InnerBoundaryParameters,signedFiniteShell T b d e) :=
  (ContinuousMap.inclusion (closedShell_subset_finiteShell T b (by omega) le_rfl)).comp
    (signedClosedShellInnerMark T b (d+e) hu)

theorem unaryShellMarkedSquare_commutes (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : T.kinkCount (d+e) (b.val (d+e)) = 1) :
    (unaryShellLeftInclusion T b d e).comp (unaryShellLeftMark T b d e hu) =
    (unaryShellRightInclusion T b d e).comp (adjacentSignedShellOuterMark T b (d+e) hu) := rfl

/-- The based square to be furnished by the geometric bicollar and
Van Kampen theorem. Its arrows are the actual closed-shell inclusions. -/
def UnaryClosedShellBasedPushout (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : T.kinkCount (d+e) (b.val (d+e)) = 1) : Prop :=
  IsPushout
    (GrpCat.ofHom (FundamentalGroup.map (unaryShellLeftMark T b d e hu) innerPeripheralBase))
    (GrpCat.ofHom (FundamentalGroup.map (adjacentSignedShellOuterMark T b (d+e) hu) innerPeripheralBase))
    (GrpCat.ofHom (FundamentalGroup.map (unaryShellLeftInclusion T b d e)
      (unaryShellLeftMark T b d e hu innerPeripheralBase)))
    (GrpCat.ofHom (FundamentalGroup.map (unaryShellRightInclusion T b d e)
      (adjacentSignedShellOuterMark T b (d+e) hu innerPeripheralBase)))

/-- Both literal topological inclusions inject at the common physical mark. -/
theorem unaryClosedShellBasedPushout_injects (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : T.kinkCount (d+e) (b.val (d+e)) = 1)
    (hP : UnaryClosedShellBasedPushout T b d e hu)
    (hl : Injective (FundamentalGroup.map (unaryShellLeftMark T b d e hu) innerPeripheralBase))
    (hr : Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b (d+e) hu) innerPeripheralBase)) :
    Injective (FundamentalGroup.map (unaryShellLeftInclusion T b d e)
      (unaryShellLeftMark T b d e hu innerPeripheralBase)) ∧
    Injective (FundamentalGroup.map (unaryShellRightInclusion T b d e)
      (adjacentSignedShellOuterMark T b (d+e) hu innerPeripheralBase)) :=
  injective_pushout_legs_of_injective hP hl hr

end Poincare4D.ActualFrontier
