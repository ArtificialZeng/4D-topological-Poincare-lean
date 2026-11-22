import ActualUnaryTailShellSets
import ActualWhiteheadPrototypeExterior
import ActualWhiteheadCoreEssential

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters cofaceParam parentOuter boundaryRestrict parameterGauge signedTubeParam₀)
open ActualMultiChildFramed
open ActualDepthDesign (stdPath stdPath_succ stdPattern continuous_stdPath injective_stdPath)
open ActualDesignDatum (injective_cofaceParam parameterGauge_involutive prototypeExterior)

private theorem unaryRadialBoundary_fix (p : FiniteKinkPorts.OuterTorus 1) :
    boundaryRestrict radialNormalizer (parentOuterN p) = parentOuterN p := by
  rw [parentOuterN_one]
  exact Subtype.ext (radialNormalizer_parentOuter p)

/-- The existing unary radial normalization in solid-torus coordinates,
as an ambient homeomorphism fixing the whole original parent boundary. -/
def unaryRadialCoordinates : Parameters ≃ₜ Parameters :=
  (cofaceHomeomorph 1).trans
    ((restrictCoface (boundaryRestrict radialNormalizer) unaryRadialBoundary_fix).trans
      (cofaceHomeomorph 1).symm)

theorem cofaceParam_unaryRadialCoordinates (a : Parameters) :
    cofaceParam 1 (unaryRadialCoordinates a) = radialNormalizer (cofaceParam 1 a) := by
  change (cofaceHomeomorph 1
    ((cofaceHomeomorph 1).symm
      (restrictCoface (boundaryRestrict radialNormalizer) unaryRadialBoundary_fix (cofaceHomeomorph 1 a)))).val.val = _
  rw [Homeomorph.apply_symm_apply,restrictCoface_apply]
  rfl

theorem unaryRadialCoordinates_fixes_outer (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) :
    unaryRadialCoordinates a = a := by
  apply injective_cofaceParam 1
  rw [cofaceParam_unaryRadialCoordinates]
  have hb : ‖((cofaceParam 1 a).1 : ℂ)‖ = FiniteKinkPorts.outerRadius 1 := by
    change ‖(FiniteKinkPorts.outerRadius 1 / 2) • (a.2 : ℂ)‖ = _
    rw [norm_smul,ha,Real.norm_of_nonneg (div_pos (FiniteKinkPorts.outerRadius_pos 1) two_pos).le]
    ring
  let p : FiniteKinkPorts.OuterTorus 1 :=
    (⟨((cofaceParam 1 a).1 : ℂ),mem_sphere_zero_iff_norm.mpr hb⟩,(cofaceParam 1 a).2)
  exact radialNormalizer_parentOuter p

/-- This formula uses the gauge dictated by the original port, retaining
both the longitude reversal and the original signed normal mark. -/
theorem unaryPattern_read {n : ℕ} (hn : n = 1) (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    stdPattern sign k a =
      unaryRadialCoordinates (signedTubeParam₀ (xor (sign k) true) (parameterGauge true (sign k) a)) := by
  subst n
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have hs : sign = fun _ : Fin 1 => sign 0 := by
    funext k
    rw [Subsingleton.elim k 0]
  let s := sign 0
  have e : sign = fun _ : Fin 1 => s := hs
  apply injective_cofaceParam 1
  rw [cofaceParam_unaryRadialCoordinates]
  change cofaceParam 1 (patternStd sign (fun _ => true) sign 0 a) =
    radialNormalizer (ActualBoundaryPsi.target s true s a)
  rw [cofaceParam_patternStd,radialNormalizer_target,e]

def signedBranchPortSign (T : LevelTree) (b : End T) (n : ℕ) : Bool :=
  T.sign n (T.children n (b.val (n+1))).1 (T.children n (b.val (n+1))).2

/-- The literal child, with all its original source parameters, is the
normalized signed Whitehead tube in its literal parent coordinates. -/
theorem signedBranchChild_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (a : Parameters) :
    stdPath T (n+1) (b.val (n+1)) a = stdPath T n (b.val n)
      (unaryRadialCoordinates (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)
        (parameterGauge true (signedBranchPortSign T b n) a))) := by
  have hchild : T.kinkCount n (T.children n (b.val (n+1))).1 = 1 :=
    (congrArg (T.kinkCount n) (b.property n)).trans hu
  rw [stdPath_succ,Function.comp_apply,unaryPattern_read hchild]
  exact congrArg (fun v => stdPath T n v _) (b.property n)

theorem signedBranchChild_range_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    signedTube T b (n+1) = (stdPath T n (b.val n) ∘ unaryRadialCoordinates) ''
      range (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨parameterGauge true (signedBranchPortSign T b n) a,rfl⟩,(signedBranchChild_read T b n hu a).symm⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    refine ⟨parameterGauge true (signedBranchPortSign T b n) a,?_⟩
    rw [signedBranchChild_read T b n hu,parameterGauge_involutive]
    rfl

/-- Full closed parent coordinates. They extend to the whole parent
tube, including its original outer torus. -/
def signedParentCoordinates (T : LevelTree) (b : End T) (n : ℕ) :
    Parameters ≃ₜ signedTube T b n :=
  unaryRadialCoordinates.trans
    ((continuous_stdPath T n _).isClosedEmbedding (injective_stdPath T n _)).isEmbedding.toHomeomorph

theorem signedParentCoordinates_read (T : LevelTree) (b : End T) (n : ℕ) (a : Parameters) :
    (signedParentCoordinates T b n a).val = stdPath T n (b.val n) (unaryRadialCoordinates a) := rfl

theorem signedParentCoordinates_outer (T : LevelTree) (b : End T) (n : ℕ)
    (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) :
    (signedParentCoordinates T b n a).val = stdPath T n (b.val n) a := by
  rw [signedParentCoordinates_read,unaryRadialCoordinates_fixes_outer a ha]

theorem signedParentCoordinates_child (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (a : Parameters) :
    (signedParentCoordinates T b n (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)
      (parameterGauge true (signedBranchPortSign T b n) a))).val =
      stdPath T (n+1) (b.val (n+1)) a :=
  (signedBranchChild_read T b n hu a).symm

end Poincare4D.ActualFrontier
