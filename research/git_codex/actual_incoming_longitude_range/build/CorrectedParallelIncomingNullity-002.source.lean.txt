import IncomingPushoffDisk

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingLongitudeRange
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec ActualSameSeamMeridianNextSpec ActualPureMarkedCutNextSpec
variable {n : ℕ}

/-- The original corrected loop with its PROVED incoming seam range. -/
def correctedParallelIncoming (T : LevelTree) (v : Vertex T 1) (θ₀ : loopCircle) :
    C(loopCircle,explicitIncomingFootprint T v) :=
  ⟨fun θ => incomingBoundaryHomotopy T v θ₀ (0,θ),
    (incomingBoundaryHomotopy T v θ₀).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem correctedParallelIncoming_value (T : LevelTree) (v : Vertex T 1) (θ₀ θ : loopCircle) :
    incomingVal T v (correctedParallelIncoming T v θ₀ θ)=(correctedParallelLoop T v θ₀ θ).val :=
  congrArg Subtype.val (boundaryHomotopy_zero T v θ₀ θ)

theorem incomingBoundaryHomotopy_one (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (θ₀ θ : loopCircle) :
    incomingBoundaryHomotopy T v θ₀ (1,θ)=incomingPushDisk T hT v (bdrySrc _ θ₀ θ) := by
  apply Subtype.ext
  apply Subtype.ext
  change incomingVal T v (incomingBoundaryHomotopy T v θ₀ (1,θ))=
    incomingVal T v (incomingPushDisk T hT v (bdrySrc _ θ₀ θ))
  rw [incomingPushDisk_outer T hT v _ (bdrySrc_outer _ θ₀ θ)]
  change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
    (bdry _ θ₀ θ,fieldN (T.sign 1 v) ((1:I):ℝ) (bdry _ θ₀ θ)))=_
  rw [Set.Icc.coe_one,←FiniteNormalPushOff.pushOff_outerCircle]
  rfl

/-- Actual corrected-parallel nullity rebuilt from the NEW incoming disk. -/
theorem correctedParallelIncoming_null (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (θ₀ : loopCircle) : (correctedParallelIncoming T v θ₀).Nullhomotopic := by
  let D : C(loopCircle,explicitIncomingFootprint T v) :=
    (incomingPushDisk T hT v).comp ⟨bdrySrc _ θ₀,continuous_bdrySrc _ θ₀⟩
  let G : ContinuousMap.Homotopy (correctedParallelIncoming T v θ₀) D := {
    toContinuousMap := incomingBoundaryHomotopy T v θ₀
    map_zero_left := fun _ => rfl
    map_one_left := incomingBoundaryHomotopy_one T hT v θ₀ }
  refine nullhomotopic_of_homotopic ⟨G⟩
    ⟨incomingPushDisk T hT v (shrinkSource _ 1 (bdrySrc _ θ₀ 0)),⟨?_⟩⟩
  exact {
    toFun := fun p => incomingPushDisk T hT v (shrinkSource _ p.1 (bdrySrc _ θ₀ p.2))
    continuous_toFun := (incomingPushDisk T hT v).continuous.comp ((continuous_shrinkSource _).comp
      (continuous_fst.prodMk ((continuous_bdrySrc _ θ₀).comp continuous_snd)))
    map_zero_left := fun θ => by
      change incomingPushDisk T hT v (shrinkSource _ 0 (bdrySrc _ θ₀ θ))=
        incomingPushDisk T hT v (bdrySrc _ θ₀ θ)
      congr 1
      exact Subtype.ext (by simp [shrinkSource])
    map_one_left := fun θ => by
      change incomingPushDisk T hT v (shrinkSource _ 1 (bdrySrc _ θ₀ θ))=
        incomingPushDisk T hT v (shrinkSource _ 1 (bdrySrc _ θ₀ 0))
      congr 1
      exact Subtype.ext (by simp [shrinkSource]) }

theorem originalCorrectedParallelIncomingNullityTarget_holds : originalCorrectedParallelIncomingNullityTarget := by
  intro T hT v θ₀
  obtain ⟨x,⟨F⟩⟩ := correctedParallelIncoming_null T hT v θ₀
  exact ⟨F.toContinuousMap,fun θ =>
    (congrArg (incomingVal T v) (F.apply_zero θ)).trans (correctedParallelIncoming_value T v θ₀ θ),
    fun θ => (F.apply_one θ).trans (F.apply_one 0).symm⟩

end Poincare4D.ActualIncomingLongitudeRange
