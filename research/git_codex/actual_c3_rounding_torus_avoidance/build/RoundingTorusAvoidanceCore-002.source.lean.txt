import RoundingTorusAvoidanceTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingTorusAvoidance
open Set Metric Function Topology unitInterval
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualC3VariableGlobal (nativeH homotopy_mem)
open ActualC3VariableWidth (H)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3NativeRadiusReadout (readoutRect)

/-- A true point in the SAME original patch, with small second coordinate,
misses the original interior torus whose second radius is 3/16. -/
lemma small_patch_avoids_inner_torus (T : LevelTree) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 1 v j))
    (hp : ‖(KinkyPlumbing.closedRealization (T.sign 1 v j)
      (by norm_num : normalRadius ≤ portRadius) p).2‖ < normalRadius)
    (u : Circle × Circle) :
    blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j p) ≠
      TorusNeighborhood.innerTorPoint T v j u := by
  intro he
  have hb := (DistinguishedTorus.isEmbedding_blockIn T 1 v).injective he
  have hlocal := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (T.sign 1 v) j).injective hb
  have hreal := congrArg (KinkyPlumbing.closedRealization (T.sign 1 v j)
    (by norm_num : normalRadius ≤ portRadius)) hlocal
  rw [TorusNeighborhood.collarPatch_realization] at hreal
  rw [hreal] at hp
  change ‖(ThreeStageMeridian.faceRadius + (0 : ℝ)) • (u.2 : ℂ)‖ < normalRadius at hp
  rw [add_zero, norm_smul, Circle.norm_coe, mul_one,
    TorusNeighborhood.radii_num.2.2.1, Real.norm_of_nonneg (by norm_num)] at hp
  norm_num [normalRadius] at hp

/-- The actual variable-width homotopy has small second patch coordinate. -/
theorem roundingTorusAvoidanceTarget_holds : roundingTorusAvoidanceTarget := by
  intro T w hk s x hx u
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  have hm := homotopy_mem T w hk s hx
  rw [nativeH, lChartDiffeo_apply _ _ _ hm]
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2,false)
  have hn := ActualC3RoundingNative.crease_norm_bounds
    (fun q => ActualC3VariableWidth.smoothMax (ActualC3VariableWidth.width s x.1,q))
    hx (ActualC3VariableWidth.smoothMax_bound _ _)
  change (0 < ‖(H (s,x)).1‖ ∧ ‖(H (s,x)).1‖ < normalRadius) ∧
    (0 < ‖(H (s,x)).2‖ ∧ ‖(H (s,x)).2‖ < normalRadius) at hn
  have hb : H (s,x) + readoutShift T w ∈ blockSrc (some a) := by
    refine ⟨?_, ?_⟩
    · simpa [readoutShift, a, v, dist_eq_norm] using
        hn.1.2.trans (by norm_num [normalRadius, portRadius] : normalRadius < 1/2)
    · simpa [readoutShift] using hn.2.2
  have hd : dist (H (s,x) + readoutShift T w).1 (center a) < portRadius := by
    simpa [readoutShift, a, v, dist_eq_norm] using
      hn.1.2.trans (by norm_num [normalRadius, portRadius] : normalRadius < portRadius)
  change blockIn T 1 v (diskChart (T.sign 1 v) a ⟨H (s,x) + readoutShift T w,hb⟩) ≠ _
  rw [diskChart_in _ _ _ hd]
  apply small_patch_avoids_inner_torus
  rw [realization_symm]
  simpa [patchCoord, portMap, a, readoutShift] using hn.2.2

end Poincare4D.ActualC3RoundingTorusAvoidance
#print axioms Poincare4D.ActualC3RoundingTorusAvoidance.roundingTorusAvoidanceTarget_holds
