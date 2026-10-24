import JunctionEndpointCoords
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inr t₁)

/-- Exact endpoint ray in the original quotient, including t=0 and both signs.
The original attaching map is evaluated at the closed outside-arc endpoint;
the actual SDR is the outside normal contraction. -/
theorem endpoint_readout (T : LevelTree) (w : Vertex T 2) (j : Bool)
    (t : I) (ht : (t : ℝ) ≤ t₁)
    (hm : endpointCoord j t ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j)) :
    fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨endpointCoord j t,hm⟩ =
      truncC3Map T w (Sum.inr ⟨(t,
        (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((jTau j : ℝ) : loopCircle)),ht⟩) := by
  let q0 := endpointCoord j 0
  have hτ : (q0+jLift j).1.re ∈ Icc (1/2 : ℝ) 1 := by
    cases j <;> norm_num [q0, endpointCoord, jLift, jTau]
  obtain ⟨o,hatt,hpc⟩ := outsideArcFormula_holds (T.kinkCount 1 (T.children 1 w).1)
    (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2
    (q0+jLift j).1.re hτ GlobalPlumbingCore.normalZero
  rw [loop_lift] at hatt
  dsimp only [q0, endpointCoord] at hatt
  have hpc' : ((o.1 : ℂ),(o.2 : ℂ)) =
      parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (q0+jLift j) := by
    rw [hpc]
    have hz : (GlobalPlumbingCore.normalZero : ℂ) = 0 := rfl
    rw [hz, smul_zero]
    congr 1
    apply Prod.ext
    · cases j <;> apply Complex.ext <;> simp [q0, endpointCoord, jLift]
    · simp [q0, endpointCoord, jLift]
  have hp1 := congrArg Prod.fst hpc'
  have hp2 := congrArg Prod.snd hpc'
  dsimp only [Prod.fst, Prod.snd] at hp1 hp2
  have hneg : (endpointCoord j (t : ℝ)).1.im ≤ 0 := by
    change -((t : ℝ))/8 ≤ 0
    linarith [t.2.1]
  apply Subtype.ext
  apply Subtype.ext
  change jChart T w j ⟨endpointCoord j t,hm⟩ = fVal T (T.children 1 w).1 (truncC3Map T w _)
  rw [truncC3Map_inr, jChart_parent T w j _ hneg]
  rw [cdisk_out _ _ _ (endpoint_port_radius T w j t hm).ge]
  unfold ActualThirdCoreTrack.thirdCoreTrack
  dsimp only [Subtype.coe_mk, Prod.fst, Prod.snd]
  rw [hatt, FiniteKinkRetraction.homotopyFun_outside]
  apply congrArg (blockIn T 1 (T.children 1 w).1)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1))
  apply Prod.ext
  · apply Subtype.ext
    change (jDisk (jNeg T w) (FiniteKinkPorts.center (jLab T w j))
      (jPolarC (jNeg T w) j (endpointCoord j t))).1 = (o.1 : ℂ)
    rw [endpoint_out, jDisk_jOut (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j, hp1]
    rfl
  · apply Subtype.ext
    change (jDisk (jNeg T w) (FiniteKinkPorts.center (jLab T w j))
      (jPolarC (jNeg T w) j (endpointCoord j t))).2 = (1-(t : ℝ)) • (o.2 : ℂ)
    rw [endpoint_out, jDisk_jOut (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j, hp2]
    simp only [parentCoord, endpointCoord, q0, Prod.fst_add, Prod.snd_add, Complex.add_re,
      Complex.add_im, add_zero]
    rw [smul_smul]
    congr 1
    have hl : (jLift j).1.im = 0 := by cases j <;> simp [jLift]
    rw [hl]
    norm_num [normalRadius]
    ring

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.endpoint_readout
