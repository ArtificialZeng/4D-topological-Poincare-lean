import A9XLiteralAngles5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockSum)

private theorem inwardTorus_on_block_interior {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    ∃ q : ThreeStageSmoothAtlas.blockInterior (Q.sign 1 a.1),
      (A9A.inwardTorus Q r hr a p).val = blockIn Q 2 1 one_le_two a.1 q.val := by
  obtain ⟨v,hv,h₁,h₂⟩ := inwardTorus_raw_read a r hr p
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  have hf : 0 < ThreeStageMeridian.faceRadius ∧ ThreeStageMeridian.faceRadius < portRadius := by
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  have he : unscaleGenerator v.val ∈ strictStrip := unscaleGenerator_strict v.val
    (h₁.symm ▸ mul_lt_of_lt_one_left hn hr.2) (h₂.symm ▸ hf.2)
    (norm_pos_iff.mp (h₁.symm ▸ mul_pos hr.1 hn)) (norm_pos_iff.mp (h₂.symm ▸ hf.1))
  let x : strictStrip := ⟨_,he⟩
  rw [hv,rawCoreStage_strict a v he]
  exact ⟨ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a))
    ⟨nativeStageCoord a x.val,nativeStageCoord_mem a x⟩,strictStageRead_blockChart a x⟩

private theorem inwardTorus_ne_capDisk {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1)
    (d : FiniteKinkCore.SourceDisk (childCount Q 1 a)) :
    (A9A.inwardTorus Q r hr a p).val ≠ extendedCoreDiskStage Q a d := by
  obtain ⟨q,hq⟩ := inwardTorus_on_block_interior a r hr p
  intro h
  have he : blockIn Q 2 1 one_le_two a.1 q.val = extendedCoreDiskStage Q a d := hq.symm.trans h
  let w := (Q.children 1).symm a
  let c := FiniteKinkCore.coreDisk (Q.sign 2 w) d
  change blockIn Q 2 1 one_le_two a.1 q.val = blockIn Q 2 2 le_rfl w c at he
  have h' := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val he)
  have hd := congrArg (fun b : BlockSum Q => b.1.1) h'
  change (1 : ℕ) = 2 at hd
  exact (by decide : (1 : ℕ) ≠ 2) hd

private theorem inwardTorus_ne_outsideTrack {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) (t u : unitInterval) (ht : t.val < 1) :
    (A9A.inwardTorus Q r hr a p).val ≠ extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorOutsidePhase t),u) := by
  obtain ⟨v,hv,h₁,h₂⟩ := inwardTorus_raw_read a r hr p
  let sign := Q.sign 1 a.1
  let q := (BlockSpineConstruction.localCoordinates (sign a.2)).symm v
  have hq : KinkyPlumbing.closedRealization (sign a.2) (by norm_num : normalRadius ≤ portRadius) q = v.val :=
    congrArg Subtype.val ((BlockSpineConstruction.localCoordinates (sign a.2)).apply_symm_apply v)
  have hg := congrArg (blockIn Q 2 1 one_le_two a.1) (connecting_outsideGenerator Q a t u ht)
  have hg' : extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorOutsidePhase t),u) =
      blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.outsideInclusion sign (generatorOutsideRunPoint a t u)) := by
    trans
    · exact hg
    · rw [CassonDesignRealization.ArbitraryFinite.block_outside,BlockSpineConstruction.homotopy_outsideRun]
      rfl
  intro he
  rw [hv,hg'] at he
  have h' := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 he
  apply ThreeStageSmoothAtlas.cell_ne_lower sign a.2 q _ _ (generatorOutsideRunPoint a t u) h'
  · rw [hq,h₁]
    have h := mul_lt_mul_of_pos_right hr.2 (by norm_num [normalRadius] : 0 < normalRadius)
    norm_num [normalRadius,portRadius] at *
    linarith
  · rw [hq,h₂]
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]

/-- All literal incidences occur on the local generator portion of the
extended cylinder. The depth-two disk and the entire outside return are excluded. -/
theorem literalContact_local_generator {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) (z : Plane)
    (h : actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p) :
    ∃ (w : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a))) (t : unitInterval),
      w.val = z ∧
        (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) w).1 =
          (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t) ∧
        let v := generatorLocalFlowCoords (Q.sign 1 a.1 a.2) t
          (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) w).2
        ‖v.1‖ = r*normalRadius ∧ ‖v.2‖ = ThreeStageMeridian.faceRadius := by
  let hr₀ := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  have h' := (congrArg Subtype.val h).symm
  rcases le_total ‖z‖ (FiniteKinkPorts.outerRadius (childCount Q 1 a)) with hz | hz
  · let d : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨z,mem_closedBall_zero_iff.mpr hz⟩
    have hd : (actualExtendedCore Q a z).val = extendedCoreDiskStage Q a d :=
      corePlaneMapStage_disk hr₀ (extendedCoreDiskStage Q a)
        (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) d
    exact (inwardTorus_ne_capDisk a r hr p d (h'.trans hd)).elim
  · let w : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) := ⟨z,hz⟩
    let q := coreExteriorCoordinates hr₀ w
    have hq : (actualExtendedCore Q a z).val = extendedCoreCylinderStage Q a q :=
      corePlaneMapStage_cylinder hr₀ (extendedCoreDiskStage Q a)
        (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) w
    obtain ⟨t,ht⟩ | ⟨t,ht₀,ht⟩ := generatorAngularCover a q.1
    · refine ⟨w,t,rfl,ht,?_⟩
      let b := Q.sign 1 a.1 a.2
      let v := BlockSpineConstruction.localCoordinates b
        (GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm q.2,generatorLocalPatch b t))
      have hv : v.val = generatorLocalFlowCoords b t q.2 := generatorLocalFlowCoords_read b t q.2
      have htq : (q.1,q.2) = localCylinderPortParam a t q.2 := Prod.ext ht rfl
      have hvq : rawCoreStage a v = extendedCoreCylinderStage Q a q :=
        (rawCoreStage_generator a t q.2 v hv).trans
          (congrArg (extendedCoreCylinderStage Q a) htq.symm)
      obtain ⟨x,hx,h₁,h₂⟩ := inwardTorus_raw_read a r hr p
      have hvx := rawCoreStage_injective a (hvq.trans (hq.symm.trans ((congrArg Subtype.val h).trans hx)))
      exact ⟨hv ▸ hvx.symm ▸ h₁,hv ▸ hvx.symm ▸ h₂⟩
    · have htq : q = ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
          (generatorOutsidePhase t),q.2) := Prod.ext ht rfl
      exact (inwardTorus_ne_outsideTrack a r hr p t q.2 ht₀
        ((h'.trans hq).trans (congrArg (extendedCoreCylinderStage Q a) htq))).elim

end Poincare4D.A9X
