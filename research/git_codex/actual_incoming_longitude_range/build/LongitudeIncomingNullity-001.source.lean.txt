import CorrectedParallelIncomingNullity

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

/-- Positive SDR times are actual depth-zero parent INTERIOR points; time zero
uses the literal original incoming corrected seam, all in the SAME complement. -/
theorem longitudeAt_incoming (T : LevelTree) (v : Vertex T 1) (t : I)
    (ht : (t:ℝ)<1) (θ : loopCircle) :
    (⟨longitudeAt T v t θ,longitudeAt_mem T v t ht θ⟩ : ThreeStageLowSpineComplement T)∈
      explicitIncomingFootprint T v := by
  rcases eq_or_lt_of_le t.property.1 with he | hp
  · have heq : t=0 := Subtype.ext he.symm
    subst heq
    refine Or.inr ⟨(bdry _ (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v))) θ,longitudeNormal),?_,?_⟩
    · change ‖((meridianRadius:ℝ):ℂ)‖<normalRadius
      rw [Complex.norm_real,Real.norm_of_nonneg meridianRadius_pos.le]
      norm_num [meridianRadius,normalRadius]
    · exact longitudeAt_zero T v θ
  · let p := CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
      (fun _ => T.kinkCount 1 v) (kinkOf T v)
      (bdry _ (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v))) θ,longitudeNormal)
    refine Or.inl (Or.inr ⟨FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v)) (t,p),?_,rfl⟩)
    exact (track_props _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)
      (explicitAttach_ne_outerMark _ _ _ _) t).2 hp

theorem originalLongitudeIncomingNullityTarget_holds : originalLongitudeIncomingNullityTarget := by
  intro T hT v s hs0 hs
  have hlt : ∀ t : I,((ascentTime s t : I):ℝ)<1 := fun t => by
    change (1-(t:ℝ))*s<1
    nlinarith [t.property.1,t.property.2,s.property.1]
  let L : C(loopCircle,explicitIncomingFootprint T v) :=
    ⟨fun θ => ⟨⟨longitudeAt T v s θ,longitudeAt_mem T v s hs θ⟩,longitudeAt_incoming T v s hs θ⟩,
      ((continuous_longitudeAt T v _ _ continuous_const continuous_id).subtype_mk _).subtype_mk _⟩
  have hasc : Continuous (fun t : I => ascentTime s t) := by
    unfold ascentTime
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).subtype_mk _
  have h0 : ascentTime s 0=s := Subtype.ext (by change (1-((0:I):ℝ))*s=s;simp)
  have h1 : ascentTime s 1=0 := Subtype.ext (by change (1-((1:I):ℝ))*s=0;simp)
  let A : ContinuousMap.Homotopy L
      (correctedParallelIncoming T v (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)))) := {
    toFun := fun p => ⟨⟨longitudeAt T v (ascentTime s p.1) p.2,longitudeAt_mem T v _ (hlt p.1) p.2⟩,
      longitudeAt_incoming T v _ (hlt p.1) p.2⟩
    continuous_toFun :=
      ((continuous_longitudeAt T v _ _ (hasc.comp continuous_fst) continuous_snd).subtype_mk _).subtype_mk _
    map_zero_left := fun θ => by
      apply Subtype.ext
      apply Subtype.ext
      change longitudeAt T v (ascentTime s 0) θ=longitudeAt T v s θ
      rw [h0]
    map_one_left := fun θ => by
      apply Subtype.ext
      apply Subtype.ext
      change longitudeAt T v (ascentTime s 1) θ=incomingVal T v (correctedParallelIncoming T v _ θ)
      rw [h1,longitudeAt_zero,correctedParallelIncoming_value] }
  obtain ⟨x,⟨F⟩⟩ := correctedParallelIncoming_null T hT v (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)))
  let H := A.trans F
  exact ⟨H.toContinuousMap,fun θ => congrArg (incomingVal T v) (H.apply_zero θ),
    fun θ => (H.apply_one θ).trans (H.apply_one 0).symm⟩

end Poincare4D.ActualIncomingLongitudeRange
