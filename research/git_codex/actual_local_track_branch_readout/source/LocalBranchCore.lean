import LocalBranchTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualLocalTrackBranchReadout
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
open FiniteKinkPorts (Label center)
open ManifoldRelativeImmersion (IPlane ICoord JFour)
open ActualC3CornerFormula (cornerRadii norm_real_smul_circle)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

theorem branchPhysical_smooth (s b:Bool) : ContDiff ℝ ∞ (branchPhysical s b) := by
  have ha : ContDiff ℝ ∞ (fun x:ℝ × ℝ => (1-x.1)/8) :=
    (contDiff_const.sub contDiff_fst).div_const _
  have hb : ContDiff ℝ ∞ (fun x:ℝ × ℝ => (1-x.1)/8+(1+x.1)*(x.2-1/8)) :=
    ha.add ((contDiff_const.add contDiff_fst).mul (contDiff_snd.sub contDiff_const))
  have hc : ContDiff ℝ ∞ (fun x:ℝ × ℝ => (1-x.1)/8+(1+x.1)*(1/8-x.2)) :=
    ha.add ((contDiff_const.add contDiff_fst).mul (contDiff_const.sub contDiff_snd))
  cases b
  · cases s
    · exact (hc.smul contDiff_const).prodMk (ha.smul contDiff_const)
    · exact ActualC3NegativePieceCover.negLeft_contDiff
  · exact (ha.smul contDiff_const).prodMk (hb.smul contDiff_const)

theorem positive_branch (b:Bool) (x:ℝ × ℝ) (hr:branchSide b x.2) :
    ((cornerRadii x).1 • ((crossingAngles false).1:ℂ),
      (cornerRadii x).2 • ((crossingAngles false).2:ℂ))=branchPhysical false b x := by
  cases b
  · change x.2≤1/8 at hr
    simp only [cornerRadii,branchPhysical,Bool.false_eq_true,↓reduceIte,
      max_eq_left (by linarith : 0≤1/8-x.2),max_eq_right (by linarith : x.2-1/8≤0),mul_zero,add_zero]
  · change 1/8≤x.2 at hr
    simp only [cornerRadii,branchPhysical,↓reduceIte,
      max_eq_right (by linarith : 1/8-x.2≤0),max_eq_left (by linarith : 0≤x.2-1/8),mul_zero,add_zero]

theorem negative_branch (b:Bool) (x:ℝ × ℝ) (hr:branchSide b x.2) :
    ActualC3NegativeNativeReadout.negativePhysical x=branchPhysical true b x := by
  cases b
  · exact ActualC3NegativePieceCover.physical_eq_left x hr
  · have h:=ActualC3NegativePieceCover.physical_eq_right x hr
    simpa only [branchPhysical,↓reduceIte,ActualC3NegativePieceCover.negRight,
      crossingAngles,ThreeStageMeridian.facePuncture] using h

/-- Actual original realization, including both closed sides at the corner. -/
theorem branch_realization (T:LevelTree) (w:Vertex T 2) (b:Bool) (t:I) (r:ℝ)
    (hr0:0<r) (hr1:r<1/4) (hr:branchSide b r) :
    ∃ p:GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r)=
          blockIn T 1 (T.children 1 w).1
            (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
        (by norm_num : normalRadius≤portRadius) p =
          branchPhysical (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) b ((t:ℝ),r) := by
  by_cases hs:T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false
  · obtain ⟨p,hp,he⟩:=ActualC3CornerFormula.cornerFormulaTarget_holds T w hs t r hr0 hr1
    refine ⟨p,hp,he.trans ?_⟩
    rw [hs]
    exact positive_branch b ((t:ℝ),r) hr
  · have hs' : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=true := Bool.eq_true_of_not_eq_false hs
    obtain ⟨p,hp,he⟩:=ActualC3NegativeCornerFormula.negativeCornerTarget_holds T w hs' t r hr0 hr1
    refine ⟨p,hp,he.trans ?_⟩
    rw [hs']
    exact negative_branch b ((t:ℝ),r) hr

/-- The actual small normal coordinate is rho in the appropriate LEFT/RIGHT port. -/
theorem branch_port_normal (T:LevelTree) (w:Vertex T 2) (b:Bool) (x:ℝ × ℝ) (ht:x.1<1) :
    ‖(branchCoord T w b x).2‖=(1-x.1)/8 := by
  let s:=T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  have hp : 0≤(1-x.1)/8 := by linarith
  cases b
  · change ‖(branchPhysical s false x).2+0‖=_
    rw [add_zero]
    cases hs:s
    · exact norm_real_smul_circle _ _ hp
    · exact norm_real_smul_circle _ _ hp
  · change ‖KinkyPlumbing.planeTwist s (branchPhysical s true x).1+0‖=_
    rw [add_zero,norm_planeTwist]
    exact norm_real_smul_circle _ _ hp

/-- Literal readout in the original parent chart, with actual membership proved. -/
theorem branch_block_readout (T:LevelTree) (w:Vertex T 2) (b:Bool) (t:I) (r:ℝ)
    (ht0:0<(t:ℝ)) (ht1:(t:ℝ)<1) (hr0:0<r) (hr1:r<1/4) (hr:branchSide b r) :
    ∃ hq:branchCoord T w b ((t:ℝ),r)∈blockSrc (some ((T.children 1 w).2,b)),
      gMap T (T.children 1 w).1 (some ((T.children 1 w).2,b)) ⟨_,hq⟩=
        thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
          (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) := by
  let v:=(T.children 1 w).1
  let a:Label (T.kinkCount 1 v):=((T.children 1 w).2,b)
  obtain ⟨p,htr,hre⟩:=branch_realization T w b t r hr0 hr1 hr
  have he : diskPoint (T.sign 1 v) a p=branchCoord T w b ((t:ℝ),r) := by
    unfold diskPoint
    change portMap (T.sign 1 v) a
      (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius≤portRadius) p)+
        (center a,0)=_
    rw [hre]
    rfl
  have hq : branchCoord T w b ((t:ℝ),r)∈blockSrc (some a) := by
    refine ⟨?_,?_⟩
    · rw [←he]
      exact (diskPoint_dist (T.sign 1 v) a p).trans_lt (by norm_num [portRadius])
    · rw [branch_port_normal T w b ((t:ℝ),r) ht1]
      norm_num [normalRadius]
      linarith
  refine ⟨hq,?_⟩
  change blockIn T 1 v (diskChart (T.sign 1 v) a ⟨_,hq⟩)=_
  have key : ∀ q:diskSource a, (q:Ambient)=diskPoint (T.sign 1 v) a p →
      diskChart (T.sign 1 v) a q=FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 p := by
    rintro ⟨q,hq'⟩ eq
    change q = diskPoint (T.sign 1 v) a p at eq
    subst q
    exact diskChart_diskPoint (T.sign 1 v) a p hq'
  rw [key ⟨_,hq⟩ he.symm,htr]

/-- Actual original track is off the old spine for every strictly positive time. -/
theorem branch_mem_wSrc (T:LevelTree) (w:Vertex T 2) (b:Bool) (t:I) (r:ℝ)
    (ht0:0<(t:ℝ)) (ht1:(t:ℝ)<1) (hr0:0<r) (hr1:r<1/4) (hr:branchSide b r) :
    branchCoord T w b ((t:ℝ),r)∈wSrc T (T.children 1 w).1 (some ((T.children 1 w).2,b)) := by
  obtain ⟨hq,he⟩:=branch_block_readout T w b t r ht0 ht1 hr0 hr1 hr
  refine ⟨⟨_,hq⟩,?_,rfl⟩
  change gMap T (T.children 1 w).1 (some ((T.children 1 w).2,b)) ⟨_,hq⟩∉ThreeStageMeridian.lowSpine T
  rw [he]
  exact (ActualTruncatedThirdCoreIncidence.track_mem T w t _ ht1).2

/-- One original chart per port; its nonemptiness witness does not vary with the query. -/
def branchIndex (T:LevelTree) (w:Vertex T 2) (b:Bool) : FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl
    ⟨some ((T.children 1 w).2,b),⟨_,branch_mem_wSrc T w b ⟨1/2,by norm_num,by norm_num⟩ (1/8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by cases b <;> norm_num [branchSide])⟩⟩)))

theorem localBranchReadoutTarget_holds : localBranchReadoutTarget := by
  refine ⟨branchPhysical_smooth,?_⟩
  intro T w
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  refine ⟨branchIndex T w,?_⟩
  intro b t r ht0 ht1 hr0 hr1 hr
  refine ⟨branch_mem_wSrc T w b t r ht0 ht1 hr0 hr1 hr,?_⟩
  obtain ⟨hq,he⟩:=branch_block_readout T w b t r ht0 ht1 hr0 hr1 hr
  exact he
end Poincare4D.ActualLocalTrackBranchReadout
#print axioms Poincare4D.ActualLocalTrackBranchReadout.localBranchReadoutTarget_holds
