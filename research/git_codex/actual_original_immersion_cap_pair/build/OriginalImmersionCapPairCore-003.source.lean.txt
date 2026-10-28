import OriginalImmersionCapPairTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalImmersionCapPair
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt t₁)
open ActualOriginalC3TransverseAssembly ActualPhaseLiftCompression ActualThirdCoreTrack

/-- The second perturbation retains the first perturbation's whole-boundary
avoidance as a compact-open constraint. Its finite-hit output is NEW, not an
assertion that the first cap's old ledger survived. -/
theorem originalCapReadyTarget_holds : originalCapReadyTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro g hg hgRank hgInt hgInc
  obtain ⟨d0, d, ε, hε, hεR, hd0, hr0, hd, hr, hi, hcol, hrel, ht, hn,
    _hpairs, _hinvolution, _himages, hcollarinj, hunit, havoid⟩ :=
    ActualImmersedOpposingCapPreparation.immersedGenericCapAvoidanceTarget_holds
      T hT w g hg hgRank hgInt hgInc
  obtain ⟨b, hb, hbε, hb1, d1, hd1, hr1, hi1, ht1, hn1, hrel1, heq1, _hband1, hboundary1⟩ :=
    ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapTarget_holds
      T hT w g d hg hd hr (fun z _ => hi z) ht hn ε hε havoid
  let K : Set ℂ := OriginalExpandedDisk T w
  let f : OriginalExpandedDisk T w → ieSet T v := fun y => g (y:ℂ)
  have hf : Continuous f := hg.continuous.comp continuous_subtype_val
  have hcover : range f ⊆ ⋃ _ : Unit, g '' K := by
    rintro _ ⟨y, rfl⟩
    exact mem_iUnion.mpr ⟨(), (y:ℂ), y.property, rfl⟩
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let O : Set (ieSet T v) := (g '' sphere (0:ℂ) R)ᶜ
  have hO : IsOpen O := ((isCompact_sphere (0:ℂ) R).image hg.continuous).isClosed.isOpen_compl
  have hd1O : MapsTo d1 (closedBall (0:ℂ) 1) O := by
    intro z hz hmem
    exact Set.disjoint_left.mp hboundary1 (mem_image_of_mem d1 hz) hmem
  obtain ⟨a, ha, hab, ha1, cap, hcap, hcapRank, hcapIntS, hcapT, hcapN,
    hrel2, heq2, hband, hfinite, hcontrol⟩ :=
    ActualCrossFiniteOpenControls.collaredFiniteHitsFiniteOpenControlsTarget_holds
      (ieSet T v) (OriginalExpandedDisk T w) f hf Unit (fun _ => g) (fun _ => K)
      (fun _ => hg) (fun _ => isCompact_closedBall _ _) hcover
      d1 hd1 hr1 hi1 ht1 hn1 (b/2) (half_pos hb) (fun z hz => (heq1 z hz).2)
      Unit (fun _ => closedBall (0:ℂ) 1) (fun _ => O)
      (fun _ => isCompact_closedBall _ _) (fun _ => hO) (fun _ => hd1O)
  have haε : a < ε := hab.trans (by linarith)
  have haR : a < TorusNeighborhood.collarWidth/2 := haε.trans hεR
  have hcapInt (z : ℂ) : JFour.IsInteriorPoint (cap z) :=
    lIsInteriorPoint (ieFamily T v) (cap z)
  have heqd (z : ℂ) (hz : |‖z‖-1|<a/2) : cap z = d z :=
    (heq2 z hz).trans (heq1 z (hz.trans (by linarith))).1
  have hmark (z : ℂ) (hz : |‖z‖-1|<a/2) :
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(betaPt (T.sign 1 v j):ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(betaPt (T.sign 1 v j):ℂ)) := by
    have hzε : |‖z‖-1|<ε := hz.trans (by linarith)
    exact ⟨(hcol z hzε).1, (heqd z hz).trans (hcol z hzε).2⟩
  have hrel0 : RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) := by
    apply relativeReplacement_mono
      (relativeReplacement_trans hd0.continuous
        (relativeReplacement_trans hd0.continuous hrel hrel1) hrel2)
    exact union_subset
      (union_subset (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith)))
      (Subset.refl _)
  have hcapInj : InjOn cap (compactSourceCollar (a/4)) := by
    intro x hx y hy hxy
    have hx' : |‖x‖-1|<a/2 := hx.trans_lt (by linarith)
    have hy' : |‖y‖-1|<a/2 := hy.trans_lt (by linarith)
    have hxε : x∈compactSourceCollar (ε/2) := by
      change |‖x‖-1|≤ε/2
      exact hx.trans (by linarith)
    have hyε : y∈compactSourceCollar (ε/2) := by
      change |‖y‖-1|≤ε/2
      exact hy.trans (by linarith)
    exact hcollarinj hxε hyε ((heqd x hx').symm.trans (hxy.trans (heqd y hy')))
  have hcapUnit (z : Circle) : fVal T v (cap (z:ℂ))=
      TorusNeighborhood.innerTorPoint T v j (z,betaPt (T.sign 1 v j)) := by
    rw [heqd (z:ℂ) (by simpa only [Circle.norm_coe, sub_self, abs_zero] using half_pos ha)]
    exact hunit z
  have hcapAvoid (z : ℂ) (hz : |‖z‖-1|<a/2) : ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ) := by
    rw [heqd z hz]
    exact havoid z (hz.trans (by linarith))
  have hboundary : Disjoint (cap '' closedBall (0:ℂ) 1) (g '' sphere (0:ℂ) R) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    exact hcontrol () hz hx
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hrange : range f = g '' K := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨(y:ℂ),y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩
  have hfinite' : {z : ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' K}.Finite := by
    simpa only [hrange] using hfinite
  have hpairs := (ActualImmersedCrossPairFiniteness.compactImmersedCrossPairsTarget_holds
    (ieSet T v) g hg K hKcompact hgRank (fun z _ => hgInt z)).2
      ℂ cap (closedBall (0:ℂ) 1) hfinite'
  obtain ⟨_hlocal,hself,hpairInv,hdouble⟩ := finiteTransverseSelfPairsTarget_holds
    (ieSet T v) cap hcap (closedBall (0:ℂ) 1) (isCompact_closedBall _ _)
    hcapRank hcapIntS hcapT
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,hcapT,hcapN,hself,
    hpairInv,hdouble,hrel0,hmark,hcapInj,hcapUnit,hcapAvoid,hband,hboundary,hfinite',hpairs⟩

end Poincare4D.ActualOriginalImmersionCapPair
#print axioms Poincare4D.ActualOriginalImmersionCapPair.originalCapReadyTarget_holds
