import NativeWhitneyPipingSphereSafeWindowTarget
import NativeWhitneyPipingSphereArcCore
import NativeWhitneyPipingWholeArcTubeCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow
open ActualNativeWhitneyPipingSphereArc (nativeWhitneyPipingSphereArcTarget_holds)
open ActualNativeWhitneyPipingWholeArcTube (nativeWhitneyPipingWholeArcTubeTarget_holds)
open ManifoldArcRealization (arcSplit arcSplit_axis manifoldAmbientWindow)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

private theorem cap_obstacles_avoid_of_unique_fiber {X : Type} (g : ℂ → X) (R : ℝ)
    (y : ℂ) (hy : y ∈ ball (0 : ℂ) R)
    (hUnique : ∀ z ∈ closedBall (0 : ℂ) R, g z = g y → z = y) :
    g y ∉ g '' sphere (0 : ℂ) R ∪ doublePointImages g (closedBall (0 : ℂ) R) := by
  rintro (hRim | hDouble)
  · obtain ⟨z,hz,he⟩ := hRim
    have hySphere : y ∈ sphere (0 : ℂ) R := hUnique z (sphere_subset_closedBall hz) he ▸ hz
    exact (ne_of_lt (mem_ball.mp hy)) (mem_sphere.mp hySphere)
  · obtain ⟨z,⟨⟨a,b⟩,hab,rfl⟩,he⟩ := hDouble
    have ha := hUnique a hab.1 he
    have hb := hUnique b hab.2.1 (hab.2.2.2.symm.trans he)
    exact hab.2.2.1 (ha.trans hb.symm)

/-- The original selected arc, both full cap fibers and the entire safe open
window are obtained from the same final lens and the original cell family. -/
theorem nativeWhitneyPipingSphereSafeAmbientWindowTarget_holds :
    nativeWhitneyPipingSphereSafeAmbientWindowTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O hS hg hDouble hDelta hDeltaFiber d cap hits
    hSupport hOff hSmooth hRank hClean hSelf hHits hInterior hUnique hNoTriple x s h V P Q
    hFinite hPairwise hQDisj hβQ hβPre p y t₀ hPair ht₀ hSphereFeet
  obtain ⟨hy,hyFiber,hpFiber⟩ := hUnique p hPair.1 y hPair.2.1 hPair.2.2
  have hpSphere : β p ∉ range S := by
    intro hs
    exact disjoint_left.mp hNoTriple ⟨p,hPair.1,rfl⟩
      ⟨hs,⟨y,hPair.2.1,hPair.2.2.symm⟩⟩
  obtain ⟨γ,hArc,P',hTraceCompact,hShrink,hPairwise',hQCompact,hQSub,hQTrace,hSphereTrace⟩ :=
    nativeWhitneyPipingSphereArcTarget_holds X ι S g R E i j D C β O hSupport hOff
      hSmooth hRank hClean hSelf hHits s h V P hFinite hPairwise hQDisj hβQ hβPre
      p y t₀ hPair hpFiber ht₀ hSphereFeet hpSphere
  have hArcFields := hArc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEmbedding,_,hStart,hEnd,_,hCapImage,_⟩ := hArcFields
  have hTime : t₀ ∈ Icc (0 : ℝ) 1 := by
    rcases ht₀ with ⟨hl,hu⟩
    unfold ActualNativeWhitneyOriginalPairCollarJets.originalJetLower at hl
    unfold ActualNativeWhitneyOriginalPairCollarJets.originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  have hyEnd := hDelta t₀ hTime
  have hyEndFiber := hDeltaFiber t₀ hTime
  have hFeetDistinct : y ≠ D.Δ t₀ := by
    intro he
    let a : Icc (0 : ℝ) 1 := ⟨0,by norm_num⟩
    let b : Icc (0 : ℝ) 1 := ⟨1,by norm_num⟩
    have hab : a = b := hEmbedding.injective (by
      change β (γ 0) = β (γ 1)
      rw [hStart,hEnd,he])
    exact zero_ne_one (congrArg Subtype.val hab)
  let trace := (β ∘ γ) '' Icc (0 : ℝ) 1
  let Q' := ⋃ a, mixedCell (P' a).plumbing
  let obstacles := g '' sphere (0 : ℂ) R ∪ doublePointImages g (closedBall (0 : ℂ) R)
  let Qsafe := Q' ∪ obstacles ∪ range S
  have hQsafe : IsCompact Qsafe :=
    (hQCompact.union (((isCompact_sphere (0 : ℂ) R).image hg.continuous).union
      hDouble.isCompact)).union (isCompact_range hS.continuous)
  have hObstacles : Disjoint obstacles trace := by
    refine disjoint_left.mpr ?_
    intro z hz ht
    have hMeet : z ∈ trace ∩ cap := by
      refine ⟨ht,?_⟩
      rcases hz with hr | hd
      · obtain ⟨w,hw,he⟩ := hr
        exact ⟨w,sphere_subset_closedBall hw,he⟩
      · obtain ⟨w,⟨q,hq,rfl⟩,he⟩ := hd
        exact ⟨q.1,hq.1,he⟩
    change z ∈ ((β ∘ γ) '' Icc (0 : ℝ) 1) ∩ (g '' closedBall (0 : ℂ) R) at hMeet
    rw [hCapImage] at hMeet
    simp only [mem_insert_iff,mem_singleton_iff] at hMeet
    rcases hMeet with he | he
    · exact cap_obstacles_avoid_of_unique_fiber g R y hy hyFiber (he ▸ hz)
    · exact cap_obstacles_avoid_of_unique_fiber g R (D.Δ t₀) hyEnd hyEndFiber (he ▸ hz)
  have hQsafeTrace : Disjoint Qsafe trace :=
    (hQTrace.union_left hObstacles).union_left hSphereTrace.symm
  obtain ⟨T,r,hTube⟩ := nativeWhitneyPipingWholeArcTubeTarget_holds
    X ι S g R E i j D β p y t₀ (range x) γ hArc hInterior Qsafe hQsafe hQsafeTrace
  have hTubeFields := hTube
  obtain ⟨hr,hTaxis,hTgerm,hTsource,_,_,_⟩ := hTubeFields
  let A₀ := arcSplit.toPartialDiffeomorph.trans T
  let A := manifoldAmbientWindow A₀ Qsafeᶜ hQsafe.isClosed.isOpen_compl
  have hAxis (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A (axis t) = β (γ t) := by
    change T (arcSplit (axis t)) = β (γ t)
    rw [arcSplit_axis]
    exact hTaxis t ht
  have hSource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : axis t ∈ A.source := by
    refine ⟨⟨mem_univ _,?_⟩,?_⟩
    · change arcSplit (axis t) ∈ T.source
      rw [arcSplit_axis]
      let q : ClosedArcTubeDomain r := ⟨⟨t,ht⟩,⟨0,mem_closedBall_self hr.le⟩⟩
      exact hTsource q
    · change A (axis t) ∈ Qsafeᶜ
      rw [hAxis t ht]
      exact fun hz => disjoint_left.mp hQsafeTrace hz ⟨t,ht,rfl⟩
  refine ⟨γ,hArc,P',hTraceCompact,hShrink,hPairwise',hQCompact,hQSub,hQTrace,hSphereTrace,
    hy,hyEnd,hFeetDistinct,hyFiber,hyEndFiber,hQsafe,hQsafeTrace,T,r,hTube,A,rfl,rfl,rfl,rfl,
    inter_subset_right,?_,?_⟩
  · intro t ht
    have hSource' := hSource t ht
    have hAxis' := hAxis t ht
    refine ⟨hSource',hAxis',?_,?_⟩
    · rw [← hAxis']
      exact A.map_source hSource'
    · rw [← hAxis']
      exact A.left_inv hSource'
  · intro t ht
    filter_upwards [hTgerm t ht] with u hu
    change T (arcSplit (axis u)) = β (γ u)
    rw [arcSplit_axis]
    exact hu

end Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow

#print axioms Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow.nativeWhitneyPipingSphereSafeAmbientWindowTarget_holds
