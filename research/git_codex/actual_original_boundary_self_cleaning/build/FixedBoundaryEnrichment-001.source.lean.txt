import FixedBoundaryCapData

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing

/-- Actual boundary cleanliness supplies BOTH interior witnesses of every
distinct unit-disk self-pair. No source-interiority input is added. -/
theorem boundary_clean_pair_interior {X : Type} (f : ℂ → X)
    (hClean : BoundarySelfClean f) (x y : ℂ)
    (hx : x∈closedBall (0:ℂ) 1) (hy : y∈closedBall (0:ℂ) 1)
    (hxy : x≠y) (heq : f x=f y) :
    x∈interior (closedBall (0:ℂ) 1) ∧ y∈interior (closedBall (0:ℂ) 1) := by
  have hxN : ‖x‖<1 := by
    by_contra hn
    have he : ‖x‖=1 := le_antisymm (mem_closedBall_zero_iff.mp hx) (not_lt.mp hn)
    exact hxy (hClean x (mem_sphere_zero_iff_norm.mpr he) y hy heq)
  have hyN : ‖y‖<1 := by
    by_contra hn
    have he : ‖y‖=1 := le_antisymm (mem_closedBall_zero_iff.mp hy) (not_lt.mp hn)
    exact hxy (hClean y (mem_sphere_zero_iff_norm.mpr he) x hx heq.symm).symm
  rw [interior_closedBall _ (by norm_num)]
  exact ⟨mem_ball_zero_iff.mpr hxN,mem_ball_zero_iff.mpr hyN⟩

/-- Fixed-witness enrichment keeps the boundary property tied to THIS cap.
Every generic success premise is supplied, and all final models use THIS cap. -/
theorem enrich_fixed_boundary_cap
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g d0 cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ g → FixedCapBase T hT w g d0 cap a →
    BoundarySelfClean cap → FixedBoundaryCap T hT w g d0 cap a := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hg hBase hClean
  have hShape := hBase
  rcases hShape with ⟨ha,_haR,_ha1,_hd0,_hr0,hcap,_hRank,hInt,hcapT,hcapN,
    _hSelf,_hInv,_hDouble,_hRel,_hMark,_hColl,_hUnit,hAvoid,_hBand,hBoundary,
    _hHits,hPairs,_hPlane,hCompl,_hSphere,hNoLeft,_hDoubleAvoid,hNoRight⟩
  let S := closedBall (0:ℂ) 1
  let K : Set ℂ := OriginalExpandedDisk T w
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  have hIso : ∀ x∈S, ∀ y∈K, ∀ heq : cap x=g y,
      Nonempty (IsolatedMixedPlumbing cap g S K x y (cap x)) := by
    intro x hx y hy heq
    obtain ⟨hUniqueLeft,hUniqueRight⟩ := mixed_source_unique cap g S K
      hNoLeft hNoRight x y hx hy heq
    obtain ⟨hxInt,hyInt⟩ := mixed_source_interiors cap g R a ha
      (fun z hz y hy => hAvoid z hz ⟨y,hy⟩) hBoundary x y hx hy heq
    have hNative := nativeComplementaryDifferenceTarget_holds
      (ieSet T (T.children 1 w).1) cap g x y heq.symm (hCompl x hx y hy heq.symm)
    exact isolatedMixedPlumbingTarget_holds (ieSet T (T.children 1 w).1)
      cap g hcap hg S K (isCompact_closedBall _ _) (isCompact_closedBall _ _)
      x y (cap x) rfl heq.symm hxInt hyInt (hInt x) hNative hUniqueLeft hUniqueRight
  have hInjective := mixed_source_pair_image_injective cap g S K hNoLeft hNoRight
  obtain ⟨Q⟩ := finiteMixedPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap g hcap hg S K hPairs hInjective
    (fun p => hIso p.val.1 p.property.1 p.val.2 p.property.2.1 p.property.2.2)
  have hRec := finiteMixedPairRecognitionTarget_holds (ieSet T (T.children 1 w).1)
    cap g S K Q
  have hSelf := interiorSelfPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap hcap S (isCompact_closedBall _ _) (fun z _ => hInt z) hcapT hcapN
  have hFull : FullSelfPlumbingOn cap S := by
    intro x hx y hy hxy heq
    obtain ⟨hxInt,hyInt⟩ := boundary_clean_pair_interior cap hClean x y hx hy hxy heq
    exact hSelf x hxInt y hyInt hxy heq
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g S K,
      (∀ p : MixedPairs cap g S K, Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap S ∧ BoundarySelfClean cap ∧ FullSelfPlumbingOn cap S :=
    ⟨Q,hRec,hSelf,hClean,hFull⟩
  dsimp only [FixedBoundaryCap]
  dsimp only [FixedCapBase] at hBase
  tauto

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.enrich_fixed_boundary_cap
