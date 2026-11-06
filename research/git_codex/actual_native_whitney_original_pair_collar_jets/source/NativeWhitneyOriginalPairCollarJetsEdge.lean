import NativeWhitneyOriginalPairCollarJetsLiteral
import NativeWhitneyOriginalPairCollarEdge
import NativeWhitneyCompleteEdgeJetCore
import NativeWhitneyCornerEdgeEqOnCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneySmoothInwardGerm
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneyOriginalEdgeCornerRead (nativeWhitneyOriginalEdgeCornerReadTarget_holds)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyCompleteEdgeStrip
open ActualNativeWhitneyCornerEdgeEqOn
open ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgeStrip nativeEdgePatch)
open WholeWhitneyCollar (Plane)

open ActualNativeWhitneyOriginalPairCollar (originalPairEdgeBand_subset)
open ActualNativeWhitneyCompleteEdgeJet (nativeWhitneyCompleteEdgeJetTarget_holds)

theorem OriginalPairEdgeJetRead.mono_width {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞} {sheet : Set X}
    {diskSide : Bool} {H₀ H₁ P : Plane → X} {γ ν : ℝ → ℂ} {η δ r : ℝ}
    (h : OriginalPairEdgeJetRead Φ sheet diskSide H₀ H₁ P γ ν η r)
    (hδ : δ ≤ r) : OriginalPairEdgeJetRead Φ sheet diskSide H₀ H₁ P γ ν η δ :=
  ⟨h.normal_smooth, h.normal_ne_zero, h.left_germ, h.right_germ,
    fun p hp => h.target_and_sheet p (originalPairEdgeBand_subset le_rfl le_rfl hδ hp),
    h.axis_and_jet,
    h.left_pure.mono (originalPairEdgeBand_subset le_rfl le_rfl hδ),
    h.right_pure.mono (originalPairEdgeBand_subset le_rfl le_rfl hδ)⟩

private theorem ball_center_sub {a w l u : ℝ} (hl : l ≤ a-w) (hu : a+w ≤ u) :
    ball a w ⊆ Ioo l u := by
  intro t ht
  rw [mem_ball,Real.dist_eq,abs_lt] at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem time_ball {ε t : ℝ} (ht : t ∈ Ioo (-ε) ε) : t ∈ ball (0 : ℝ) ε := by
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ht

/-- Assemble a single original edge from its actual selected middle chart and
the two literal original corners, then derive both physical corner overlaps. -/
theorem nativeWhitneyOriginalPairEdgeJetTarget_holds :
    nativeWhitneyOriginalPairEdgeJetTarget := by
  intro X _ _ _ _ S g R Γ Δ G₀ G₁ diskSide η hη hηmax hη₀ hη₁
    Φ W U ρ l u d γ sheet A hChart hl hu H₀ H₁
  let a := 4*η
  let b := 1-4*η
  let w := η/2
  let s := η/2
  let t := 1-η/2
  let L := nativeCornerEdgeRead H₀ false diskSide
  let R' := nativeCornerEdgeRead H₁ true diskSide
  have hw : 0 < w := half_pos hη
  have hsa : s < a-w := by dsimp [s,a,w]; linarith
  have hab : a+2*w < b-2*w := by dsimp [a,b,w]; linarith
  have hbt : b+w < t := by dsimp [b,w,t]; linarith
  have hla : l < a-w := by dsimp [a,w]; linarith
  have hbu : b+w < u := by dsimp [b,w]; linarith
  have htrim₀ (v : ℝ) (hv : v ∈ Icc (a-w) (a+w)) :
      seamTime false v ∈ Ioo (0 : ℝ) G₀.radius := by
    change 0 < v ∧ v < G₀.radius
    have hLo := hv.1
    have hHi := hv.2
    dsimp [a,w] at hLo hHi
    exact ⟨by linarith,by linarith⟩
  have htrim₁ (v : ℝ) (hv : v ∈ Icc (b-w) (b+w)) :
      seamTime true v ∈ Ioo (0 : ℝ) G₁.radius := by
    change 0 < 1-v ∧ 1-v < G₁.radius
    have hLo := hv.1
    have hHi := hv.2
    dsimp [b,w] at hLo hHi
    exact ⟨by linarith,by linarith⟩
  have htrimL (v : ℝ) (hv : v ∈ Icc s a) :
      seamTime false v ∈ Ioo (0 : ℝ) G₀.radius := by
    change 0 < v ∧ v < G₀.radius
    have hLo := hv.1
    have hHi := hv.2
    dsimp [s,a] at hLo hHi
    exact ⟨by linarith,by linarith⟩
  have htrimR (v : ℝ) (hv : v ∈ Icc b t) :
      seamTime true v ∈ Ioo (0 : ℝ) G₁.radius := by
    change 0 < 1-v ∧ 1-v < G₁.radius
    have hLo := hv.1
    have hHi := hv.2
    dsimp [b,t] at hLo hHi
    exact ⟨by linarith,by linarith⟩
  obtain ⟨l₀,u₀,r₀,hl₀,hu₀,hr₀,_,hC₀,hN₀,hRead₀,hAxis₀⟩ :=
    nativeWhitneyOriginalEdgeCornerReadTarget_holds X S g R Γ Δ false diskSide
      G₀.chart G₀.radius G₀.radius_pos G₀.radius_small G₀.axes G₀.edges G₀.smooth G₀.read
      (G₀.axis_rank 0 (mem_ball_self G₀.radius_pos)).1
      (G₀.axis_rank 0 (mem_ball_self G₀.radius_pos)).2
      Φ W U ρ l u (a-w) (a+w) d γ hChart hla
      (by linarith) (by linarith) htrim₀
  obtain ⟨l₁,u₁,r₁,hl₁,hu₁,hr₁,_,hC₁,hN₁,hRead₁,hAxis₁⟩ :=
    nativeWhitneyOriginalEdgeCornerReadTarget_holds X S g R Γ Δ true diskSide
      G₁.chart G₁.radius G₁.radius_pos G₁.radius_small G₁.axes G₁.edges G₁.smooth G₁.read
      (G₁.axis_rank 0 (mem_ball_self G₁.radius_pos)).1
      (G₁.axis_rank 0 (mem_ball_self G₁.radius_pos)).2
      Φ W U ρ l u (b-w) (b+w) d γ hChart (by linarith)
      (by linarith) hbu htrim₁
  have hEdge₀ (v : ℝ) (hv : v ∈ Ioo (-G₀.radius) G₀.radius) :
      H₀ (if diskSide then (0,v) else (v,0)) = A (seamTime false v) := by
    have he := G₀.edges v (time_ball hv)
    cases diskSide
    · exact he.1
    · exact he.2
  have hEdge₁ (v : ℝ) (hv : v ∈ Ioo (-G₁.radius) G₁.radius) :
      H₁ (if diskSide then (0,v) else (v,0)) = A (seamTime true v) := by
    have he := G₁.edges v (time_ball hv)
    cases diskSide
    · exact he.1
    · exact he.2
  obtain ⟨_,⟨lL,uL,rL,hlL,huL,hrL,hRoomL⟩,hSmoothL,hRegL,hAxisL⟩ :=
    nativeWhitneyCornerEdgePullbackTarget_holds X false diskSide G₀.radius H₀ A s a
      G₀.radius_pos G₀.radius_small (by dsimp [s,a]; linarith)
      G₀.smooth (fun _ hp => G₀.rank_interior hp) hEdge₀ htrimL
  obtain ⟨_,⟨lR,uR,rR,hlR,huR,hrR,hRoomR⟩,hSmoothR,hRegR,hAxisR⟩ :=
    nativeWhitneyCornerEdgePullbackTarget_holds X true diskSide G₁.radius H₁ A b t
      G₁.radius_pos G₁.radius_small (by dsimp [b,t]; linarith)
      G₁.smooth (fun _ hp => G₁.rank_interior hp) hEdge₁ htrimR
  let r := min (min r₀ r₁) (min rL rR)
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) (lt_min hrL hrR)
  have hr00 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr11 : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hrLL : r ≤ rL := (min_le_right _ _).trans (min_le_left _ _)
  have hrRR : r ≤ rR := (min_le_right _ _).trans (min_le_right _ _)
  let F₀ : Plane → Plane := nativeStripCoords diskSide ∘ seamToStrip false
  let F₁ : Plane → Plane := nativeStripCoords diskSide ∘ seamToStrip true
  let C₀ : Plane → ℂ × ℂ := Φ.symm ∘ H₀ ∘ F₀
  let C₁ : Plane → ℂ × ℂ := Φ.symm ∘ H₁ ∘ F₁
  let N₀ : ℝ → ℂ := fun v => (seamScale false v)⁻¹ •
    nativeStripInwardField Φ H₀ diskSide (seamTime false v)
  let N₁ : ℝ → ℂ := fun v => (seamScale true v)⁻¹ •
    nativeStripInwardField Φ H₁ diskSide (seamTime true v)
  have hBand₀ : edgeBand (a-w) (a+w) r ⊆ edgeBand l₀ u₀ r₀ :=
    originalPairEdgeBand_subset hl₀.le hu₀.le hr00
  have hBand₁ : edgeBand (b-w) (b+w) r ⊆ edgeBand l₁ u₁ r₁ :=
    originalPairEdgeBand_subset hl₁.le hu₁.le hr11
  have hBall₀ := ball_center_sub hl₀.le hu₀.le
  have hBall₁ := ball_center_sub hl₁.le hu₁.le
  have hTime₀ : Ioo (a-w) (a+w) ⊆ Ioo l₀ u₀ :=
    fun _ hp => ⟨hl₀.trans hp.1,hp.2.trans hu₀⟩
  have hTime₁ : Ioo (b-w) (b+w) ⊆ Ioo l₁ u₁ :=
    fun _ hp => ⟨hl₁.trans hp.1,hp.2.trans hu₁⟩
  have hEq₀ : EqOn (Φ ∘ C₀) L (edgeBand (a-w) (a+w) r) := by
    intro p hp
    have h := hRead₀ p (hBand₀ hp)
    change Φ (C₀ p) = H₀ ((seamCornerHomeo false).symm (seamEdgeChart diskSide p))
    rw [h.2.1]
    exact h.2.2.2.2.2.1
  have hEq₁ : EqOn (Φ ∘ C₁) R' (edgeBand (b-w) (b+w) r) := by
    intro p hp
    have h := hRead₁ p (hBand₁ hp)
    change Φ (C₁ p) = H₁ ((seamCornerHomeo true).symm (seamEdgeChart diskSide p))
    rw [h.2.1]
    exact h.2.2.2.2.2.1
  have hLeftRoom : edgeBand s (a-w/8) r ⊆ seamRoom false diskSide G₀.radius :=
    (originalPairEdgeBand_subset hlL.le (by linarith) hrLL).trans hRoomL
  have hRightRoom : edgeBand (b+w/8) t r ⊆ seamRoom true diskSide G₁.radius :=
    (originalPairEdgeBand_subset (by linarith) huR.le hrRR).trans hRoomR
  have hLeft : EdgeRegularOn L A s (a-w/8) r :=
    ⟨hSmoothL.mono hLeftRoom,fun p hp => hRegL p (hLeftRoom hp),
      fun v hv => hAxisL v (hLeftRoom ⟨hv,neg_lt_zero.mpr hr,hr⟩)⟩
  have hRight : EdgeRegularOn R' A (b+w/8) t r :=
    ⟨hSmoothR.mono hRightRoom,fun p hp => hRegR p (hRightRoom hp),
      fun v hv => hAxisR v (hRightRoom ⟨hv,neg_lt_zero.mpr hr,hr⟩)⟩
  obtain ⟨hρ,_,hSource,_,hSheet,hγ,hInj,hγReg,hMiddleAxis⟩ := hChart
  obtain ⟨δ,P,hδ,_hδr,hP,hPL,hPR,N,hNs,hNnz,hN₀g,hN₁g,hRoom,hAxis⟩ :=
    nativeWhitneyCompleteEdgeJetTarget_holds X Φ W ρ sheet A γ N₀ N₁ C₀ C₁ L R'
      s t l u a b w r hρ hw hr hsa hab hbt hla hbu hSource hSheet hγ hInj
      (fun v hv => ⟨(hMiddleAxis v hv).1,hγReg v hv,(hMiddleAxis v hv).2.1⟩)
      (hN₀.mono hBall₀) (hN₁.mono hBall₁)
      (fun v hv => (hAxis₀ v (hBall₀ hv)).2.2.2.2)
      (fun v hv => (hAxis₁ v (hBall₁ hv)).2.2.2.2)
      (hC₀.mono hBand₀) (hC₁.mono hBand₁)
      (fun v hv => ⟨(hAxis₀ v (hTime₀ hv)).2.2.1,(hAxis₀ v (hTime₀ hv)).2.2.2.1⟩)
      (fun v hv => ⟨(hAxis₁ v (hTime₁ hv)).2.2.1,(hAxis₁ v (hTime₁ hv)).2.2.2.1⟩)
      hEq₀ hEq₁ hLeft hRight
  refine ⟨δ,P,N,hδ,hP,⟨hNs,hNnz,hN₀g,hN₁g,hRoom,hAxis,hPL,hPR⟩,?_⟩
  intro ν hν hνδ hνη
  have hηsmall : η ≤ 1/8 := by linarith
  obtain ⟨_,hOverlapL⟩ := nativeWhitneyCornerEdgeEqOnTarget_holds false diskSide
    η ν hη hηsmall hν hνη
  obtain ⟨_,hOverlapR⟩ := nativeWhitneyCornerEdgeEqOnTarget_holds true diskSide
    η ν hη hηsmall hν hνη
  obtain ⟨_,hGeom⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds
  have hHomeo₀ := ((hGeom false).2.2.2 diskSide η hηsmall).2.2.2.1
  have hHomeo₁ := ((hGeom true).2.2.2 diskSide η hηsmall).2.2.2.1
  constructor
  · apply hOverlapL X H₀ P
    intro p hp hpTime hpRoom
    change p.1 ∈ Ioo (η/2) (2*η) at hpTime
    have hpT : p.1 < a-w/8 := by
      have hm := hpTime.2
      dsimp [a,w]
      linarith
    have hpL : p ∈ edgeBand s (a-w/8) δ :=
      ⟨⟨hpTime.1,hpT⟩,(neg_le_neg hνδ).trans_lt hp.2.1,hp.2.2.trans_le hνδ⟩
    rw [hPL hpL]
    exact congrArg H₀ (hHomeo₀ p hpRoom)
  · apply hOverlapR X H₁ P
    intro p hp hpTime hpRoom
    change 1-p.1 ∈ Ioo (η/2) (2*η) at hpTime
    have hpT : b+w/8 < p.1 := by
      have hm := hpTime.2
      dsimp [b,w]
      linarith
    have hpR : p ∈ edgeBand (b+w/8) t δ :=
      ⟨⟨hpT,hp.1.2⟩,(neg_le_neg hνδ).trans_lt hp.2.1,hp.2.2.trans_le hνδ⟩
    rw [hPR hpR]
    exact congrArg H₁ (hHomeo₁ p hpRoom)

end Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
#print axioms Poincare4D.ActualNativeWhitneyOriginalPairCollarJets.nativeWhitneyOriginalPairEdgeJetTarget_holds
