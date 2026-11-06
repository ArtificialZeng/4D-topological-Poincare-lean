import NativeWhitneyCapRelativeSupportLiteral
import NativeWhitneyLensSeamCoordinatesCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapRelativeSupport
open WholeWhitneyCollar (Plane lens diam lensDiam cornerSourceZero cornerSourceOne)
open ManifoldRelativeImmersion (JFour)
open CollarFillingInsertion (lens_frontier_iff)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyOriginalPairCollar
  (OriginalPairCornerData originalPairCornerAlpha originalPairCornerMap)
open ActualNativeWhitneyLensSeamCoordinates
  (seamTime seamRoom seamEdgeChart seamCornerSource seamToStrip nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm originalPureEndpointBranch)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- The first corner coordinate is strictly on the interior side of the
literal cap edge. The same inequality holds in both original corner charts. -/
private theorem corner_first_pos (rev : Bool) (p : Plane) (r : ℝ)
    (hr : r ≤ 1/8) (hp : p ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r)
    (hz : seamCornerSource rev p ∈ interior lens) : 0 < p.1 := by
  let z := seamCornerSource rev p
  have hZ : z ∈ lens := interior_subset hz
  have hLe : z.2 ≤ z.1*(1-z.1) := hZ.2.2
  have hNe : z.2 ≠ z.1*(1-z.1) := by
    intro h
    exact ((lens_frontier_iff ⟨z,hZ⟩).mpr (Or.inr h)).2 hz
  have hLt := lt_of_le_of_ne hLe hNe
  have hOne := hp.1
  have hTwo := hp.2
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hOne hTwo
  have hScale : 0 < 1-(p.1+p.2) := by linarith [hOne.2,hTwo.2]
  have hMul : p.2*(1-(p.1+p.2)) < (p.1+p.2)*(1-(p.1+p.2)) := by
    cases rev <;> simp [z,seamCornerSource,cornerSourceZero,cornerSourceOne] at hLt ⊢ <;> nlinarith
  have hAdd : p.2 < p.1+p.2 := (mul_lt_mul_iff_left₀ hScale).mp hMul
  linarith

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}

/-- On the actual sphere edge, the cap-normal coordinate can vanish only
at the corresponding vertex. This uses the protected disk's full frontier
fiber law in the same retained disk, not a global embedding of the sphere. -/
private theorem original_corner_alpha_ne_zero
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (rev : Bool)
    (G : OriginalPairCornerData S g R D.Γ D.Δ rev)
    (a : ℝ) (ha : a ∈ ball (0 : ℝ) G.radius) (haPos : 0 < a) :
    originalPairCornerAlpha S D.Γ rev G.chart a ≠ 0 := by
  let H := originalPairCornerMap S g D.Γ D.Δ rev G.chart
  let t := seamTime rev a
  let t₀ := seamTime rev 0
  have ha' := ha
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at ha'
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    cases rev
    · change a ∈ Icc (0 : ℝ) 1
      exact ⟨haPos.le,by linarith [ha'.2,G.radius_small]⟩
    · change 1-a ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [ha'.2,G.radius_small],by linarith⟩
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by cases rev <;> simp [t₀,seamTime]
  have hΔ₀ : D.Δ t₀ ∈ closedBall (0 : ℂ) R := by
    cases rev
    · simp [t₀,seamTime,D.capZero]
    · simp [t₀,seamTime,D.capOne]
  have h0 : (0 : ℝ) ∈ ball (0 : ℝ) G.radius := mem_ball_self G.radius_pos
  have hAt := G.read (a,0) ⟨ha,h0⟩
  have hAt₀ := G.read (0,0) ⟨h0,h0⟩
  have hCap₀ : H (0,0) ∈ g '' closedBall (0 : ℂ) R :=
    ⟨D.Δ t₀,hΔ₀,(G.edges 0 h0).2.symm⟩
  have hAlpha₀ := (G.axes _ hAt₀.1).2.mp hCap₀
  rw [hAt₀.2] at hAlpha₀
  intro hAlpha
  have hChart : G.chart (H (a,0)) = G.chart (H (0,0)) := by
    change G.chart (originalPairCornerMap S g D.Γ D.Δ rev G.chart (a,0)) =
      G.chart (originalPairCornerMap S g D.Γ D.Δ rev G.chart (0,0))
    rw [hAt.2,hAt₀.2]
    exact Prod.ext rfl (hAlpha.trans hAlpha₀.symm)
  have hH := G.chart.toOpenPartialHomeomorph.injOn hAt.1 hAt₀.1 hChart
  have hSphere : S (D.Γ t) = S (D.Γ t₀) :=
    (G.edges a ha).1.symm.trans (hH.trans (G.edges 0 h0).1)
  have hβ : D.β (planeCoordinates.symm (diam t)) = D.β (planeCoordinates.symm (diam t₀)) :=
    (D.boundaryRead t ht).1.trans (hSphere.trans (D.boundaryRead t₀ ht₀).1.symm)
  have hFront : planeCoordinates.symm (diam t) ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates (planeCoordinates.symm (diam t)) ∈ frontier lens
    rw [planeCoordinates.apply_symm_apply]
    exact (lens_frontier_iff (lensDiam ⟨t,ht⟩)).mpr (Or.inl rfl)
  have hLens₀ : planeCoordinates.symm (diam t₀) ∈ complexLens := by
    change planeCoordinates (planeCoordinates.symm (diam t₀)) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact (lensDiam ⟨t₀,ht₀⟩).property
  have hSource := D.cleanFrontier _ hFront _ hLens₀ hβ
  have hTime : t = t₀ := congrArg Prod.fst (planeCoordinates.symm.injective hSource)
  cases rev <;> simp [t,t₀,seamTime] at hTime <;> linarith

/-- The retained open original corner formula excludes the whole cap for
interior lens points, in either incident edge parameterization. -/
theorem original_corner_cap_avoidance
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (rev side : Bool)
    (G : OriginalPairCornerData S g R D.Γ D.Δ rev)
    (hG : EndpointCornerDiskGerm G D.β side D.η) (t : ℝ)
    (ht : t ∈ originalPureEndpointBranch rev D.η) :
    ∀ᶠ q : Plane in 𝓝 (t,0),
      seamEdgeChart side q ∈ interior lens →
      D.β (planeCoordinates.symm (seamEdgeChart side q)) ∉ g '' closedBall (0 : ℂ) R := by
  let M := nativeStripCoords side ∘ seamToStrip rev
  let H := originalPairCornerMap S g D.Γ D.Δ rev G.chart
  obtain ⟨_hTime,hScale,hSquare,hM,_hCorner,hEq,_⟩ := hG.2 t ht
  have hRoom := (nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.2.2 side G.radius G.radius_small
  have hCenter : (t,0) ∈ seamRoom rev side G.radius := by
    refine ⟨hScale,?_⟩
    change M (t,0) ∈ ball (0 : ℝ) G.radius ×ˢ ball (0 : ℝ) G.radius
    change M (t,0) = _ at hM
    rw [hM]
    exact hSquare
  filter_upwards [hRoom.1.mem_nhds hCenter,hEq] with q hq heq
  intro hInterior hCap
  have hp : M q ∈ ball (0 : ℝ) G.radius ×ˢ ball (0 : ℝ) G.radius := hq.2
  have hRoomRead : seamCornerSource rev (M q) = seamEdgeChart side q := hRoom.2.2.1 q hq
  have hInterior' : seamCornerSource rev (M q) ∈ interior lens := by rwa [hRoomRead]
  have hPos := corner_first_pos rev (M q) G.radius G.radius_small hp hInterior'
  have hRead := G.read (M q) hp
  change D.β (planeCoordinates.symm (seamEdgeChart side q)) = H (M q) at heq
  have hCap' : H (M q) ∈ g '' closedBall (0 : ℂ) R := by rwa [← heq]
  have hAxis := (G.axes _ hRead.1).2.mp hCap'
  rw [hRead.2] at hAxis
  exact original_corner_alpha_ne_zero D rev G (M q).1 hp.1 hPos hAxis

end Poincare4D.ActualNativeWhitneyCapRelativeSupport
#print axioms Poincare4D.ActualNativeWhitneyCapRelativeSupport.original_corner_cap_avoidance
