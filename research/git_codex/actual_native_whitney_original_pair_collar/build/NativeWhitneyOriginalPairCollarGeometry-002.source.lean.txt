import NativeWhitneyOriginalPairCollarLiteral
import NativeWhitneyOriginalEdgeCornerReadCore
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalPairCollar
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualOriginalPairCornerThickening (originalNativeThickenedCornerAtProperty)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open WholeWhitneyCollar (Plane)
open PrescribedLocalCornerPatch (openSquare)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

def originalPairCornerAlpha (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (rev : Bool) (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (t : ℝ) : E2 :=
  (c (S (Γ (seamTime rev t)))).2

def originalPairCornerBeta (g : ℂ → X) (Δ : ℝ → ℂ)
    (rev : Bool) (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (t : ℝ) : E2 :=
  (c (g (Δ (seamTime rev t)))).1

def originalPairCornerMap (S : CellBoundary 3 → X) (g : ℂ → X)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (p : Plane) : X :=
  c.symm (originalPairCornerBeta g Δ rev c p.2,originalPairCornerAlpha S Γ rev c p.1)

structure OriginalPairCornerData (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool) where
  chart : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius ≤ 1/8
  axes : ∀ x ∈ chart.source, (x ∈ range S ↔ (chart x).1 = 0) ∧
    (x ∈ g '' closedBall (0 : ℂ) R ↔ (chart x).2 = 0)
  alpha_smooth : ContDiffOn ℝ ∞ (originalPairCornerAlpha S Γ rev chart) (ball 0 radius)
  beta_smooth : ContDiffOn ℝ ∞ (originalPairCornerBeta g Δ rev chart) (ball 0 radius)
  axis_rank : ∀ t ∈ ball (0 : ℝ) radius,
    fderiv ℝ (originalPairCornerAlpha S Γ rev chart) t (1 : ℝ) ≠ 0 ∧
    fderiv ℝ (originalPairCornerBeta g Δ rev chart) t (1 : ℝ) ≠ 0
  edges : ∀ t ∈ ball (0 : ℝ) radius,
    originalPairCornerMap S g Γ Δ rev chart (t,0) = S (Γ (seamTime rev t)) ∧
    originalPairCornerMap S g Γ Δ rev chart (0,t) = g (Δ (seamTime rev t))
  smooth : ContMDiffOn 𝓘(ℝ,Plane) JFour ∞
    (originalPairCornerMap S g Γ Δ rev chart) (ball 0 radius ×ˢ ball 0 radius)
  read : ∀ p ∈ ball (0 : ℝ) radius ×ˢ ball (0 : ℝ) radius,
    originalPairCornerMap S g Γ Δ rev chart p ∈ chart.source ∧
    chart (originalPairCornerMap S g Γ Δ rev chart p) =
      (originalPairCornerBeta g Δ rev chart p.2,originalPairCornerAlpha S Γ rev chart p.1)

end

/-- Restrict the radius of the literal original corner without reselecting its chart. -/
theorem originalPairCornerData_of_thickening {X ι : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (h : originalNativeThickenedCornerAtProperty S g R E i
      (Γ ∘ seamTime rev) (Δ ∘ seamTime rev)) :
    Nonempty (OriginalPairCornerData S g R Γ Δ rev) := by
  obtain ⟨_,c,_,_hCenter,_hCenter0,_hSrc,_hTgt,_hC,_hInv,_hR,_hTgtEq,
    _hDiskAxis,_hSphereAxis,hAxes,ε,hε,_hα0,_hβ0,hα,hβ,_,_,hReg,_,hH,_,hEdge,hRead,_⟩ := h
  let r := min ε (1/8 : ℝ)
  have hr : 0 < r := lt_min hε (by norm_num)
  have hsub : ball (0 : ℝ) r ⊆ ball (0 : ℝ) ε := ball_subset_ball (min_le_left _ _)
  have hprod : ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r ⊆
      ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε := fun _ hp => ⟨hsub hp.1,hsub hp.2⟩
  exact ⟨⟨c,r,hr,min_le_right _ _,hAxes,hα.mono hsub,hβ.mono hsub,
    (fun t ht => hReg t (hsub ht)),(fun t ht => hEdge t (hsub ht)),hH.mono hprod,
    (fun p hp => ⟨(hRead p (hprod hp)).1,(hRead p (hprod hp)).2.1⟩)⟩⟩

private theorem real_line_apply (D : ℝ →L[ℝ] E2) (v : ℝ) : D v = v • D 1 := by
  simpa only [smul_eq_mul,mul_one] using D.map_smul v (1 : ℝ)

/-- The two actual nonzero coordinate velocities give injective native rank
on the entire retained corner square, and the chart supplies ambient interior. -/
theorem OriginalPairCornerData.rank_interior {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (D : OriginalPairCornerData S g R Γ Δ rev) {p : Plane}
    (hp : p ∈ ball (0 : ℝ) D.radius ×ˢ ball (0 : ℝ) D.radius) :
    Injective (mfderiv 𝓘(ℝ,Plane) JFour (originalPairCornerMap S g Γ Δ rev D.chart) p) ∧
      JFour.IsInteriorPoint (originalPairCornerMap S g Γ Δ rev D.chart p) := by
  let α := originalPairCornerAlpha S Γ rev D.chart
  let β := originalPairCornerBeta g Δ rev D.chart
  let F : Plane → E2 × E2 := fun q => (β q.2,α q.1)
  let H := originalPairCornerMap S g Γ Δ rev D.chart
  let A := fderiv ℝ α p.1
  let B := fderiv ℝ β p.2
  let L := (B.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hα := (D.alpha_smooth.contDiffAt (isOpen_ball.mem_nhds hp.1)).differentiableAt (by simp)
  have hβ := (D.beta_smooth.contDiffAt (isOpen_ball.mem_nhds hp.2)).differentiableAt (by simp)
  have hF : HasFDerivAt F L p :=
    (hβ.hasFDerivAt.comp p hasFDerivAt_snd).prodMk (hα.hasFDerivAt.comp p hasFDerivAt_fst)
  have hMF : HasMFDerivAt 𝓘(ℝ,Plane) CornerModel F p L := hF.hasMFDerivAt
  have hL : Injective L := by
    intro u v huv
    have hb : B u.2 = B v.2 := congrArg Prod.fst huv
    have ha : A u.1 = A v.1 := congrArg Prod.snd huv
    rw [real_line_apply A u.1,real_line_apply A v.1] at ha
    rw [real_line_apply B u.2,real_line_apply B v.2] at hb
    exact Prod.ext (smul_left_injective ℝ (D.axis_rank _ hp.1).1 ha)
      (smul_left_injective ℝ (D.axis_rank _ hp.2).2 hb)
  have hRead : D.chart (H p) = F p := (D.read p hp).2
  have hFtgt : F p ∈ D.chart.target := by
    rw [←hRead]
    exact D.chart.map_source (D.read p hp).1
  have hLocal := PartialDiffeomorph.isLocalDiffeomorphAt CornerModel JFour ∞ D.chart.symm hFtgt
  have hInv := D.chart.symm.mdifferentiableAt (by simp) hFtgt
  obtain ⟨T,hT⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    D.chart.symm (by simp) hFtgt
  constructor
  · change Injective (mfderiv 𝓘(ℝ,Plane) JFour (D.chart.symm ∘ F) p)
    rw [mfderiv_comp p hInv hMF.mdifferentiableAt,hMF.mfderiv,←hT]
    exact T.injective.comp hL
  · exact (hLocal.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint

theorem originalPairSmallSquare_subset {η r : ℝ} (hηr : η ≤ r) :
    openSquare (η/2) ⊆ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r := by
  intro p hp
  change p.1 ∈ Ioo (-2*(η/2)) (2*(η/2)) ∧
    p.2 ∈ Ioo (-2*(η/2)) (2*(η/2)) at hp
  refine ⟨?_,?_⟩
  · rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  · rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩

end Poincare4D.ActualNativeWhitneyOriginalPairCollar
