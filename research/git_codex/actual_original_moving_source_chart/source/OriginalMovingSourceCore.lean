import OriginalMovingSourceStrongTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalMovingSourceChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open PrescribedLocalCornerPatch ActualOriginalStationarySourceChart CanonicalSphereArcNormal

/-- Keep the full variation representative returned by the existing compact
local-diffeomorphism selector, as well as the original complete source axis. -/
theorem exists_variation_sphere_arc_chart (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) (CellBoundary 3) ∞,
      (D : (ℝ×ℝ) → CellBoundary 3) = sphereVariation γ ∧
      (∀ t : ℝ, D (t,0) = γ t) ∧ (∀ t ∈ Icc (0:ℝ) 1, (t,0) ∈ D.source) := by
  let K : Set (ℝ×ℝ) := (fun t : ℝ => (t,0)) '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hne : K.Nonempty := ⟨(0,0),0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (sphereVariation γ) K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact sphereVariation_localDiffeomorph γ hγ t (hr t ht)
  have hKi : InjOn (sphereVariation γ) K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ he
    rw [sphereVariation_zero,sphereVariation_zero] at he
    exact congrArg (fun t : ℝ => (t,0)) (hinj ht hu he)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hK hne hKi
  exact ⟨D,hD,fun t => (congrFun hD (t,0)).trans (sphereVariation_zero γ t),
    fun t ht => hKD ⟨t,ht,rfl⟩⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The right open edge is supplied by the genuine SECOND edges of the two
original corner patches, including parameters outside the closed interval. -/
theorem collar_right_expanded (C : WholeCollar O T Q S a b A) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Ioo (-η) (1+η),
      C.map (upper t) = A.arcs.rightExtension t := by
  rcases C.corners with ⟨⟨C0,e0,d0,K0,hd0,he0,hP0,_,_,h0⟩,
    ⟨C1,e1,d1,K1,hd1,he1,hP1,_,_,h1⟩⟩
  refine ⟨min d0 d1, lt_min hd0 hd1, ?_⟩
  intro t ht
  have hm0 := min_le_left d0 d1
  have hm1 := min_le_right d0 d1
  by_cases ht0 : t < 0
  · have hz : (0,t) ∈ openSquare d0 := by
      change (0:ℝ) ∈ Ioo (-2*d0) (2*d0) ∧ t ∈ Ioo (-2*d0) (2*d0)
      constructor <;> constructor <;> linarith [ht.1]
    have he := hP0.second_edge t (by rw [abs_of_neg ht0]; linarith [ht.1])
    have hc : C.map (upper t) = K0 (0,t) := by
      simpa [cornerSourceZero, upper] using h0 (0,t) hz
    exact hc.trans he
  · by_cases ht1 : t ≤ 1
    · exact C.right t ⟨le_of_not_gt ht0,ht1⟩
    · have hn : 1-t < 0 := by linarith
      have hz : (0,1-t) ∈ openSquare d1 := by
        change (0:ℝ) ∈ Ioo (-2*d1) (2*d1) ∧ 1-t ∈ Ioo (-2*d1) (2*d1)
        constructor <;> constructor <;> linarith [ht.2]
      have he := hP1.second_edge (1-t) (by rw [abs_of_neg hn]; linarith [ht.2])
      have hp : cornerSourceOne (0,1-t) = upper t := by
        apply Prod.ext <;> dsimp [cornerSourceOne,upper] <;> ring
      have hc : C.map (upper t) = K1 (0,1-t) := by
        rw [← hp]
        exact h1 (0,1-t) hz
      simpa only [sub_sub_cancel] using hc.trans he

/-- The protected original disk agrees with that right edge on a genuine
open interval containing both endpoints, through its retained K germ. -/
theorem beta_right_open (C : WholeCollar O T Q S a b A)
    {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk C F N) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc (0:ℝ) 1 ⊆ U ∧
      ∀ t ∈ U, B.beta (planeCoordinates.symm (upper t)) = A.arcs.rightExtension t := by
  obtain ⟨η,hη,hcoll⟩ := collar_right_expanded C
  let U : Set ℝ := Ioo (-η) (1+η) ∩ upper ⁻¹' interior B.K
  have hU : IsOpen U := isOpen_Ioo.inter
    (isOpen_interior.preimage
      (continuous_id.prodMk (continuous_id.mul (continuous_const.sub continuous_id))))
  refine ⟨U,hU,?_,?_⟩
  · intro t ht
    refine ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    exact B.frontier_K ((CollarFillingInsertion.lens_frontier_iff (lensUpper ⟨t,ht⟩)).mpr (Or.inr rfl))
  · intro t ht
    exact (B.eq_open ht.2).trans (hcoll t ht.1)

omit [T2Space X] in
/-- The SAME chosen right source chart retains both its clock and its full
inverse variation. Smooth/rank/injection inputs come from the original V ribbon. -/
theorem exists_original_moving_source_open_axis (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
      (∀ t : ℝ, c.symm (t:ℂ) = γR ((t+1)/2)) ∧
      (∀ t : unitInterval, γR t ∈ c.source ∧ c (γR t) = ((2*(t:ℝ)-1:ℝ):ℂ)) ∧
      (∀ z : ℂ, c.symm z = sphereVariation γR ((z.re+1)/2,z.im)) := by
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γR := ribbon_source_smooth E.edges.F.V
  have hr : ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γR t) :=
    ribbon_source_rank E.edges.F.V
  have hinj : InjOn γR (Icc (0:ℝ) 1) := by
    intro t ht u hu he
    have hv : A.arcs.pair.right ⟨t,ht⟩ = A.arcs.pair.right ⟨u,hu⟩ := by
      rw [A.arcs.right_agrees,A.arcs.right_agrees,← E.edges.F.right_arc,← E.edges.F.right_arc,he]
    exact congrArg Subtype.val (A.arcs.pair.right_injective hv)
  obtain ⟨D,hD,haxis,hsource⟩ := exists_variation_sphere_arc_chart γR hγ hr hinj
  let c := ((sphereModelChange (N:=CellBoundary 3)).symm.toPartialDiffeomorph.trans D.symm).trans
    stationaryClock.toPartialDiffeomorph
  refine ⟨c,?_,?_,?_⟩
  · intro t
    change D ((t+1)/2,0) = γR ((t+1)/2)
    exact haxis ((t+1)/2)
  · intro t
    have hs : ((t:ℝ),0) ∈ D.source := hsource t t.property
    have ht : γR t ∈ D.target := (haxis t) ▸ D.map_source hs
    constructor
    · change (γR t ∈ Set.univ ∧ (sphereModelChange (N:=CellBoundary 3)).symm (γR t) ∈ D.target) ∧
        D.symm ((sphereModelChange (N:=CellBoundary 3)).symm (γR t)) ∈ Set.univ
      exact ⟨⟨mem_univ _,ht⟩,mem_univ _⟩
    · change stationaryClock (D.symm (γR t)) = _
      have hinv : D.symm (γR t) = ((t:ℝ),0) := by
        rw [← haxis t]
        exact D.left_inv hs
      exact (congrArg stationaryClock hinv).trans (stationaryClock_axis t)
  · intro z
    change D ((z.re+1)/2,z.im) = sphereVariation γR ((z.re+1)/2,z.im)
    exact congrFun hD _

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X] in
/-- The original globally smooth halfdisk agrees with its exact upper-edge
clock on every real parameter, not just the closed diameter. -/
theorem original_real_formula (β : ℂ → X) (t : ℝ) :
    globalHalfDiskMap β (t:ℂ) = β (planeCoordinates.symm (upper ((t+1)/2))) := by
  rw [globalHalfDiskMap_eqOn β (show (t:ℂ) ∈ preservedStrip by change -(1/2:ℝ)<0; norm_num)]
  change β (planeCoordinates.symm (originalCoordinates (t:ℂ))) = _
  rw [originalCoordinates_real]

end Poincare4D.ActualOriginalMovingSourceChart
