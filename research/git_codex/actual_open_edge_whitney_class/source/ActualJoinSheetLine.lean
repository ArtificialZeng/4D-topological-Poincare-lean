import EdgeTangentAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {last : Bool} {η : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}
  {P : IntervalBridgeRibbon O T a γ u v} {hw : η ≤ P.width}
  {K : WholeWhitneyCollar.Plane → X} {params : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane} {f : ℝ → E2} {ν : E2}

/-- Extract both actual native derivative equations from the computed
join formula. The angular tangent corrections are retained inside D. -/
theorem actual_join_normal_derivative_columns
    (J : ActualTubeJoin last η O T a γ P hw K params f ν) (d : X)
    (hf : HasDerivAt f ν 0) (hf0 : f 0 = 0)
    {t : ℝ} (ht : cornerTime last t ∈ Ioo (-η) η) :
    let D := mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)
    let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (joinExtension J d (0,t))
    N (D (1,0)) = ν ∧ N (D (0,1)) = 0 := by
  let F := joinExtension J d
  let G := ambientNormal O T
  let iσ : ℝ → WholeWhitneyCollar.Plane := fun σ => (σ,t)
  let iτ : ℝ → WholeWhitneyCollar.Plane := fun q => (0,q)
  let Lσ : ℝ →L[ℝ] WholeWhitneyCollar.Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let Lτ : ℝ →L[ℝ] WholeWhitneyCollar.Plane := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hs : HasFDerivAt iσ Lσ 0 :=
    (hasFDerivAt_id 0).prodMk (hasFDerivAt_const t 0)
  have hτD : HasFDerivAt iτ Lτ t :=
    (hasFDerivAt_const (0 : ℝ) t).prodMk (hasFDerivAt_id t)
  have hsmooth : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ iσ :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have htsmooth : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ iτ :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hsD : mfderiv 𝓘(ℝ,ℝ) planeModel iσ 0 = Lσ := by
    rw [mfderiv_eq_fderiv]; exact hs.fderiv
  have htD : mfderiv 𝓘(ℝ,ℝ) planeModel iτ t = Lτ := by
    rw [mfderiv_eq_fderiv]; exact hτD.fderiv
  have hF := ((join_extension_smooth J d) (0,t) (join_axis_in J ht)).contMDiffAt
    ((joinOpen J).isOpen.mem_nhds (join_axis_in J ht))
  have hG : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ G (F (0,t)) := by
    apply ambientNormal_smoothAt O T
    change joinExtension J d (0,t) ∈ O
    rw [join_extension_edge J d ht]
    exact (T (a,γ t)).property
  have hGF : ContMDiffAt planeModel 𝓘(ℝ,E2) ∞ (G ∘ F) (0,t) := hG.comp (0,t) hF
  have hns : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ((G ∘ F) ∘ iσ) 0 1 = ν := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun σ => G (F (σ,t))) 0 1 = ν
    rw [(actual_join_normal_derivative J d hf hf0 ht).hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp 0 (hGF.mdifferentiableAt (by simp)) (hsmooth.mdifferentiableAt (by simp)),
    hsD,mfderiv_comp (0,t) (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hns
  have hlocal : ∀ᶠ q in 𝓝 t, cornerTime last q ∈ Ioo (-η) η :=
    (corner_time_smooth last).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  have hτ : (fun q => G (F (0,q))) =ᶠ[𝓝 t] (fun _ => a.val) := by
    filter_upwards [hlocal] with q hq
    change ambientNormal O T (joinExtension J d (0,q)) = a.val
    rw [join_extension_edge J d hq]
    exact ambientNormal_wholeTube O T (a,γ q)
  have hnt : HasDerivAt (fun q => G (F (0,q))) 0 t :=
    hτ.hasDerivAt_iff.mpr (hasDerivAt_const t a.val)
  have hnt' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ((G ∘ F) ∘ iτ) t 1 = 0 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q => G (F (0,q))) t 1 = 0
    rw [hnt.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp t (hGF.mdifferentiableAt (by simp)) (htsmooth.mdifferentiableAt (by simp)),
    htD,mfderiv_comp (0,t) (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hnt'
  exact ⟨hns,hnt'⟩

/-- Actual join/sheet tangent intersection and genuine quotient line.
Its hD premise is actual join rank, already independently produced by C3;
it is not a line, successful normal frame or projection-rank certificate. -/
theorem actual_join_sheet_line
    (J : ActualTubeJoin last η O T a γ P hw K params f ν) (d : X)
    (hf : HasDerivAt f ν 0) (hf0 : f 0 = 0) (hν : ν ≠ 0)
    {t : ℝ} (ht : cornerTime last t ∈ Ioo (-η) η)
    (hD : Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t))) :
    JoinSheetLine J d t := by
  let D := mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (joinExtension J d (0,t))
  have hn := actual_join_normal_derivative_columns J d hf hf0 ht
  have hker : N.ker = originalSheetTangent O T a (γ t) := by
    dsimp [N]
    rw [join_extension_edge J d ht]
    exact ambientNormal_ker_eq_slice_range O T a (γ t)
  have hinter : D.range ⊓ originalSheetTangent O T a (γ t) = ℝ ∙ (D (0,1)) := by
    rw [←hker]
    exact actual_edge_tangent_intersection D N hν hn.1 hn.2
  have hL : Module.finrank ℝ (originalSheetTangent O T a (γ t)) = 2 := by
    change Module.finrank ℝ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γ t)).range = 2
    rw [LinearMap.finrank_range_of_inj (normalSlice_derivative_injective O T a (γ t))]
    change Module.finrank ℝ E2 = 2
    simp [E2]
  have htangent : D (0,1) ≠ 0 := by
    intro h
    have he : ((0 : ℝ),(1 : ℝ)) = (0,0) := hD (h.trans (map_zero D).symm)
    have := congrArg Prod.snd he
    norm_num at this
  exact ⟨hinter,quotient_sheet_image_finrank D _ hL htangent hinter⟩

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_join_sheet_line
