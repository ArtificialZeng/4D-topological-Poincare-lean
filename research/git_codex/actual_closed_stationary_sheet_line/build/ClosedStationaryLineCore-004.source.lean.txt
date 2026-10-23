import ClosedStationaryLineTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualClosedStationarySheetLine
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
open ActualOriginalCollarSheetIsolation ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual first coordinate is tangent; the actual second coordinate
has nonzero normal velocity. No regularity or intersection conclusion is
assumed in this linear algebra step. -/
theorem horizontal_tangent_intersection
    (D : WholeWhitneyCollar.Plane →L[ℝ] VFour) (N : VFour →L[ℝ] E2) {nu : E2}
    (hn : nu ≠ 0) (hfirst : N (D (1,0)) = 0) (hsecond : N (D (0,1)) = nu) :
    D.range ⊓ N.ker = ℝ ∙ (D (1,0)) := by
  have hread (z : WholeWhitneyCollar.Plane) : N (D z) = z.2 • nu := by
    have hz : z = z.1 • (1,0) + z.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [hz]
    simp only [map_add,map_smul,hfirst,hsecond,smul_zero,zero_add]
  ext v
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have hzero : z.2 = 0 := (smul_eq_zero.mp ((hread z).symm.trans hz)).resolve_right hn
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z.1,?_⟩
    have he : z = z.1 • (1,0) := by ext <;> simp [hzero]
    exact (D.map_smul z.1 (1,0)).symm.trans (congrArg D he.symm)
  · intro hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨⟨c • (1,0),D.map_smul c (1,0)⟩,?_⟩
    change N (c • D (1,0)) = 0
    simp [hfirst]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r}

omit [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- Chain rule on the original ambient manifold: actual vertical normal
velocity and an actual source-arc germ imply the correct tangent line. -/
theorem horizontal_line_of_normal_velocity
    (F : WholeWhitneyCollar.Plane → X) (A : ℝ → X)
    (gamma : ℝ → CellBoundary 3) (hA : ∀ q, normalSlice O T a (gamma q) = A q)
    (t : ℝ) (nu : E2) (hn : nu ≠ 0)
    (hF : ContMDiffAt planeModel (𝓡∂ 4) ∞ F (t,0))
    (hbase : F (t,0) = normalSlice O T a (gamma t))
    (harc : (fun q : ℝ => F (q,0)) =ᶠ[𝓝 t] A)
    (hvertical : HasDerivAt (fun q : ℝ => ambientNormal O T (F (t,q))) nu 0) :
    (mfderiv planeModel (𝓡∂ 4) F (t,0)).range ⊓ originalSheetTangent O T a (gamma t) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t 1) := by
  let G := ambientNormal O T
  let D := mfderiv planeModel (𝓡∂ 4) F (t,0)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) G (F (t,0))
  have hG : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ G (F (t,0)) := by
    apply ambientNormal_smoothAt O T
    rw [hbase]
    exact (T (a,gamma t)).property
  let ih : ℝ → WholeWhitneyCollar.Plane := fun q => (q,0)
  let iv : ℝ → WholeWhitneyCollar.Plane := fun q => (t,q)
  let Lh : ℝ →L[ℝ] WholeWhitneyCollar.Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let Lv : ℝ →L[ℝ] WholeWhitneyCollar.Plane := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hih : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ ih := (contDiff_id.prodMk contDiff_const).contMDiff
  have hiv : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ iv := (contDiff_const.prodMk contDiff_id).contMDiff
  have hdih : mfderiv 𝓘(ℝ,ℝ) planeModel ih t = Lh := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0:ℝ) t)).fderiv
  have hdiv : mfderiv 𝓘(ℝ,ℝ) planeModel iv 0 = Lv := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_const t (0:ℝ)).prodMk (hasFDerivAt_id (0:ℝ))).fderiv
  have hGF : ContMDiffAt planeModel 𝓘(ℝ,E2) ∞ (G ∘ F) (t,0) := hG.comp (t,0) hF
  have hnormal : (fun q : ℝ => G (F (q,0))) =ᶠ[𝓝 t] (fun _ => a.val) := by
    filter_upwards [harc] with q hq
    rw [hq,←hA q]
    exact ambientNormal_wholeTube O T (a,gamma q)
  have hdn : HasDerivAt (fun q : ℝ => G (F (q,0))) 0 t :=
    hnormal.hasDerivAt_iff.mpr (hasDerivAt_const t a.val)
  have hh : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ((G ∘ F) ∘ ih) t 1 = 0 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q : ℝ => G (F (q,0))) t 1 = 0
    rw [hdn.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp t (hGF.mdifferentiableAt (by simp)) (hih.mdifferentiableAt (by simp)),
    hdih,mfderiv_comp (t,0) (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hh
  have hv : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ((G ∘ F) ∘ iv) 0 1 = nu := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q : ℝ => G (F (t,q))) 0 1 = nu
    rw [hvertical.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp 0 (hGF.mdifferentiableAt (by simp)) (hiv.mdifferentiableAt (by simp)),
    hdiv,mfderiv_comp (t,0) (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hv
  have hker : N.ker = originalSheetTangent O T a (gamma t) := by
    dsimp [N,G]
    rw [hbase]
    exact ambientNormal_ker_eq_slice_range O T a (gamma t)
  have hline := horizontal_tangent_intersection D N hn hh hv
  rw [hker] at hline
  have hchain := DFunLike.congr_fun
    (mfderiv_comp t (hF.mdifferentiableAt (by simp)) (hih.mdifferentiableAt (by simp))) 1
  have hg := harc.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡∂ 4)
  change mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (F ∘ ih) t = _ at hg
  rw [hg,hdih] at hchain
  exact hline.trans (congrArg (fun v => ℝ ∙ v) hchain.symm)

end Poincare4D.ActualClosedStationarySheetLine
