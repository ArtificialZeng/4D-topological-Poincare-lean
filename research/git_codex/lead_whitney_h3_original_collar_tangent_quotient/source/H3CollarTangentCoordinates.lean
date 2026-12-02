import H3NativeFourPatch
import NativeWhitneyEdgeNormalColumnsCore
import H3MiddleTubeReadouts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel lens diam upper)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeEdgePatch nativeEdgeStrip)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn edgeBand)
open Poincare4D.H3.OriginalNativeUpper (upperChartLinear upper_chart_derivative upper_chart_inward)
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalSheetPair (NativeChart)
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalNativeLens

def lensInward (side : Bool) : Plane := if side then (0,-1) else (0,1)

def lensTangent (side : Bool) (t : ℝ) : Plane := if side then (1,1-2*t) else (1,0)

def edgeChangeD (side : Bool) (t : ℝ) : Plane →L[ℝ] Plane :=
  if side then upperChartLinear t else ContinuousLinearMap.id ℝ Plane

theorem edge_change_deriv (side : Bool) (p : Plane) :
    HasFDerivAt (seamEdgeChart side) (edgeChangeD side p.1) p := by
  cases side
  · exact hasFDerivAt_id p
  · exact upper_chart_derivative p

theorem edge_change_read (side : Bool) (t : ℝ) :
    edgeChangeD side t (1,0) = lensTangent side t ∧
    edgeChangeD side t (0,1) = lensInward side := by
  cases side
  · exact ⟨rfl,rfl⟩
  · simp [edgeChangeD,lensTangent,lensInward,upperChartLinear]

theorem edge_change_bijective (side : Bool) (p : Plane) :
    Bijective (edgeChangeD side p.1) := by
  have hinv := (nativeWhitneyLensSeamCoordinatesTarget_holds.1 side).2.1
  have h := (edge_change_deriv side (seamEdgeChart side p)).comp p (edge_change_deriv side p)
  have hEq : (seamEdgeChart side ∘ seamEdgeChart side) = id := funext hinv
  rw [hEq] at h
  have hD := h.unique (hasFDerivAt_id p)
  have hFirst : (seamEdgeChart side p).1 = p.1 := by cases side <;> rfl
  rw [hFirst] at hD
  have hInvol : Involutive (edgeChangeD side p.1) :=
    fun q => DFunLike.congr_fun hD q
  exact hInvol.bijective

theorem range_comp_surjective {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : F →L[ℝ] G) (S : E →L[ℝ] F) (hS : Surjective S) :
    (D.comp S).range = D.range := by
  ext w
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨S u,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := hS v
    exact ⟨u,rfl⟩

/-- The true two-sided strip and the pasted physical collar agree as open germs.
The tangent plane is transported by the actual lens chart. -/
theorem pasted_edge_germ {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (H S : Plane → X) (side : Bool) {η δ : ℝ} {U : Set Plane}
    (hU : IsOpen U) (hSub : nativeEdgePatch side η δ ⊆ U)
    (hSmooth : ContMDiffOn planeModel JFour ∞ H U)
    (hPaste : EqOn H (S ∘ seamEdgeChart side) (nativeEdgePatch side η δ))
    {p : Plane} (hp : p ∈ nativeEdgeStrip η δ) :
    let z := seamEdgeChart side p
    (H ∘ seamEdgeChart side) =ᶠ[𝓝 p] S ∧
    mfderiv planeModel JFour S p =
      (mfderiv planeModel JFour H z).comp (edgeChangeD side p.1) ∧
    (mfderiv planeModel JFour S p).range = (mfderiv planeModel JFour H z).range := by
  let z := seamEdgeChart side p
  have hInvol := (nativeWhitneyLensSeamCoordinatesTarget_holds.1 side).2.1
  have hP : IsOpen (nativeEdgeStrip η δ) := isOpen_Ioo.prod isOpen_Ioo
  have he : (H ∘ seamEdgeChart side) =ᶠ[𝓝 p] S := by
    filter_upwards [hP.mem_nhds hp] with a ha
    exact (hPaste ⟨a,ha,rfl⟩).trans (congrArg S (hInvol a))
  have hz : z ∈ U := hSub ⟨p,hp,rfl⟩
  have hmd := (hSmooth.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hF := (edge_change_deriv side p).hasMFDerivAt
  have hGerm : mfderiv planeModel JFour (H ∘ seamEdgeChart side) p =
      mfderiv planeModel JFour S p := he.mfderiv_eq
  have heq := hGerm.symm.trans (mfderiv_comp p hmd hF.mdifferentiableAt)
  rw [hF.mfderiv] at heq
  exact ⟨he,heq,by rw [heq]; exact range_comp_surjective _ _ (edge_change_bijective side p).2⟩

/-- The injected horizontal derivative in the actual tube is the tangent
derivative of the literal sphere read, including the cutoff extension's germ. -/
theorem sheet_tube_actual_derivative {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {f : C(Sphere2,X)} {χ : NativeChart} {γ : ℝ → ℂ} {δ r : ℝ} {V : Set X}
    (N : SheetTube f χ γ δ r V) {u : ℂ} (hu : u ∈ N.base) :
    let D := mfderiv IPlane JFour N.extension.map u
    let F := mfderiv TubeModel JFour N.chart (u,0)
    let L := (mfderiv SphereModel JFour f (χ.e.symm u)).range
    Injective D ∧ D.range = L ∧ (∀ v : ℂ, D v = F (v,0)) ∧
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (mfderiv JFour TubeModel N.chart.symm (sheetRead f χ u))).ker = L ∧
    D = (mfderiv SphereModel JFour f (χ.e.symm u)).comp
      (mfderiv IPlane SphereModel χ.e.symm u) := by
  let hor : ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)
  have hSrc : (u,0) ∈ N.chart.source := by
    rw [N.source_eq]
    exact ⟨hu,mem_ball_self N.radius_pos⟩
  have hEq := N.extension.agrees_near_disk (ball_subset_closedBall (N.base_in_disk hu))
  have hChartEq : (N.chart ∘ hor) =ᶠ[𝓝 u] N.extension.map := by
    filter_upwards [N.open_base.mem_nhds hu] with v hv
    exact (N.axis v hv).1.trans
      (N.extension.agrees_on_disk (ball_subset_closedBall (N.base_in_disk hv))).symm
  have hF := N.chart.mdifferentiableAt (by simp) hSrc
  have hHor : HasMFDerivAt IPlane TubeModel hor u hor := hor.hasFDerivAt.hasMFDerivAt
  have hComp := mfderiv_comp u hF hHor.mdifferentiableAt
  have hComp' : mfderiv IPlane JFour N.extension.map u =
      (mfderiv TubeModel JFour N.chart (u,0)).comp hor := by
    have hEqGerm : mfderiv IPlane JFour (N.chart ∘ hor) u =
        mfderiv IPlane JFour N.extension.map u := hChartEq.mfderiv_eq
    rw [← hEqGerm, hComp, hHor.mfderiv]
    rfl
  have hIn : (mfderiv TubeModel JFour N.chart (u,0)).IsInvertible :=
    (N.chart.isLocalDiffeomorphAt TubeModel JFour ∞ hSrc).isInvertible_mfderiv (by simp)
  have hRank : Injective (mfderiv IPlane JFour N.extension.map u) := by
    rw [hComp']
    exact hIn.injective.comp (fun x y h => congrArg Prod.fst h)
  have huT : u ∈ χ.e.target := by rw [χ.target_eq]; exact mem_univ _
  have hs : χ.e.symm u ∈ χ.e.source := χ.e.map_target huT
  have hNative : f =ᶠ[𝓝 (χ.e.symm u)] (sheetRead f χ ∘ χ.e) := by
    filter_upwards [χ.e.open_source.mem_nhds hs] with x hx
    change f x = f (χ.e.symm (χ.e x))
    exact congrArg f (χ.e.left_inv hx).symm
  have hSmooth := (N.literal_sheet_smooth.contMDiffAt (N.open_base.mem_nhds hu)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt SphereModel JFour f (χ.e.symm u) := by
    have hs' : χ.e (χ.e.symm u) = u := χ.e.right_inv huT
    have hS : MDifferentiableAt IPlane JFour (sheetRead f χ) (χ.e (χ.e.symm u)) :=
      hs'.symm ▸ hSmooth
    exact (hS.comp (χ.e.symm u) (χ.e.mdifferentiableAt (by simp) hs)).congr_of_eventuallyEq hNative
  have he := mfderiv_comp u hf (χ.e.symm.mdifferentiableAt (by simp) huT)
  have heInv :=
    (χ.e.symm.isLocalDiffeomorphAt IPlane SphereModel ∞ huT).isInvertible_mfderiv (by simp)
  have hE : mfderiv IPlane JFour N.extension.map u =
      mfderiv IPlane JFour (sheetRead f χ) u := hEq.mfderiv_eq
  have hChain := hE.trans (show mfderiv IPlane JFour (sheetRead f χ) u = _
    from he)
  have hRange : (mfderiv IPlane JFour N.extension.map u).range =
      (mfderiv SphereModel JFour f (χ.e.symm u)).range := by
    rw [hChain]
    exact range_comp_surjective _ _ heInv.surjective
  refine ⟨hRank,hRange,fun v => DFunLike.congr_fun hComp' v,?_,hChain⟩
  rw [←hRange,hEq.mfderiv_eq]
  ext v
  exact N.kernel u hu v

/-- A positive quarter turn in the actual complex coordinates has positive determinant. -/
theorem actual_quarter_turn_det (v : ℂ) (hv : v ≠ 0) :
    0 < v.re * (Complex.I * v).im - v.im * (Complex.I * v).re := by
  have h : v.re * (Complex.I * v).im - v.im * (Complex.I * v).re = Complex.normSq v := by
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  rw [h]
  exact Complex.normSq_pos.mpr hv

end Poincare4D.H3.OriginalNativeLens
