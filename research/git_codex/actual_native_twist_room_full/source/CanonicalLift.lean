import NativeChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion WholeWhitneyCollar ActualNativeTwistRoom
open NormalTubeParallelTransversality ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

def sheetInsert (p : Plane) : Four := ![p.1,p.2,0,0]
def sheetInsertDerivative : Plane →L[ℝ] Four := ContinuousLinearMap.pi
  ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ,0,0]

theorem sheetInsert_hasFDerivAt (p : Plane) : HasFDerivAt sheetInsert sheetInsertDerivative p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasFDerivAt_fst
  · exact hasFDerivAt_snd
  · exact hasFDerivAt_const (0:ℝ) p
  · exact hasFDerivAt_const (0:ℝ) p

theorem sheetInsert_smooth : ContMDiff planeModel sourceModel ∞ sheetInsert := by
  apply ContDiff.contMDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [sheetInsert] <;> fun_prop

theorem sheetInsert_vertical (p : Plane) : mfderiv planeModel sourceModel sheetInsert p (0,1)=![0,1,0,0] := by
  rw [mfderiv_eq_fderiv,(sheetInsert_hasFDerivAt p).fderiv]
  change (sheetInsertDerivative (0,1) : Four)=![0,1,0,0]
  ext i
  fin_cases i <;> simp [sheetInsertDerivative]

theorem ambient_tangent_transport {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {x y : X} (h : x=y) (v : TangentSpace JFour x) :
    Eq.ndrec (motive:=fun z=>TangentSpace JFour z) v h=v := by cases h;rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (a : NormalBall r) {γ : ℝ → CellBoundary 3} (R : SphereRoom γ)

/-- Chain rule on the actual open sheet germ, retaining the specified native field. -/
theorem canonical_lift_from_sheet (Phi : OpenPartialHomeomorph Four X)
    (hsm : ContMDiffOn sourceModel JFour ∞ Phi Phi.source)
    (d : ℝ) (hd : 0<d) (hdR : d≤R.delta) (hb : box d⊆Phi.source)
    (hv : ∀ t v, |t-1/2|<d → |v|<d → Phi ![t,v,0,0]=normalSlice O T a (R.chart (t,v)))
    (t : ℝ) (ht : |t-1/2|<d) :
    ∃ h : Phi ![t,0,0,0]=normalSlice O T a (γ t),
      h ▸ mfderiv sourceModel JFour Phi ![t,0,0,0] ![0,1,0,0]=lowerNativeLift O T a γ R.normal t := by
  let p : Plane := (t,0)
  have hpbox : sheetInsert p∈box d := by
    change |t-1/2|<d ∧ |(0:ℝ)|<d ∧ |(0:ℝ)|<d ∧ |(0:ℝ)|<d
    exact ⟨ht,by simpa using hd,by simpa using hd,by simpa using hd⟩
  have hpPhi := hb hpbox
  have hpR : p∈R.chart.source := R.source_box t 0 (ht.trans_le hdR) (by simpa using R.positive)
  have hval : Phi (sheetInsert p)=normalSlice O T a (γ t) :=
    (hv t 0 ht (by simpa using hd)).trans (congrArg (normalSlice O T a) (R.axis t (ht.trans_le hdR)))
  refine ⟨hval,?_⟩
  have hPm := ((hsm _ hpPhi).contMDiffAt (Phi.open_source.mem_nhds hpPhi)).mdifferentiableAt (by simp)
  have hRm := ((R.smooth _ hpR).contMDiffAt (R.chart.open_source.mem_nhds hpR)).mdifferentiableAt (by simp)
  have hNm := (normalSlice_smooth O T a).mdifferentiableAt (x:=R.chart p) (by simp)
  have hcP := mfderiv_comp p hPm (sheetInsert_smooth.mdifferentiableAt (by simp))
  have hcR := mfderiv_comp p hNm hRm
  have hU : IsOpen {z : Plane | |z.1-1/2|<d ∧ |z.2|<d} :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have heq : (Phi ∘ sheetInsert) =ᶠ[𝓝 p] (normalSlice O T a ∘ R.chart) := by
    filter_upwards [hU.mem_nhds (show p∈{z : Plane | |z.1-1/2|<d ∧ |z.2|<d} by exact ⟨ht,by simpa [p] using hd⟩)] with z hz
    exact hv z.1 z.2 hz.1 hz.2
  have he := heq.mfderiv_eq (I:=planeModel) (I':=JFour)
  have he1 := DFunLike.congr_fun he (0,1)
  have hp1 := DFunLike.congr_fun hcP (0,1)
  have hr1 := DFunLike.congr_fun hcR (0,1)
  change mfderiv planeModel JFour (Phi ∘ sheetInsert) p (0,1)=
    mfderiv sourceModel JFour Phi (sheetInsert p) (mfderiv planeModel sourceModel sheetInsert p (0,1)) at hp1
  rw [sheetInsert_vertical] at hp1
  change mfderiv planeModel JFour (Phi ∘ sheetInsert) p (0,1)=
    mfderiv planeModel JFour (normalSlice O T a ∘ R.chart) p (0,1) at he1
  change mfderiv planeModel JFour (normalSlice O T a ∘ R.chart) p (0,1)=
    mfderiv sphereModel JFour (normalSlice O T a) (R.chart p) (mfderiv planeModel sphereModel R.chart p (0,1)) at hr1
  obtain ⟨haxis,hvertical⟩ := R.transverse t (ht.trans_le hdR)
  have hvec : mfderiv planeModel sphereModel R.chart p (0,1)=R.normal t := by
    exact (ActualNativeTwistRoom.tangent_transport haxis _).symm.trans hvertical
  have hD : mfderiv sourceModel JFour Phi (sheetInsert p) ![0,1,0,0]=lowerNativeLift O T a γ R.normal t := by
    rw [←hp1,he1,hr1,hvec]
    change mfderiv sphereModel JFour (normalSlice O T a) (R.chart (t,0)) (R.normal t)=_
    rw [haxis]
    rfl
  change Eq.ndrec (motive:=fun z=>TangentSpace JFour z)
    (mfderiv sourceModel JFour Phi (sheetInsert p) ![0,1,0,0]) hval=lowerNativeLift O T a γ R.normal t
  exact (ambient_tangent_transport hval _).trans hD
end Poincare4D.ActualNativeTwistRoomFull
