import Poincare4D.CapDomeChart
import Poincare4D.CocoreCylinderCoordinates

/-! Parameter-preserving cylinder coordinates for the independent radial
body, carrying the entire spherical dome disk onto the complete upper face.
The marked comparison is constructed by the proved spherical disk extension. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardCapAttachment
open Set Metric Topology unitInterval
open StandardDottedComplement
abbrev E2 := CocoreFlatFaceChart.E2

theorem closedDisk_subset_domeDomain {ε r:ℝ} (hr:0<r) (hεr:ε^2+r^2<1) :
    closedBall (0:ℂ) r⊆domeDomain ε := by
  intro w hw
  have hn:=mem_closedBall_zero_iff.mp hw
  change ε^2+‖w‖^2<1
  nlinarith [norm_nonneg w]

/-- Ordered real coordinates for the actual dome chart. -/
def chart {ε:ℝ} (hε:0<ε) (hε1:ε<1) : OpenPartialHomeomorph E2 S2 :=
  CocoreFlatFaceChart.planeCoordinates.symm.toHomeomorph.transOpenPartialHomeomorph
    (complexChart hε hε1)

@[simp] theorem chart_apply {ε:ℝ} (hε:0<ε) (hε1:ε<1) (x:E2) :
    chart hε hε1 x=complexChart hε hε1 (CocoreFlatFaceChart.planeCoordinates.symm x) := rfl

theorem chart_source {ε:ℝ} (hε:0<ε) (hε1:ε<1) :
    (chart hε hε1).source=CocoreFlatFaceChart.planeCoordinates.symm ⁻¹' domeDomain ε := by
  change CocoreFlatFaceChart.planeCoordinates.symm ⁻¹'
    (complexChart hε hε1).source=_
  rw [complexChart_source]

theorem closedBall_subset_chart_source {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) : closedBall (0:E2) r⊆(chart hε hε1).source := by
  rw [chart_source]
  intro x hx
  apply closedDisk_subset_domeDomain hr hεr
  rw [mem_closedBall_zero_iff,CocoreFlatFaceChart.planeCoordinates.symm.norm_map]
  exact mem_closedBall_zero_iff.mp hx

theorem chart_ne_pole {ε:ℝ} (hε:0<ε) (hε1:ε<1) (x:E2)
    (hx:x∈(chart hε hε1).source) : chart hε hε1 x≠pole hε hε1 := by
  have hw:CocoreFlatFaceChart.planeCoordinates.symm x∈domeDomain ε:=by
    rwa [chart_source] at hx
  rw [chart_apply,complexChart_apply hε hε1 ⟨_,hw⟩]
  exact domeSphere_ne_pole hε hε1 _

/-- The entire original complex disk on the spherical face of the cap. -/
def domeDisk {ε r:ℝ} (hε:0<ε) (hr:0<r) (hεr:ε^2+r^2<1) :
    C(closedBall (0:ℂ) r,radialBody ε) where
  toFun w:=⟨(Real.sqrt (1-‖(w:ℂ)‖^2),(w:ℂ)),by
    have hw: (w:ℂ)∈domeDomain ε:=closedDisk_subset_domeDomain hr hεr w.property
    refine ⟨(domePoint_height hε hw).le,?_⟩
    have hnonneg:0≤1-‖(w:ℂ)‖^2:=by
      change ε^2+‖(w:ℂ)‖^2<1 at hw
      nlinarith [sq_nonneg ε]
    rw [Real.sq_sqrt hnonneg]
    linarith⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    fun_prop

@[simp] theorem domeDisk_value {ε r:ℝ} (hε:0<ε) (hr:0<r) (hεr:ε^2+r^2<1)
    (w:closedBall (0:ℂ) r) :
    ((domeDisk hε hr hεr w).val : ℝ × ℂ)=(Real.sqrt (1-‖(w:ℂ)‖^2),(w:ℂ)) := rfl

/-- Every closed-disk parameter agrees in the actual sphere chart, including
its complete boundary circle. -/
theorem chart_domeDisk {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) (w:closedBall (0:ℂ) r) :
    (chart hε hε1 (CocoreFlatFaceChart.planeCoordinates (w:ℂ)):E3)=
      (radialBodyBall hε hε1 (domeDisk hε hr hεr w):E3) := by
  have hw:(w:ℂ)∈domeDomain ε:=closedDisk_subset_domeDomain hr hεr w.property
  rw [chart_apply,CocoreFlatFaceChart.planeCoordinates.symm_apply_apply,
    complexChart_apply hε hε1 ⟨_,hw⟩]
  rfl

theorem exists_ballComparison {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) :
    ∃J:closedBall (0:E3) 1≃ₜclosedBall (0:E3) 1,
      ∀w:closedBall (0:ℂ) r,
        J (radialBodyBall hε hε1 (domeDisk hε hr hεr w))=
          CocoreBall.homeomorph (CocoreFlatFaceChart.upperFace hr w).val := by
  obtain ⟨J,hJ,_⟩:=SphereDiskExtension.exists_ball_homeomorph_between_charts
    (pole hε hε1) CocoreFlatFaceChart.lowerPole
    (chart hε hε1) (CocoreFlatFaceChart.chart hr) hr
    (closedBall_subset_chart_source hε hε1 hr hεr)
    (CocoreFlatFaceChart.closedBall_subset_chart_source hr)
    (fun x hx=>chart_ne_pole hε hε1 x (closedBall_subset_chart_source hε hε1 hr hεr hx))
    (by
      intro x _ h
      exact CocoreFlatFaceChart.sphereChart_ne_lowerPole hr x
        ((CocoreFlatFaceChart.chart_apply hr x).symm.trans h))
  refine ⟨J,fun w=>?_⟩
  let x:E2:=CocoreFlatFaceChart.planeCoordinates (w:ℂ)
  have hx:x∈closedBall (0:E2) r:=by
    rw [mem_closedBall_zero_iff,CocoreFlatFaceChart.planeCoordinates.norm_map]
    exact mem_closedBall_zero_iff.mp w.property
  have he:(⟨chart hε hε1 x,sphere_subset_closedBall (chart hε hε1 x).property⟩:
      closedBall (0:E3) 1)=radialBodyBall hε hε1 (domeDisk hε hr hεr w) :=
    Subtype.ext (chart_domeDisk hε hε1 hr hεr w)
  have hf:(⟨CocoreFlatFaceChart.chart hr x,
      sphere_subset_closedBall (CocoreFlatFaceChart.chart hr x).property⟩:closedBall (0:E3) 1)=
      CocoreBall.homeomorph (CocoreFlatFaceChart.upperFace hr w).val := by
    apply Subtype.ext
    exact congrArg (fun p:CocoreFlatFaceChart.S2=>(p:E3))
      (CocoreFlatFaceChart.chart_closedDisk hr w)
  exact (congrArg J he).symm.trans ((hJ x hx).trans hf)

def ballComparison {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) : closedBall (0:E3) 1≃ₜclosedBall (0:E3) 1 :=
  (exists_ballComparison hε hε1 hr hεr).choose

theorem ballComparison_domeDisk {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) (w:closedBall (0:ℂ) r) :
    ballComparison hε hε1 hr hεr (radialBodyBall hε hε1 (domeDisk hε hr hεr w))=
      CocoreBall.homeomorph (CocoreFlatFaceChart.upperFace hr w).val :=
  (exists_ballComparison hε hε1 hr hεr).choose_spec w

/-- Genuine whole radial-body coordinates. The marked terminal below is
proved from the actual full disk charts, not supplied as an input field. -/
def markedCoordinates {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) : radialBody ε≃ₜI×closedBall (0:ℂ) r :=
  (((radialBodyBall hε hε1).trans (ballComparison hε hε1 hr hεr)).trans
    CocoreBall.parameterization).trans (CocoreCylinderCoordinates.homeomorph hr)

theorem markedCoordinates_domeDisk {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) (w:closedBall (0:ℂ) r) :
    markedCoordinates hε hε1 hr hεr (domeDisk hε hr hεr w)=(1,w) := by
  change CocoreCylinderCoordinates.homeomorph hr
    (CocoreBall.parameterization (ballComparison hε hε1 hr hεr
      (radialBodyBall hε hε1 (domeDisk hε hr hεr w))))=(1,w)
  rw [ballComparison_domeDisk,CocoreBall.parameterization_homeomorph]
  apply (CocoreCylinderCoordinates.homeomorph hr).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Prod.ext
  · apply Subtype.ext
    exact (CocoreCylinderCoordinates.homeomorph_symm_upper_height hr w).symm
  · apply Subtype.ext
    rfl

theorem markedCoordinates_symm_upper {ε r:ℝ} (hε:0<ε) (hε1:ε<1)
    (hr:0<r) (hεr:ε^2+r^2<1) (w:closedBall (0:ℂ) r) :
    (markedCoordinates hε hε1 hr hεr).symm (1,w)=domeDisk hε hr hεr w := by
  rw [←markedCoordinates_domeDisk hε hε1 hr hεr w,Homeomorph.symm_apply_apply]

end Poincare4D.StandardCapAttachment
