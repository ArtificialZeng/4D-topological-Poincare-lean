import OriginalResidualWhiskerLiteral
import ResidualMeridianPhase
import ResidualMarkedPhase
import ResidualDeepCapLegs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualTwoCapCompressionSphere
open DifferentialGeometry.Topology (CellBoundary)
open ActualCapCoordHemisphereIdentification (disk lowerHomeomorph upperHomeomorph)

/-- The actual three-piece source path keeps both original cap endpoints.
The two cap images cancel around the original marked annular null loop. -/
theorem originalCentralResidualPhaseNullityTarget_holds :
    originalCentralResidualPhaseNullityTarget := by
  intro T hT i
  let := lChartedSpace (ieFamily T i)
  let := lIsManifold (ieFamily T i)
  intro k β d κ δ a b c hκ hκR hκ4 hδ hδpi hProf hcol S0 hS0 x hx
  let qL := fun z : disk => (lowerHomeomorph.symm z).val
  let qU := fun z : disk => (upperHomeomorph.symm z).val
  obtain ⟨α,_hα,z,hz,D,L,U,_hD,_hLU,hLtrace,hUtrace,hLx,hLz,hUz,hUx⟩ :=
    actual_residual_deep_cap_legs T hT i k β d κ δ a b
      hκ hκR hκ4 hδ hδpi hProf hcol S0 hS0 x hx
  let H := Real.sqrt (1-((Real.sqrt 3/2)*(1-κ/2))^2)
  let ρ := fun h : ℝ => radialProfile a b h * Real.sqrt (1-h^2)
  obtain ⟨hLow,hHigh,hρcont,hρband,hρneg,hρpos,_hρmid,_hρinner⟩ :=
    actual_residual_meridian_radius κ δ a b hκ hκ4 hProf
  obtain ⟨Φ,_hΦformula,hΦneg,hΦpos,hΦgeom⟩ :=
    actual_residual_meridian_phase κ δ a b hκ hκ4 hProf α
  obtain ⟨lat,_hlat,_hlatcoord,hCuts⟩ := actual_residual_meridian_latitude α
  obtain ⟨_hCutLow,_hCutHigh,zLat,hzLat,_hLatLow,_hLatHigh,P0,hP0⟩ :=
    hCuts κ hκ hκ4
  have hzEq : z=zLat := Subtype.ext (hz.trans hzLat.symm)
  let V : Path (qL z) (qU z) :=
    P0.cast (congrArg qL hzEq) (congrArg qU hzEq)
  let height : C(unitInterval,ℝ) :=
    ⟨fun t => (1-(t:ℝ))*(-H)+(t:ℝ)*H,by fun_prop⟩
  have hHeight0 : height 0 = -H := by simp [height]
  have hHeight1 : height 1 = H := by simp [height]
  have hHeightBand (t : unitInterval) : |height t|≤H := by
    change |(1-(t:ℝ))*(-H)+(t:ℝ)*H|≤H
    apply abs_le.mpr
    constructor <;> nlinarith [t.property.1,t.property.2]
  let R : C(unitInterval,ℝ) := ⟨fun t => ρ (height t),hρcont.comp height.continuous⟩
  let Ψ : C(unitInterval,ℝ) := Φ.comp height
  have hR0 : R 0=1-κ/2 := by
    change ρ (height 0)=_
    rw [hHeight0]
    exact hρneg
  have hR1 : R 1=1-κ/2 := by
    change ρ (height 1)=_
    rw [hHeight1]
    exact hρpos
  have hΨ0 : Ψ 0=0 := by
    change Φ (height 0)=_
    rw [hHeight0]
    exact hΦneg
  have hΨ1 : Ψ 1=2*Real.pi := by
    change Φ (height 1)=_
    rw [hHeight1]
    exact hΦpos
  obtain ⟨Q,hQtrace,hQnull⟩ :=
    actual_residual_marked_phase T hT i k α β R Ψ
      (fun t => ((hρband (height t) (hHeightBand t)).2).trans hκR)
      (hR0.trans hR1.symm) hΨ0 hΨ1
  have hConnector (t : unitInterval) :
      S0 (V t)=c (R t • (α:ℂ),(β:ℂ)*phase (Ψ t)) := by
    change S0 (P0 t)=_
    rw [hS0]
    obtain ⟨_hh,_hLat,hsh,hsxy⟩ := hP0 t
    have hp : |CompressionSphere.sh (P0 t)|≤H := by
      rw [hsh]
      exact hHeightBand t
    have hc : CompressionSphere.sxy (P0 t)=
        Real.sqrt (1-(CompressionSphere.sh (P0 t))^2) • (α:ℂ) := by
      rw [hsh]
      exact hsxy
    have he := hΦgeom T hT i k β d (P0 t) hp hc
    rw [hsh] at he
    exact he
  have hr : 0<1-κ/2 := by linarith
  have hznorm : ‖z.val‖=1-κ/2 := by
    rw [hz,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  have hcolz : |‖z.val‖-1|<κ := by
    rw [hznorm,abs_of_nonpos (by linarith : 1-κ/2-1≤0)]
    linarith
  have hBase : d z.val=c (R 0 • (α:ℂ),(β:ℂ)) := by
    rw [hcol z.val hcolz,hz,hR0]
  let A : Path (d x.val) (d z.val) :=
    (L.map S0.continuous).cast hLx.symm hLz.symm
  let B : Path (d z.val) (d z.val) :=
    (V.map S0.continuous).cast hLz.symm hUz.symm
  let A' : Path (d z.val) (d x.val) :=
    (U.map S0.continuous).cast hUz.symm hUx.symm
  have hBq : B=Q.cast hBase hBase := by
    apply Path.ext
    funext t
    change S0 (V t)=Q t
    exact (hConnector t).trans (hQtrace t).symm
  have hBnull : B.Homotopic (Path.refl (d z.val)) := by
    have hrfl : (Path.refl (c (R 0 • (α:ℂ),(β:ℂ)))).cast hBase hBase =
        Path.refl (d z.val) := by
      apply Path.ext
      funext t
      exact hBase.symm
    rw [hBq]
    have hc := hQnull.pathCast hBase hBase
    change (Q.cast hBase hBase).Homotopic
      ((Path.refl (c (R 0 • (α:ℂ),(β:ℂ)))).cast hBase hBase) at hc
    rwa [hrfl] at hc
  have hrev : A'=A.symm := by
    apply Path.ext
    funext t
    change S0 (U t)=S0 (L (unitInterval.symm t))
    rw [hUtrace t,hLtrace (unitInterval.symm t)]
    simp only [unitInterval.coe_symm_eq,sub_sub_cancel]
  let P : Path (qL x) (qU x) := (L.trans V).trans U
  refine ⟨hLx,hUx,P,?_⟩
  change ((P.map S0.continuous).cast hLx.symm hUx.symm).Homotopic _
  simp only [P,Path.map_trans]
  rw [Path.cast_trans ((L.map S0.continuous).trans (V.map S0.continuous))
      (U.map S0.continuous) hLx.symm hUz.symm hUx.symm,
    Path.cast_trans (L.map S0.continuous) (V.map S0.continuous)
      hLx.symm hLz.symm hUz.symm]
  change ((A.trans B).trans A').Homotopic (Path.refl (d x.val))
  rw [hrev]
  have hAB : (A.trans B).Homotopic A :=
    ((Path.Homotopic.refl A).hcomp hBnull).trans (Path.Homotopic.trans_refl A)
  exact (hAB.hcomp (Path.Homotopic.refl A.symm)).trans (Path.Homotopic.trans_symm A)

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.originalCentralResidualPhaseNullityTarget_holds
