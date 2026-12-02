import H1I3AttachingTipUpperNormals
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3RelativeNormal
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p : W U}
  {G : Set (W U)}

abbrev tipOpen : Set ℝ := Ioo (-1/8) (1/8)

def signedTipRadial (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) (x : ℝ) :
    TangentSpace nativeModel (tipStrip C v first (x,0)) :=
  mfderivWithin 𝓘(ℝ,ℝ × ℝ) nativeModel (tipStrip C v first) (tipStripDomain C) (x,0) (0,1)

theorem signedTipRadial_smooth (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) :
    ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
      (fun x => (⟨tipStrip C v first (x,0),signedTipRadial C v first x⟩ :
        TangentBundle nativeModel (W U))) tipOpen := by
  let I := 𝓘(ℝ,ℝ × ℝ)
  let lift (a : ℝ × ℝ) : TangentBundle I (ℝ × ℝ) := ⟨a,(0,1)⟩
  have hV : ContMDiff I I.tangent ∞ lift :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hLift : ContMDiff 𝓘(ℝ) I.tangent ∞ (fun x : ℝ => lift (x,0)) :=
    hV.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hd := (tipStrip_smooth C hv first).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (tipStripDomain_uniqueMDiff C)
  exact hd.comp hLift.contMDiffOn (fun x hx =>
    show (x,0) ∈ tipStripDomain C from
      ⟨Ioo_subset_Icc_self hx,le_rfl,by linarith [C.depth_pos]⟩)

private def horizontal : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod 0

private def vertical : ℝ →L[ℝ] ℝ × ℝ :=
  (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

theorem signedTipRadial_transverse (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {x : ℝ} (hx : x ∈ tipOpen) :
    signedTipRadial C v first x ∉ LinearMap.range
      (mfderiv 𝓘(ℝ) nativeModel (fun t => tipStrip C v first (t,0)) x).toLinearMap := by
  let J := tipOpen
  let Q := tipStripDomain C
  let g (t : ℝ) : ℝ × ℝ := (t,0)
  let f := tipStrip C v first
  have hm : MapsTo g J Q := fun t ht =>
    ⟨Ioo_subset_Icc_self ht,le_rfl,by linarith [C.depth_pos]⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) J x := isOpen_Ioo.uniqueMDiffOn x hx
  have hg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,ℝ × ℝ) g x horizontal := by
    exact horizontal.hasFDerivAt.hasMFDerivAt
  have hf : MDifferentiableAt 𝓘(ℝ) nativeModel (f ∘ g) x :=
    (((tipStrip_smooth C hv first).comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn) hm).contMDiffAt
        (isOpen_Ioo.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc := mfderivWithin_comp x
    (((tipStrip_smooth C hv first) _ (hm hx)).mdifferentiableWithinAt (by simp))
    hg.mdifferentiableAt.mdifferentiableWithinAt hm hu
  rw [mfderivWithin_eq_mfderiv hu hf,hg.hasMFDerivWithinAt.mfderivWithin hu] at hc
  rintro ⟨a,ha⟩
  have ha' : (mfderiv 𝓘(ℝ) nativeModel (f ∘ g) x) a = signedTipRadial C v first x := ha
  rw [hc] at ha'
  have he : (a,0) = ((0,1):ℝ × ℝ) :=
    (tipStrip_rank C hv first (hm hx)) ha'
  exact zero_ne_one (congrArg Prod.snd he)

theorem signedTipRadial_inward (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {x : ℝ} (hx : x ∈ tipInterval) :
    mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (tipStrip C v first (x,0))
      (signedTipRadial C v first x) = 1 := by
  let J := Icc (0:ℝ) (C.depth/4)
  have hj : 0 < C.depth/4 := by linarith [C.depth_pos]
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,hj.le⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) J 0 := ((uniqueDiffOn_Icc hj).uniqueMDiffOn) 0 h0
  let Q := tipStripDomain C
  let g (r : ℝ) : ℝ × ℝ := (x,r)
  let f := tipStrip C v first
  have hm : MapsTo g J Q := fun r hr => ⟨hx,hr⟩
  have hg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,ℝ × ℝ) g 0 vertical := by
    have he : (fun r => (x,0)+vertical r) = g := by
      funext r
      change (x+0,0+r) = (x,r)
      simp
    rw [← he]
    exact (vertical.hasFDerivAt.const_add (x,0)).hasMFDerivAt
  have hF := (tipStrip_smooth C hv first).mdifferentiableOn (by simp) _ (hm h0)
  have hc := mfderivWithin_comp 0 hF hg.mdifferentiableAt.mdifferentiableWithinAt hm hu
  rw [hg.hasMFDerivWithinAt.mfderivWithin hu] at hc
  have hDepth := (sideDepth_smooth U s).mdifferentiableAt (by simp) (x := f (g 0))
  have hCom := mfderiv_comp_mfderivWithin 0 hDepth (hF.comp 0 hg.mdifferentiableAt.mdifferentiableWithinAt hm) hu
  rw [hc] at hCom
  have hh := tipStrip_radial_depth_derivative C hv first hx h0
  have he := hh.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu
  have he' : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) ((sideDepth U s) ∘ (f ∘ g)) J 0 =
      (1 : ℝ →L[ℝ] ℝ).smulRight 1 := he
  rw [hCom] at he'
  have e₂ : ((1 : ℝ →L[ℝ] ℝ).smulRight (1:ℝ)) 1 = 1 := by simp
  have ee := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) he'
  exact ee.trans e₂

end Poincare4D.H1.Handle.I3RelativeNormal
