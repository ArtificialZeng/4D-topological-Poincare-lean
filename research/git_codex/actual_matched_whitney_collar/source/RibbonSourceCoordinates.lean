import MatchedCollarTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open WholeWhitneyCollar PrescribedCornerImmersion

abbrev Plane := WholeWhitneyCollar.Plane

def edgeTransition (t : ℝ) : ℝ := Real.smoothTransition (3*t-1)
def edgeScale (t : ℝ) : ℝ := (1-edgeTransition t)*(1-t)+edgeTransition t*t

theorem edge_scale_zero {t : ℝ} (ht : t≤1/3) : edgeScale t=1-t := by
  unfold edgeScale edgeTransition
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem edge_scale_one {t : ℝ} (ht : 2/3≤t) : edgeScale t=t := by
  unfold edgeScale edgeTransition
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem edge_scale_pos (t : ℝ) : 0<edgeScale t := by
  by_cases h0 : t≤1/3
  · rw [edge_scale_zero h0]; linarith
  by_cases h1 : 2/3≤t
  · rw [edge_scale_one h1]; linarith
  have hθ0 := Real.smoothTransition.nonneg (3*t-1)
  have hθ1 := Real.smoothTransition.le_one (3*t-1)
  have hleft : 0≤(1-edgeTransition t)*((1-t)-1/3) := mul_nonneg (by exact sub_nonneg.mpr hθ1) (by linarith)
  have hright : 0≤edgeTransition t*(t-1/3) := mul_nonneg hθ0 (by linarith)
  dsimp [edgeScale]
  nlinarith

theorem edge_scale_smooth : ContDiff ℝ ∞ edgeScale := by
  have hθ : ContDiff ℝ ∞ edgeTransition := Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold edgeScale
  fun_prop

def lowerRibbonSource : Plane≃ₜPlane where
  toFun z := (z.2,edgeScale z.2*z.1)
  invFun z := (z.2/edgeScale z.1,z.1)
  left_inv z := by ext <;> dsimp <;> field_simp [(edge_scale_pos z.2).ne']
  right_inv z := by ext <;> dsimp <;> field_simp [(edge_scale_pos z.1).ne']
  continuous_toFun := continuous_snd.prodMk ((edge_scale_smooth.continuous.comp continuous_snd).mul continuous_fst)
  continuous_invFun := (continuous_snd.div (edge_scale_smooth.continuous.comp continuous_fst)
    (fun z=>(edge_scale_pos z.1).ne')).prodMk continuous_fst

def upperRibbonSource : Plane≃ₜPlane where
  toFun z := (z.2,z.2*(1-z.2)-edgeScale z.2*z.1)
  invFun z := ((z.1*(1-z.1)-z.2)/edgeScale z.1,z.1)
  left_inv z := by ext <;> dsimp <;> field_simp [(edge_scale_pos z.2).ne'] <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp [(edge_scale_pos z.1).ne'] <;> ring
  continuous_toFun := by
    have hs := edge_scale_smooth.continuous
    exact continuous_snd.prodMk ((continuous_snd.mul (continuous_const.sub continuous_snd)).sub
      ((hs.comp continuous_snd).mul continuous_fst))
  continuous_invFun := by
    have hs := edge_scale_smooth.continuous
    exact (((continuous_fst.mul (continuous_const.sub continuous_fst)).sub continuous_snd).div
      (hs.comp continuous_fst) (fun z=>(edge_scale_pos z.1).ne')).prodMk continuous_fst

theorem ribbon_sources_smooth :
    ContDiff ℝ ∞ (lowerRibbonSource : Plane→Plane) ∧
    ContDiff ℝ ∞ (lowerRibbonSource.symm : Plane→Plane) ∧
    ContDiff ℝ ∞ (upperRibbonSource : Plane→Plane) ∧
    ContDiff ℝ ∞ (upperRibbonSource.symm : Plane→Plane) := by
  have hs := edge_scale_smooth
  refine ⟨?_,?_,?_,?_⟩
  · change ContDiff ℝ ∞ (fun z : Plane=>(z.2,edgeScale z.2*z.1))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Plane=>(z.2/edgeScale z.1,z.1))
    exact (contDiff_snd.div (hs.comp contDiff_fst) (fun z=>(edge_scale_pos z.1).ne')).prodMk contDiff_fst
  · change ContDiff ℝ ∞ (fun z : Plane=>(z.2,z.2*(1-z.2)-edgeScale z.2*z.1))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Plane=>((z.1*(1-z.1)-z.2)/edgeScale z.1,z.1))
    exact (((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).sub contDiff_snd).div
      (hs.comp contDiff_fst) (fun z=>(edge_scale_pos z.1).ne')).prodMk contDiff_fst

private theorem smooth_homeo_rank (e : Plane≃ₜPlane) (hs : ContDiff ℝ ∞ (e : Plane→Plane))
    (hi : ContDiff ℝ ∞ (e.symm : Plane→Plane)) (z : Plane) :
    Injective (mfderiv planeModel planeModel e z) := by
  apply normed_mfderiv_injective_of_fderiv_injective
  have hd := fderiv_comp z (hi.differentiable (by simp) (x:=e z)) (hs.differentiable (by simp) (x:=z))
  have he : (e.symm : Plane→Plane) ∘ e=id := funext e.symm_apply_apply
  rw [he,fderiv_id] at hd
  have hleft : LeftInverse (fderiv ℝ e.symm (e z)) (fderiv ℝ e z) := by
    intro v
    exact (DFunLike.congr_fun hd v).symm
  exact hleft.injective

theorem ribbon_sources_rank (z : Plane) :
    Injective (mfderiv planeModel planeModel lowerRibbonSource z) ∧
    Injective (mfderiv planeModel planeModel upperRibbonSource z) :=
  ⟨smooth_homeo_rank lowerRibbonSource ribbon_sources_smooth.1 ribbon_sources_smooth.2.1 z,
   smooth_homeo_rank upperRibbonSource ribbon_sources_smooth.2.2.1 ribbon_sources_smooth.2.2.2 z⟩

theorem ribbon_sources_zero (σ t : ℝ) (ht : t≤1/3) :
    lowerRibbonSource (σ,t)=cornerSourceZero (t-σ,σ) ∧
    upperRibbonSource (σ,t)=cornerSourceZero (σ,t-σ) := by
  constructor <;> change (_,_) = (_,_) <;> rw [edge_scale_zero ht] <;> ext <;> dsimp <;> ring

theorem ribbon_sources_one (σ t : ℝ) (ht : 2/3≤t) :
    lowerRibbonSource (σ,t)=cornerSourceOne (1-t-σ,σ) ∧
    upperRibbonSource (σ,t)=cornerSourceOne (σ,1-t-σ) := by
  constructor <;> change (_,_) = (_,_) <;> rw [edge_scale_one ht] <;> ext <;> dsimp <;> ring

theorem ribbon_sources_edge (t : ℝ) :
    lowerRibbonSource (0,t)=diam t ∧ upperRibbonSource (0,t)=upper t := by
  constructor <;> simp [lowerRibbonSource,upperRibbonSource,diam,upper]

end Poincare4D.ActualMatchedWhitneyCollar
