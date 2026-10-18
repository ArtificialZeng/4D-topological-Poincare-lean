import Poincare4D.Freedman.Casson.FiniteCancellation.PeriodicNormalAction

/-! Jointly continuous, supported boundary radius changes, constructed in
the actual larger protected tube. These will match the ORIGINAL cap chords. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange
variable {δ S : ℝ}

private theorem preserves_open_ball {R : ℝ} (hSR : S<R) (e : Plane ≃ₜ Plane)
    (he : ∀z,S≤‖z‖→e z=z) {z : Plane} (hz : ‖z‖<R) : ‖e z‖<R := by
  by_contra h
  have hy : R≤‖e z‖ := le_of_not_gt h
  have heq : z=e z := e.injective (he (e z) (hSR.le.trans hy)).symm
  rw [←heq] at hy
  exact (not_le_of_gt hz) hy

private theorem inverse_fixed (hδ : 0<δ) (hδS : δ<S) (q : Ioo (0:ℝ) S)
    (z : Plane) (hz : S≤‖z‖) : (normalHomeomorph hδ hδS q).symm z=z := by
  apply (normalHomeomorph hδ hδS q).injective
  rw [Homeomorph.apply_symm_apply,normalHomeomorph_outer hδ hδS q hz]

def tubeRadiusHomeomorph (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (q : Ioo (0:ℝ) S) :
    TubeDomain negative ≃ₜ TubeDomain negative where
  toFun p := (p.1,⟨normalHomeomorph hδ hδS q (p.2:Plane),mem_ball_zero_iff.mpr
    (preserves_open_ball hSR (normalHomeomorph hδ hδS q) (fun _z hz=>normalHomeomorph_outer hδ hδS q hz)
      (mem_ball_zero_iff.mp p.2.property))⟩)
  invFun p := (p.1,⟨(normalHomeomorph hδ hδS q).symm (p.2:Plane),mem_ball_zero_iff.mpr
    (preserves_open_ball hSR (normalHomeomorph hδ hδS q).symm (inverse_fixed hδ hδS q)
      (mem_ball_zero_iff.mp p.2.property))⟩)
  left_inv _p := Prod.ext rfl (Subtype.ext ((normalHomeomorph hδ hδS q).symm_apply_apply _))
  right_inv _p := Prod.ext rfl (Subtype.ext ((normalHomeomorph hδ hδS q).apply_symm_apply _))
  continuous_toFun := continuous_fst.prodMk
    (((normalHomeomorph hδ hδS q).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    (((normalHomeomorph hδ hδS q).symm.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem continuous_tubeRadiusHomeomorph (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) :
    Continuous (fun p : Ioo (0:ℝ) S × TubeDomain negative =>
      tubeRadiusHomeomorph negative hδ hδS hSR p.1 p.2) := by
  let F : Ioo (0:ℝ) S × TubeDomain negative → Plane × Ioo (0:ℝ) S :=
    fun p=>((p.2.2:Plane),p.1)
  have hF : Continuous F :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk continuous_fst
  have hc : Continuous (fun p : Ioo (0:ℝ) S × TubeDomain negative =>
      normalHomeomorph hδ hδS p.1 (p.2.2:Plane)) :=
    Continuous.comp (f:=F) (continuous_normalHomeomorph hδ hδS) hF
  exact (continuous_fst.comp continuous_snd).prodMk (hc.subtype_mk _)

theorem continuous_tubeRadiusHomeomorph_symm (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) :
    Continuous (fun p : Ioo (0:ℝ) S × TubeDomain negative =>
      (tubeRadiusHomeomorph negative hδ hδS hSR p.1).symm p.2) := by
  let F : Ioo (0:ℝ) S × TubeDomain negative → Plane × Ioo (0:ℝ) S :=
    fun p=>((p.2.2:Plane),p.1)
  have hF : Continuous F :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk continuous_fst
  have hc : Continuous (fun p : Ioo (0:ℝ) S × TubeDomain negative =>
      (normalHomeomorph hδ hδS p.1).symm (p.2.2:Plane)) :=
    Continuous.comp (f:=F) (continuous_normalHomeomorph_symm hδ hδS) hF
  exact (continuous_fst.comp continuous_snd).prodMk (hc.subtype_mk _)

def closedTubeSupport (negative : Bool) (hSR : S<ExplicitProtectedTube.radius negative) :
    C(loopCircle × closedBall (0:Plane) S,TubeDomain negative) :=
  ⟨fun p=>(p.1,⟨p.2,mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hSR)⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

theorem tubeRadiusHomeomorph_fixed (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (q : Ioo (0:ℝ) S)
    (p : TubeDomain negative) (hp : p∉range (closedTubeSupport negative hSR)) :
    tubeRadiusHomeomorph negative hδ hδS hSR q p=p := by
  have hn : S<‖(p.2:Plane)‖ := by
    by_contra h
    exact hp ⟨(p.1,⟨p.2,mem_closedBall_zero_iff.mpr (le_of_not_gt h)⟩),rfl⟩
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact normalHomeomorph_outer hδ hδS q hn.le

theorem exists_boundaryRadiusFamily (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) :
    ∃ H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative,
      (∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
        ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hδ hδS hSR q p)) ∧
      (∀q x,x∉ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)→H q x=x) ∧
      Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => H p.1 p.2) ∧
      Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => (H p.1).symm p.2) ∧
      H ⟨δ,hδ,hδS⟩=Homeomorph.refl _ := by
  obtain ⟨H,hH,hfix,hc,hci,hid⟩ :=
    exists_homeomorph_extension_family_of_isOpenEmbedding
      (ExplicitProtectedTube.isOpenEmbedding_interiorTube negative)
      (tubeRadiusHomeomorph negative hδ hδS hSR)
      (isCompact_range (closedTubeSupport negative hSR).continuous)
      (tubeRadiusHomeomorph_fixed negative hδ hδS hSR)
      (continuous_tubeRadiusHomeomorph negative hδ hδS hSR)
      (continuous_tubeRadiusHomeomorph_symm negative hδ hδS hSR)
  refine ⟨H,hH,hfix,hc,hci,hid _ ?_⟩
  apply Homeomorph.ext
  intro p
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalHomeomorph hδ hδS ⟨δ,hδ,hδS⟩ (p.2:Plane)=(p.2:Plane)
    rw [normalHomeomorph_identity]
    rfl

private theorem normalHomeomorph_im_zero (hδ : 0<δ) (hδS : δ<S)
    (q : Ioo (0:ℝ) S) (z : Plane) (hz : z.im=0) :
    (normalHomeomorph hδ hδS q z).im=0 := by
  change (radialStretch S (slope δ q)⁻¹
    (radialStretch (q:ℝ) (slope δ q/ratio δ q) (ratio δ q • z))).im=0
  simp only [radialStretch,Complex.smul_im,hz,smul_zero]

private theorem normalHomeomorph_symm_im_zero (hδ : 0<δ) (hδS : δ<S)
    (q : Ioo (0:ℝ) S) (z : Plane) (hz : z.im=0) :
    ((normalHomeomorph hδ hδS q).symm z).im=0 := by
  change ((ratio δ q)⁻¹ • radialStretch (q:ℝ) (slope δ q/ratio δ q)⁻¹
    (radialStretch S ((slope δ q)⁻¹)⁻¹ z)).im=0
  simp only [radialStretch,Complex.smul_im,hz,smul_zero]

theorem normalHomeomorph_im_zero_iff (hδ : 0<δ) (hδS : δ<S)
    (q : Ioo (0:ℝ) S) (z : Plane) :
    (normalHomeomorph hδ hδS q z).im=0 ↔ z.im=0 := by
  constructor
  · intro h
    have hh := normalHomeomorph_symm_im_zero hδ hδS q _ h
    rwa [Homeomorph.symm_apply_apply] at hh
  · exact normalHomeomorph_im_zero hδ hδS q z

theorem normalHomeomorph_norm_le (hδ : 0<δ) (hδS : δ<S)
    (q : Ioo (0:ℝ) S) (z : Plane) (hz : ‖z‖≤S) :
    ‖normalHomeomorph hδ hδS q z‖≤S := by
  by_contra h
  have hbig : S<‖normalHomeomorph hδ hδS q z‖ := lt_of_not_ge h
  have heq : z=normalHomeomorph hδ hδS q z :=
    (normalHomeomorph hδ hδS q).injective
      (normalHomeomorph_outer hδ hδS q hbig.le).symm
  rw [←heq] at hbig
  exact (not_lt_of_ge hz) hbig

theorem boundaryRadius_surface_iff (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (hstrip : S≤GeneratorOutsideRibbon.radius)
    (H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative)
    (hH : ∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
      ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hδ hδS hSR q p))
    (hfix : ∀q x,x∉ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)→H q x=x)
    (q : Ioo (0:ℝ) S) (x : BoundarySpace negative) :
    ((H q x : BoundarySpace negative) : Space negative)∈GeneratorSeifertSurface.surfaceSet negative ↔
      (x : Space negative)∈GeneratorSeifertSurface.surfaceSet negative := by
  by_cases hx : x∈ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)
  · obtain ⟨p,⟨a,rfl⟩,rfl⟩ := hx
    rw [hH]
    let z : Plane := a.2
    have hz : ‖z‖≤S := mem_closedBall_zero_iff.mp a.2.property
    let z' : closedBall (0:Plane) S :=
      ⟨normalHomeomorph hδ hδS q z,mem_closedBall_zero_iff.mpr (normalHomeomorph_norm_le hδ hδS q z hz)⟩
    have hold := GeneratorSeifertSurface.restrictedTube_mem_surfaceSet_iff negative hSR hstrip a
    have hnew := GeneratorSeifertSurface.restrictedTube_mem_surfaceSet_iff negative hSR hstrip (a.1,z')
    change (restrictedTube negative hSR (a.1,z')∈GeneratorSeifertSurface.surfaceSet negative) ↔
      (restrictedTube negative hSR a∈GeneratorSeifertSurface.surfaceSet negative)
    rw [hold,hnew]
    exact normalHomeomorph_im_zero_iff hδ hδS q z
  · rw [hfix q x hx]

theorem exists_pagePreserving_boundaryRadiusFamily (negative : Bool) (hδ : 0<δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (hstrip : S≤GeneratorOutsideRibbon.radius) :
    ∃ H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative,
      (∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
        ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hδ hδS hSR q p)) ∧
      (∀q x,x∉ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)→H q x=x) ∧
      Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => H p.1 p.2) ∧
      Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => (H p.1).symm p.2) ∧
      H ⟨δ,hδ,hδS⟩=Homeomorph.refl _ ∧
      ∀q x,((H q x : BoundarySpace negative) : Space negative)∈GeneratorSeifertSurface.surfaceSet negative ↔
        (x : Space negative)∈GeneratorSeifertSurface.surfaceSet negative := by
  obtain ⟨H,hH,hfix,hc,hci,hid⟩ := exists_boundaryRadiusFamily negative hδ hδS hSR
  exact ⟨H,hH,hfix,hc,hci,hid,boundaryRadius_surface_iff negative hδ hδS hSR hstrip H hH hfix⟩

end Poincare4D.CassonNormalProduct
