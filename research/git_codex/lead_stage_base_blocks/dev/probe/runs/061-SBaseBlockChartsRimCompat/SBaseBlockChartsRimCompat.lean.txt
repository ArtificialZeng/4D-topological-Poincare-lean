import SBaseBlockChartsRim

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open SmoothStageLead (H4 Compat argNear)
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteKinkPorts (outerRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ}

theorem argNear_smul_pos (c : ℝ) {r : ℝ} (hr : 0<r) (z : ℂ) : argNear c (r • z)=argNear c z := by
  unfold argNear
  rw [Complex.real_smul,mul_assoc,Complex.arg_real_mul _ hr]

theorem smul_slit_iff {r : ℝ} (hr : 0<r) (z : ℂ) : r • z∈Complex.slitPlane ↔ z∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.mem_slitPlane_iff]
  simp only [Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  simp only [mul_pos_iff_of_pos_left hr,mul_ne_zero_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr h.2
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨ne_of_gt hr,h⟩

def rimTransition (α β γ δ : ℝ) (y : E4) : E4 :=
  !₂[y 0,y 1,argNear γ (ThreeStageSmoothAtlas.expI (α+y 2))-γ,
    argNear δ (ThreeStageSmoothAtlas.expI (β+y 3))-δ]

theorem rim_transition_coordinates (η α β γ δ : ℝ) (hη : η<1/16) (u : rimDomain η) :
    rimG n γ δ (rimF n α β u.val.val)=rimTransition α β γ δ u.val.val := by
  have hr1 : 0<outerRadius n-(rimDepths u).1 := by linarith [u.property.1,radius_ge_four n]
  have hr2 : 0<normalRadius-(rimDepths u).2 := by norm_num [normalRadius] at *;linarith [u.property.2.1]
  have hn1 : ‖(rimF n α β u.val.val).1‖=outerRadius n-(rimDepths u).1 := by
    rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    change ‖outerRadius n-(rimDepths u).1‖=_
    exact Real.norm_of_nonneg hr1.le
  have hn2 : ‖(rimF n α β u.val.val).2‖=normalRadius-(rimDepths u).2 := by
    rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    change ‖normalRadius-(rimDepths u).2‖=_
    exact Real.norm_of_nonneg hr2.le
  ext i
  fin_cases i
  · change 2*(outerRadius n-‖(rimF n α β u.val.val).1‖)*(normalRadius-‖(rimF n α β u.val.val).2‖)=u.val.val 0
    rw [hn1,hn2,sub_sub_cancel,sub_sub_cancel]
    exact (rimDepths_inverse u).1
  · change (outerRadius n-‖(rimF n α β u.val.val).1‖)^2-(normalRadius-‖(rimF n α β u.val.val).2‖)^2=u.val.val 1
    rw [hn1,hn2,sub_sub_cancel,sub_sub_cancel]
    exact (rimDepths_inverse u).2
  · change argNear γ ((outerRadius n-(rimDepths u).1) • ThreeStageSmoothAtlas.expI (α+u.val.val 2))-γ=_
    rw [argNear_smul_pos γ hr1]
    rfl
  · change argNear δ ((normalRadius-(rimDepths u).2) • ThreeStageSmoothAtlas.expI (β+u.val.val 3))-δ=_
    rw [argNear_smul_pos δ hr2]
    rfl

theorem rim_transition_smooth (sign : Fin n → Bool) (η κ α β γ δ : ℝ)
    (hη0 : 0<η) (hκ0 : 0<κ) (hη : η<1/16) (hκ : κ<1/16) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((rootRimChart sign η α β hη0 hη).symm ≫ₕ rootRimChart sign κ γ δ hκ0 hκ) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((rootRimChart sign η α β hη0 hη).symm ≫ₕ rootRimChart sign κ γ δ hκ0 hκ).source ∩ range (𝓡∂ 4)) := by
  let e := rootRimChart sign η α β hη0 hη
  let e' := rootRimChart sign κ γ δ hκ0 hκ
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)
  have hs : ContDiffOn ℝ ∞ (rimTransition α β γ δ) S := by
    intro y hy
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    let u : rimDomain η := ⟨(𝓡∂ 4).symm y,by rw [← (rootRimChart_topology sign η α β hη0 hη).1];exact hu.1⟩
    obtain ⟨o,ho,hx⟩ := rim_inverse sign η α β hη0 hη _ hu.1
    have hos : FiniteKinkPlumbing.outsideInclusion sign o∈e'.source := by rw [← hx];exact hu.2
    let v : rimDomain κ := ⟨e' (FiniteKinkPlumbing.outsideInclusion sign o),by
      rw [← (rootRimChart_topology sign κ γ δ hκ0 hκ).1];exact e'.map_source hos⟩
    have hcoords : rimF n α β u.val.val=rimF n γ δ v.val.val :=
      ho.symm.trans (outside_inverse_info sign e' _ (rim_inverse sign κ γ δ hκ0 hκ) o hos)
    have hr1 : 0<outerRadius n-(rimDepths u).1 := by linarith [u.property.1,radius_ge_four n]
    have hr2 : 0<normalRadius-(rimDepths u).2 := by norm_num [normalRadius] at *;linarith [u.property.2.1]
    have hv1 : 0<outerRadius n-(rimDepths v).1 := by linarith [v.property.1,radius_ge_four n]
    have hv2 : 0<normalRadius-(rimDepths v).2 := by norm_num [normalRadius] at *;linarith [v.property.2.1]
    have hslit1 : (rimF n α β u.val.val).1*(Circle.exp (-γ):ℂ)∈Complex.slitPlane := by
      rw [hcoords];exact polar_slit hv1 (by simpa using v.property.2.2.1)
    have hslit2 : (rimF n α β u.val.val).2*(Circle.exp (-δ):ℂ)∈Complex.slitPlane := by
      rw [hcoords];exact polar_slit hv2 (by simpa using v.property.2.2.2)
    have hunit1 : ThreeStageSmoothAtlas.expI (α+y 2)*(Circle.exp (-γ):ℂ)∈Complex.slitPlane := by
      change ((outerRadius n-(rimDepths u).1) • ThreeStageSmoothAtlas.expI (α+u.val.val 2))*(Circle.exp (-γ):ℂ)∈_ at hslit1
      rw [smul_mul_assoc,smul_slit_iff hr1] at hslit1
      simpa only [u,hyv] using hslit1
    have hunit2 : ThreeStageSmoothAtlas.expI (β+y 3)*(Circle.exp (-δ):ℂ)∈Complex.slitPlane := by
      change ((normalRadius-(rimDepths u).2) • ThreeStageSmoothAtlas.expI (β+u.val.val 3))*(Circle.exp (-δ):ℂ)∈_ at hslit2
      rw [smul_mul_assoc,smul_slit_iff hr2] at hslit2
      simpa only [u,hyv] using hslit2
    have hE1 : ContDiffAt ℝ ∞ (fun y : E4 => ThreeStageSmoothAtlas.expI (α+y 2)) y :=
      ThreeStageSmoothAtlas.contDiff_expI.contDiffAt.comp y (by fun_prop)
    have hE2 : ContDiffAt ℝ ∞ (fun y : E4 => ThreeStageSmoothAtlas.expI (β+y 3)) y :=
      ThreeStageSmoothAtlas.contDiff_expI.contDiffAt.comp y (by fun_prop)
    have ha := (ThreeStageSmoothAtlas.cda_argAt γ hunit1).comp y hE1
    have hb := (ThreeStageSmoothAtlas.cda_argAt δ hunit2).comp y hE2
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ ∞ (fun y : E4 => y 0) y
      fun_prop
    · change ContDiffAt ℝ ∞ (fun y : E4 => y 1) y
      fun_prop
    · exact ha.sub contDiffAt_const
    · exact hb.sub contDiffAt_const
  apply hs.congr
  intro y hy
  have hu := hy.1
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
  have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
  rw [outside_transition_formula sign e e' _ _ (rim_inverse sign η α β hη0 hη)
    (rim_forward sign κ γ δ hκ0 hκ) y hy]
  have h := rim_transition_coordinates (n := n) η α β γ δ hη
    ⟨(𝓡∂ 4).symm y,by rw [← (rootRimChart_topology sign η α β hη0 hη).1];exact hu.1⟩
  simpa only [hyv] using h

theorem rootRimChart_compat (sign : Fin n → Bool) (η κ α β γ δ : ℝ)
    (hη0 : 0<η) (hκ0 : 0<κ) (hη : η<1/16) (hκ : κ<1/16) :
    Compat (rootRimChart sign η α β hη0 hη) (rootRimChart sign κ γ δ hκ0 hκ) := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨rim_transition_smooth sign η κ α β γ δ hη0 hκ0 hη hκ,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact rim_transition_smooth sign κ η γ δ α β hκ0 hη0 hκ hη
end Poincare4D.SBase
