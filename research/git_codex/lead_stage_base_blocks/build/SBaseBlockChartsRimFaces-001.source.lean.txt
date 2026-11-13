import SBaseBlockChartsRimCompat

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead (H4 Compat)
open InteriorHalfSpace (E4)
open FiniteKinkPorts (outerRadius)
variable {n : ℕ}

def rimFaceExt (side : Bool) (n : ℕ) (α β : ℝ) (y : E4) : Ambient :=
  let a := (rimDepthsE y).1
  let b := (rimDepthsE y).2
  ((outerRadius n-(if side then a else y 0/(2*b))) • ThreeStageSmoothAtlas.expI (α+y 2),
   (normalRadius-(if side then y 0/(2*a) else b)) • ThreeStageSmoothAtlas.expI (β+y 3))

theorem rim_active_smooth (side : Bool) (y : E4)
    (hp : 0<(if side then (rimDepthsE y).1 else (rimDepthsE y).2)) :
    ContDiffAt ℝ ∞ (fun y : E4 => if side then (rimDepthsE y).1 else (rimDepthsE y).2) y := by
  have h0 : ContDiffAt ℝ ∞ (fun y : E4 => y 0) y := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => y 1) y := by fun_prop
  have hSQ : (y 1)^2+(y 0)^2≠0 := by
    intro h
    have hh0 : y 0=0 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1)]
    have hh1 : y 1=0 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1)]
    cases side <;> norm_num [rimDepthsE,hh0,hh1] at hp
  have hQ := ((h1.pow 2).add (h0.pow 2)).sqrt hSQ
  cases side
  · have hi : (Real.sqrt ((y 1)^2+(y 0)^2)-y 1)/2≠0 := by
      intro h
      change 0<Real.sqrt ((Real.sqrt ((y 1)^2+(y 0)^2)-y 1)/2) at hp
      rw [h,Real.sqrt_zero] at hp
      exact lt_irrefl _ hp
    exact ((hQ.sub h1).div_const 2).sqrt hi
  · have hi : (Real.sqrt ((y 1)^2+(y 0)^2)+y 1)/2≠0 := by
      intro h
      change 0<Real.sqrt ((Real.sqrt ((y 1)^2+(y 0)^2)+y 1)/2) at hp
      rw [h,Real.sqrt_zero] at hp
      exact lt_irrefl _ hp
    exact ((hQ.add h1).div_const 2).sqrt hi

theorem rimFaceExt_smooth (side : Bool) (n : ℕ) (α β : ℝ) (y : E4)
    (hp : 0<(if side then (rimDepthsE y).1 else (rimDepthsE y).2)) : ContDiffAt ℝ ∞ (rimFaceExt side n α β) y := by
  have ha := rim_active_smooth side y hp
  have hE1 : ContDiffAt ℝ ∞ (fun y : E4 => ThreeStageSmoothAtlas.expI (α+y 2)) y :=
    ThreeStageSmoothAtlas.contDiff_expI.contDiffAt.comp y (by fun_prop)
  have hE2 : ContDiffAt ℝ ∞ (fun y : E4 => ThreeStageSmoothAtlas.expI (β+y 3)) y :=
    ThreeStageSmoothAtlas.contDiff_expI.contDiffAt.comp y (by fun_prop)
  cases side
  · simp only [Bool.false_eq_true,↓reduceIte] at ha hp
    have hb : ContDiffAt ℝ ∞ (fun y : E4 => y 0/(2*(rimDepthsE y).2)) y :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : E4 => y 0) y).div (contDiffAt_const.mul ha) (mul_ne_zero two_ne_zero hp.ne')
    unfold rimFaceExt
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ((contDiffAt_const.sub hb).smul hE1).prodMk ((contDiffAt_const.sub ha).smul hE2)
  · simp only [↓reduceIte] at ha hp
    have hb : ContDiffAt ℝ ∞ (fun y : E4 => y 0/(2*(rimDepthsE y).1)) y :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : E4 => y 0) y).div (contDiffAt_const.mul ha) (mul_ne_zero two_ne_zero hp.ne')
    unfold rimFaceExt
    simp only [↓reduceIte]
    exact ((contDiffAt_const.sub ha).smul hE1).prodMk ((contDiffAt_const.sub hb).smul hE2)

theorem rimFaceExt_eq (side : Bool) (n : ℕ) (α β : ℝ) (u : H4)
    (hp : 0<(if side then (rimDepths u).1 else (rimDepths u).2)) : rimFaceExt side n α β u.val=rimF n α β u.val := by
  have hm := (rimDepths_inverse u).1
  cases side
  · simp only [Bool.false_eq_true,↓reduceIte] at hp
    have he : (rimDepths u).1=u.val 0/(2*(rimDepths u).2) :=
      (eq_div_iff (mul_ne_zero two_ne_zero hp.ne')).mpr (by nlinarith [hm])
    change ((outerRadius n-u.val 0/(2*(rimDepths u).2)) • _,(normalRadius-(rimDepths u).2) • _)=
      ((outerRadius n-(rimDepths u).1) • _,(normalRadius-(rimDepths u).2) • _)
    rw [← he]
  · simp only [↓reduceIte] at hp
    have he : (rimDepths u).2=u.val 0/(2*(rimDepths u).1) :=
      (eq_div_iff (mul_ne_zero two_ne_zero hp.ne')).mpr (by nlinarith [hm])
    change ((outerRadius n-(rimDepths u).1) • _,(normalRadius-u.val 0/(2*(rimDepths u).1)) • _)=
      ((outerRadius n-(rimDepths u).1) • _,(normalRadius-(rimDepths u).2) • _)
    rw [← he]

theorem rim_compat_of_extension (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0<η) (hη : η<1/16)
    (e : Chart sign) (A : OutsideCoordinates sign e) (F : E4 → Ambient)
    (hF : ∀ y∈(𝓡∂ 4).symm ⁻¹' ((rootRimChart sign η α β hη0 hη).symm ≫ₕ e).source ∩ range (𝓡∂ 4),
      ContDiffAt ℝ ∞ F y ∧ F y=rimF n α β y) : Compat (rootRimChart sign η α β hη0 hη) e := by
  let R := rootRimChart sign η α β hη0 hη
  have fwd : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (R.symm ≫ₕ e) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (R.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
    have hs : ContDiffOn ℝ ∞ (A.G ∘ F) ((𝓡∂ 4).symm ⁻¹' (R.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
      obtain ⟨o,ho,hx⟩ := rim_inverse sign η α β hη0 hη _ hu.1
      have hos : FiniteKinkPlumbing.outsideInclusion sign o∈e.source := by rw [← hx];exact hu.2
      have hg := A.smooth_forward o hos
      change ContDiffAt ℝ ∞ A.G (outsideCoords o) at hg
      change outsideCoords o=rimF n α β (((𝓡∂ 4).symm y).val) at ho
      rw [ho,hyv,← (hF y hy).2] at hg
      exact (hg.comp y (hF y hy).1).contDiffWithinAt
    apply hs.congr
    intro y hy
    rw [outside_transition_formula sign R e _ _ (rim_inverse sign η α β hη0 hη) A.forward y hy]
    change A.G (rimF n α β y)=A.G (F y)
    rw [(hF y hy).2]
  have rev : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ R) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ R).source ∩ range (𝓡∂ 4)) := by
    have hs : ContDiffOn ℝ ∞ (rimG n α β ∘ A.F) ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ R).source ∩ range (𝓡∂ 4)) := by
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
      obtain ⟨o,ho,hx⟩ := A.inverse _ hu.1
      have hos : FiniteKinkPlumbing.outsideInclusion sign o∈R.source := by rw [← hx];exact hu.2
      have hg := rim_forward_smooth sign η α β hη0 hη o hos
      change outsideCoords o=A.F (((𝓡∂ 4).symm y).val) at ho
      rw [ho,hyv] at hg
      exact (hg.comp y (A.smooth_inverse y hu.1 hy.2)).contDiffWithinAt
    exact hs.congr (fun y hy => outside_transition_formula sign e R _ _ A.inverse (rim_forward sign η α β hη0 hη) y hy)
  refine mem_groupoid_of_pregroupoid.mpr ⟨fwd,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact rev

theorem rim_raw_norms (η α β : ℝ) (hη : η<1/16) (u : rimDomain η) :
    ‖(rimF n α β u.val.val).1‖=outerRadius n-(rimDepths u).1 ∧
    ‖(rimF n α β u.val.val).2‖=normalRadius-(rimDepths u).2 := by
  have hr1 : 0<outerRadius n-(rimDepths u).1 := by linarith [u.property.1,radius_ge_four n]
  have hr2 : 0<normalRadius-(rimDepths u).2 := by norm_num [normalRadius] at *;linarith [u.property.2.1]
  constructor
  · rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    change ‖outerRadius n-(rimDepths u).1‖=_
    exact Real.norm_of_nonneg hr1.le
  · rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    change ‖normalRadius-(rimDepths u).2‖=_
    exact Real.norm_of_nonneg hr2.le

theorem rim_compat_of_face (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0<η) (hη : η<1/16)
    (side : Bool) (e : Chart sign) (A : OutsideCoordinates sign e)
    (hFace : ∀ o : FiniteKinkPorts.Outside n, FiniteKinkPlumbing.outsideInclusion sign o∈e.source →
      if side then ‖(o.1:ℂ)‖<outerRadius n else ‖(o.2:ℂ)‖<normalRadius) :
    Compat (rootRimChart sign η α β hη0 hη) e := by
  apply rim_compat_of_extension sign η α β hη0 hη e A (rimFaceExt side n α β)
  intro y hy
  have hu := hy.1
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
  have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
  let u : rimDomain η := ⟨(𝓡∂ 4).symm y,by rw [← (rootRimChart_topology sign η α β hη0 hη).1];exact hu.1⟩
  have huval : u.val.val=y := hyv
  obtain ⟨o,ho,hx⟩ := rim_inverse sign η α β hη0 hη _ hu.1
  change outsideCoords o=rimF n α β u.val.val at ho
  have hos : FiniteKinkPlumbing.outsideInclusion sign o∈e.source := by rw [← hx];exact hu.2
  have hb := hFace o hos
  change (if side then ‖(outsideCoords o).1‖<outerRadius n else ‖(outsideCoords o).2‖<normalRadius) at hb
  rw [ho] at hb
  have hp : 0<(if side then (rimDepths u).1 else (rimDepths u).2) := by
    cases side <;> simp only [Bool.false_eq_true,↓reduceIte] at hb ⊢
    · rw [(rim_raw_norms η α β hη u).2] at hb
      linarith
    · rw [(rim_raw_norms η α β hη u).1] at hb
      linarith
  have he := rimFaceExt_eq side n α β u.val hp
  change 0<(if side then (rimDepthsE u.val.val).1 else (rimDepthsE u.val.val).2) at hp
  rw [huval] at hp he
  exact ⟨rimFaceExt_smooth side n α β y hp,he⟩

theorem rootRimChart_normal_compat (sign : Fin n → Bool) (η α β : ℝ) (hη0 : 0<η) (hη : η<1/16)
    (c : ℂ) (θ κ : ℝ) (hκ : κ<normalRadius) (e : Chart sign) (he : NormalChart sign c θ κ e) :
    Compat (rootRimChart sign η α β hη0 hη) e := by
  apply rim_compat_of_face sign η α β hη0 hη true e
    (normalOutsideCoordinates sign c θ κ hκ e he.1 he.2.1)
  intro o ho
  have hv := e.map_source ho
  rw [he.1] at hv
  have hc := normal_info sign c θ κ e he.1 he.2.1 o ho
  change ‖(outsideCoords o).1‖<outerRadius n
  rw [hc]
  exact hv.2.2.1.1

theorem rootRimChart_outer_compat (sign : Fin n → Bool) (η κ α β γ : ℝ)
    (hη0 : 0<η) (hκ0 : 0<κ) (hη : η<1/16) (hκ : κ<1/16) :
    Compat (rootRimChart sign η α β hη0 hη) (rootOuterChart sign κ γ hκ0 hκ) := by
  apply rim_compat_of_face sign η α β hη0 hη false _ (rootOuterCoordinates sign κ γ hκ0 hκ)
  intro o ho
  have ht := rootOuterChart_topology sign κ γ hκ0 hκ
  have hv := (rootOuterChart sign κ γ hκ0 hκ).map_source ho
  rw [ht.1] at hv
  have hc := outside_inverse_info sign _ _ (rootOuterCoordinates sign κ γ hκ0 hκ).inverse o ho
  change ‖(outsideCoords o).2‖<normalRadius
  rw [hc]
  exact hv.2.2

end Poincare4D.SBase
