import Poincare4D.BoundaryPeriodicOutsideInverse
import Poincare4D.BoundaryPeriodicFamily
import Poincare4D.GlobalPlumbingBoundarySeam
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Piecewise

/-!
Actual local inverses across the two periodic-family ports. The canonical
planar base is pasted across the radial/Bezier face, with shared actual first
jets on the whole face. A continuous explicit normal-angle shear then turns
the produced planar inverse into a genuine three-dimensional boundary chart.
No local injectivity, tube, or framing is an input.
-/

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.BoundaryPeriodicPortInverse

open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs BoundaryPhaseCoordinates
open BoundaryPeriodicOutside

abbrev Planar := ℝ × ℝ
abbrev Spatial := Planar × ℝ

theorem hasDerivAt_hump (t : ℝ) : HasDerivAt hump (1-2*t) t := by
  convert (hasDerivAt_id t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id t)) using 1
  · rfl
  · dsimp
    ring

def timeDerivativeX (t u : ℝ) : ℝ :=
  -2*(1+2*hump t-(portRadius+5*portRadius*hump t)*Real.sin (u/2)) +
    (1-2*t)*(2*(1-2*t)-5*portRadius*(1-2*t)*Real.sin (u/2))

def timeDerivativeY (t u : ℝ) : ℝ :=
  3*portRadius*(1-2*t)*Real.cos (u/2)-8*u*hump t*(1-2*t)

theorem hasDerivAt_gamma_time (t u : ℝ) : HasDerivAt (fun s => gamma s u)
    ((timeDerivativeX t u : ℂ)+Complex.I*(timeDerivativeY t u : ℂ)) t := by
  have hh := hasDerivAt_hump t
  have hx : HasDerivAt (fun s => gammaX s u) (timeDerivativeX t u) t := by
    convert ((hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul 2)).mul
      (((hasDerivAt_const t 1).add (hh.const_mul 2)).sub
        (((hasDerivAt_const t portRadius).add (hh.const_mul (5*portRadius))).mul_const
          (Real.sin (u/2)))) using 1
    · rfl
    · dsimp [timeDerivativeX]
      ring
  have hy : HasDerivAt (fun s => gammaY s u) (timeDerivativeY t u) t := by
    convert (((hasDerivAt_const t portRadius).add (hh.const_mul (3*portRadius))).mul_const
      (Real.cos (u/2))).sub ((hh.pow 2).const_mul (4*u)) using 1
    · rfl
    · dsimp [timeDerivativeY]
      ring
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hx).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hy).const_mul Complex.I)

theorem hasDerivAt_gamma_zero (u : ℝ) :
    HasDerivAt (fun s => gamma s u) ((3*portRadius) • direction u) 0 := by
  convert hasDerivAt_gamma_time 0 u using 1
  apply Complex.ext <;>
    simp only [Complex.smul_re, Complex.smul_im, direction_re, direction_im,
      timeDerivativeX,timeDerivativeY,hump,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  all_goals ring

theorem hasDerivAt_gamma_one (u : ℝ) :
    HasDerivAt (fun s => gamma s u) (-(3*portRadius) • direction (-u)) 1 := by
  convert hasDerivAt_gamma_time 1 u using 1
  apply Complex.ext <;>
    simp only [Complex.smul_re, Complex.smul_im, direction_re, direction_im,
      timeDerivativeX,timeDerivativeY,hump,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      neg_div,Real.sin_neg,Real.cos_neg]
  all_goals ring

def signedAngle (side : Bool) (u : ℝ) : ℝ := if side then -u else u

def timeSide (side : Bool) (t : ℝ) : ℝ := if side then 1-t else t

def lowBase (side : Bool) (p : Planar) : Plane :=
  (portRadius+3*portRadius*p.1) • direction (signedAngle side p.2)

def highBase (side : Bool) (p : Planar) : Plane := gamma (timeSide side p.1) p.2 - center side


theorem contDiff_lowBase (side : Bool) : ContDiff ℝ ∞ (lowBase side) := by
  have hdir : ContDiff ℝ ∞ (fun u : ℝ => direction u) := by
    have he : (fun u : ℝ => direction u) =
        (fun u : ℝ => (-(Real.sin (u/2)) : ℂ)+Complex.I*(Real.cos (u/2) : ℂ)) := by
      funext u
      apply Complex.ext <;> simp only [direction_re,direction_im,Complex.add_re,
        Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im] <;> ring
    rw [he]
    convert! (Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.comp (contDiff_id.div_const 2)).neg)).add
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => Complex.I)).mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2)))) using 1
    funext u
    simp
  have ha : ContDiff ℝ ∞ (fun p : Planar => signedAngle side p.2) := by
    cases side <;> simp [signedAngle] <;> fun_prop
  exact (show ContDiff ℝ ∞ (fun p : Planar => portRadius+3*portRadius*p.1) by fun_prop).smul
    (hdir.comp ha)

theorem contDiff_highBase (side : Bool) : ContDiff ℝ ∞ (highBase side) := by
  have hc : ContDiff ℝ ∞ (fun p : Planar => (timeSide side p.1,p.2)) := by
    cases side <;> unfold timeSide <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  exact (contDiff_gamma.comp hc).sub contDiff_const

theorem lowBase_face (side : Bool) (u : ℝ) : lowBase side (0,u) = highBase side (0,u) := by
  cases side <;> simp [lowBase,highBase,timeSide,signedAngle,gamma_zero,gamma_one,GlobalSelfPlumbing.center]

theorem hasDerivAt_lowBase_normal (side : Bool) (u : ℝ) :
    HasDerivAt (fun s => lowBase side (s,u)) ((3*portRadius) • direction (signedAngle side u)) 0 := by
  convert! (((hasDerivAt_const (0:ℝ) portRadius).add
    ((hasDerivAt_id (0:ℝ)).const_mul (3*portRadius))).smul_const (direction (signedAngle side u))) using 1
  simp

theorem hasDerivAt_highBase_normal (side : Bool) (u : ℝ) :
    HasDerivAt (fun s => highBase side (s,u)) ((3*portRadius) • direction (signedAngle side u)) 0 := by
  cases side
  · exact (hasDerivAt_gamma_zero u).sub_const _
  · have ha := (hasDerivAt_const (0:ℝ) 1).sub (hasDerivAt_id (0:ℝ))
    have ho : HasDerivAt (fun s => gamma s u) (-(3*portRadius) • direction (-u)) (1-(0:ℝ)) := by
      simpa only [sub_zero] using hasDerivAt_gamma_one u
    have h := (ho.scomp (0:ℝ) ha).sub_const (center true)
    convert! h using 1
    simp only [signedAngle,↓reduceIte,zero_sub,neg_smul,neg_neg,one_smul]

/-- Full face agreement and equality in the normal coordinate determine
both columns of the actual Frechet derivative. -/
theorem fderiv_face_eq (side : Bool) (u : ℝ) :
    fderiv ℝ (lowBase side) (0,u) = fderiv ℝ (highBase side) (0,u) := by
  have hl := ((contDiff_lowBase side).differentiable (by simp) (0,u)).hasFDerivAt
  have hh := ((contDiff_highBase side).differentiable (by simp) (0,u)).hasFDerivAt
  have hn : fderiv ℝ (lowBase side) (0,u) (1,0) =
      fderiv ℝ (highBase side) (0,u) (1,0) := by
    have h1 := hl.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) u))
    have h2 := hh.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) u))
    exact (h1.unique (hasDerivAt_lowBase_normal side u)).trans
      (h2.unique (hasDerivAt_highBase_normal side u)).symm
  have hu : fderiv ℝ (lowBase side) (0,u) (0,1) =
      fderiv ℝ (highBase side) (0,u) (0,1) := by
    have h1 := hl.comp_hasDerivAt u
      ((hasDerivAt_const u (0:ℝ)).prodMk (hasDerivAt_id u))
    have h2 := hh.comp_hasDerivAt u
      ((hasDerivAt_const u (0:ℝ)).prodMk (hasDerivAt_id u))
    have he : (fun v => lowBase side (0,v)) = (fun v => highBase side (0,v)) :=
      funext (lowBase_face side)
    change HasDerivAt (fun v => lowBase side (0,v)) _ u at h1
    rw [he] at h1
    exact h1.unique h2
  apply ContinuousLinearMap.ext
  intro p
  have hp : p = p.1 • (1,0) + p.2 • (0,1) := by ext <;> simp
  rw [hp,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hn,hu]

/-- Shared first jets give a derivative across an actual partition. -/
theorem hasFDerivAt_piecewise_shared_jet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} [DecidablePred (· ∈ S)] {f g : E → F}
    {D : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f D x) (hg : HasFDerivAt g D x) (hx : f x = g x) :
    HasFDerivAt (S.piecewise f g) D x := by
  classical
  have hfx : S.piecewise f g x = f x := by by_cases h : x ∈ S <;> simp [h,hx]
  have hgx : S.piecewise f g x = g x := hfx.trans hx
  have hs : HasFDerivWithinAt (S.piecewise f g) D S x :=
    hf.hasFDerivWithinAt.congr (by intro y hy; simp [hy]) hfx
  have ht : HasFDerivWithinAt (S.piecewise f g) D Sᶜ x :=
    hg.hasFDerivWithinAt.congr (by intro y hy; simp only [mem_compl_iff] at hy; simp [hy]) hgx
  simpa only [union_compl_self,hasFDerivWithinAt_univ] using hs.union ht

def lowHalf : Set Planar := Prod.fst ⁻¹' Iic 0

def pastedBase (side : Bool) : Planar → Plane := by
  classical
  exact lowHalf.piecewise (lowBase side) (highBase side)

def pastedDerivative (side : Bool) : Planar → Planar →L[ℝ] Plane := by
  classical
  exact lowHalf.piecewise (fderiv ℝ (lowBase side)) (fderiv ℝ (highBase side))

theorem frontier_lowHalf {p : Planar} (hp : p ∈ frontier lowHalf) : p.1 = 0 := by
  have h := continuous_fst.frontier_preimage_subset (Iic (0:ℝ)) hp
  simpa only [frontier_Iic,mem_preimage,mem_singleton_iff] using h

theorem continuous_pastedDerivative (side : Bool) : Continuous (pastedDerivative side) := by
  classical
  apply Continuous.piecewise
  · intro p hp
    have he : p = (0,p.2) := Prod.ext (frontier_lowHalf hp) rfl
    rw [he]
    exact fderiv_face_eq side p.2
  · exact (contDiff_lowBase side).continuous_fderiv (by simp)
  · exact (contDiff_highBase side).continuous_fderiv (by simp)

theorem hasFDerivAt_pastedBase (side : Bool) (p : Planar) :
    HasFDerivAt (pastedBase side) (pastedDerivative side p) p := by
  classical
  have hl := ((contDiff_lowBase side).differentiable (by simp) p).hasFDerivAt
  have hh := ((contDiff_highBase side).differentiable (by simp) p).hasFDerivAt
  by_cases hz : p.1 = 0
  · have he : p = (0,p.2) := Prod.ext hz rfl
    rw [he] at hl hh ⊢
    have hd := fderiv_face_eq side p.2
    rw [← hd] at hh
    simpa only [pastedBase,pastedDerivative,Set.piecewise,lowHalf,mem_preimage,mem_Iic,le_refl,↓reduceIte]
      using hasFDerivAt_piecewise_shared_jet (S:=lowHalf) hl hh (lowBase_face side _)
  · rcases lt_or_gt_of_ne hz with hn | hp
    · have hev : ∀ᶠ q : Planar in 𝓝 p, pastedBase side q = lowBase side q := by
        filter_upwards [isOpen_Iio.preimage continuous_fst |>.mem_nhds hn] with q hq
        change q.1 < 0 at hq
        simp [pastedBase,lowHalf,Set.piecewise,hq.le]
      have h := hl.congr_of_eventuallyEq hev
      simpa only [pastedDerivative,Set.piecewise,lowHalf,mem_preimage,mem_Iic,ite_eq_left hn.le] using h
    · have hev : ∀ᶠ q : Planar in 𝓝 p, pastedBase side q = highBase side q := by
        filter_upwards [isOpen_Ioi.preimage continuous_fst |>.mem_nhds hp] with q hq
        change 0 < q.1 at hq
        simp [pastedBase,lowHalf,Set.piecewise,not_le.mpr hq]
      have h := hh.congr_of_eventuallyEq hev
      simpa only [pastedDerivative,Set.piecewise,lowHalf,mem_preimage,mem_Iic,ite_eq_right (not_le.mpr hp)] using h

theorem hasStrictFDerivAt_pastedBase (side : Bool) :
    HasStrictFDerivAt (pastedBase side) (pastedDerivative side (0,0)) (0,0) :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (hasFDerivAt_pastedBase side))
    (continuous_pastedDerivative side).continuousAt


def timeLinear (side : Bool) : Planar ≃L[ℝ] Planar :=
  if side then (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  else ContinuousLinearEquiv.refl ℝ Planar

theorem hasFDerivAt_timeSide (side : Bool) (p : Planar) :
    HasFDerivAt (fun q : Planar => (timeSide side q.1,q.2))
      (timeLinear side : Planar →L[ℝ] Planar) p := by
  cases side
  · convert! hasFDerivAt_id p using 1
  · have hf : HasFDerivAt (fun q : Planar => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hs : HasFDerivAt (fun q : Planar => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    convert! ((hasFDerivAt_const (1:ℝ) p).sub hf).prodMk hs using 1
    apply ContinuousLinearMap.ext
    intro q
    simp [timeLinear,Prod.map]

def endpoint (side : Bool) : ℝ := if side then 1 else 0

theorem endpoint_mem (side : Bool) : endpoint side ∈ Icc (0:ℝ) 1 := by
  cases side <;> norm_num [endpoint]

theorem highDerivative_eq (side : Bool) :
    fderiv ℝ (highBase side) (0,0) =
      (BoundaryPeriodicOutsideInverse.planarDerivative (endpoint side)).comp
        (timeLinear side : Planar →L[ℝ] Planar) := by
  have he : (timeSide side (0:ℝ),(0:ℝ)) = (endpoint side,0) := by
    cases side <;> simp [timeSide,endpoint]
  have hg := BoundaryPeriodicOutsideInverse.hasFDerivAt_planarMap (endpoint side)
  rw [← he] at hg
  have h := (hg.comp (0,0) (hasFDerivAt_timeSide side (0,0))).sub_const (center side)
  have hh : HasFDerivAt (highBase side)
      ((BoundaryPeriodicOutsideInverse.planarDerivative (endpoint side)).comp
        (timeLinear side : Planar →L[ℝ] Planar)) (0,0) := by
    convert! h using 1
  exact hh.fderiv

theorem bijective_pastedDerivative (side : Bool) :
    Function.Bijective (pastedDerivative side (0,0)) := by
  classical
  have he : pastedDerivative side (0,0) = fderiv ℝ (highBase side) (0,0) := by
    simpa [pastedDerivative,lowHalf,Set.piecewise] using fderiv_face_eq side 0
  rw [he,highDerivative_eq]
  exact (BoundaryPeriodicOutsideInverse.bijective_planarDerivative (endpoint_mem side)).comp
    (timeLinear side).bijective

def pastedDerivativeEquiv (side : Bool) : Planar ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofBijective (pastedDerivative side (0,0))
    (LinearMap.ker_eq_bot.mpr (bijective_pastedDerivative side).1)
    (LinearMap.range_eq_top.mpr (bijective_pastedDerivative side).2)

def planarPortChart (side : Bool) : OpenPartialHomeomorph Planar Plane :=
  (hasStrictFDerivAt_pastedBase side).toOpenPartialHomeomorph (pastedBase side)
    (f' := pastedDerivativeEquiv side)

@[simp] theorem planarPortChart_apply (side : Bool) (p : Planar) :
    planarPortChart side p = pastedBase side p := rfl

theorem center_mem_planarPortChart (side : Bool) : (0,0) ∈ (planarPortChart side).source :=
  (hasStrictFDerivAt_pastedBase side).mem_toOpenPartialHomeomorph_source
    (f' := pastedDerivativeEquiv side)

theorem isOpenEmbedding_planarPortChart (side : Bool) :
    IsOpenEmbedding (fun p : (planarPortChart side).source => pastedBase side p) :=
  (planarPortChart side).isOpenEmbedding_restrict

def lowOffset (negative side : Bool) (p : Planar) : ℝ :=
  BoundaryPeriodicLocal.normalAngle negative side p.2 0 - Real.pi/2

def highOffset (negative side : Bool) (p : Planar) : ℝ :=
  BoundaryPeriodicFamily.normalAngle negative (timeSide side p.1) p.2 0 - Real.pi/2

def phaseOffset (negative side : Bool) : Planar → ℝ := by
  classical
  exact lowHalf.piecewise (lowOffset negative side) (highOffset negative side)

theorem offsets_face (negative side : Bool) (u : ℝ) :
    lowOffset negative side (0,u) = highOffset negative side (0,u) := by
  cases side <;> simp [lowOffset,highOffset,timeSide,
    BoundaryPeriodicFamily.normalAngle_zero,BoundaryPeriodicFamily.normalAngle_one]

theorem continuous_phaseOffset (negative side : Bool) : Continuous (phaseOffset negative side) := by
  classical
  apply Continuous.piecewise
  · intro p hp
    have he : p = (0,p.2) := Prod.ext (frontier_lowHalf hp) rfl
    rw [he]
    exact offsets_face negative side p.2
  · unfold lowOffset BoundaryPeriodicLocal.normalAngle
    cases side <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · unfold highOffset BoundaryPeriodicFamily.normalAngle timeSide smoothstep
    cases side <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

/-- An explicit globally invertible continuous phase coordinate, including
all transverse parameters. No three-dimensional differential assumption. -/
def phaseShear (negative side : Bool) : Spatial ≃ₜ Spatial where
  toFun p := (p.1,p.2+phaseOffset negative side p.1)
  invFun p := (p.1,p.2-phaseOffset negative side p.1)
  left_inv p := by apply Prod.ext; rfl; dsimp; ring
  right_inv p := by apply Prod.ext; rfl; dsimp; ring
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add ((continuous_phaseOffset negative side).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub ((continuous_phaseOffset negative side).comp continuous_fst))

def planarPortDomain (side : Bool) : Set Planar :=
  (planarPortChart side).source ∩ pastedBase side ⁻¹' GlobalPlumbingBoundarySeam.baseAnnulus

theorem continuous_pastedBase (side : Bool) : Continuous (pastedBase side) :=
  continuous_iff_continuousAt.mpr (fun p => (hasFDerivAt_pastedBase side p).continuousAt)

theorem isOpen_planarPortDomain (side : Bool) : IsOpen (planarPortDomain side) :=
  (planarPortChart side).open_source.inter
    (GlobalPlumbingBoundarySeam.isOpen_baseAnnulus.preimage (continuous_pastedBase side))

def planarPortMap (side : Bool) : planarPortDomain side → GlobalPlumbingBoundarySeam.baseAnnulus :=
  fun p => ⟨pastedBase side p,p.2.2⟩

theorem isOpenEmbedding_planarPortMap (side : Bool) : IsOpenEmbedding (planarPortMap side) := by
  have hi : IsOpenEmbedding
      (Set.inclusion inter_subset_left : planarPortDomain side → (planarPortChart side).source) :=
    .of_comp _ (planarPortChart side).open_source.isOpenEmbedding_subtypeVal
      (isOpen_planarPortDomain side).isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding (fun p : planarPortDomain side => pastedBase side p) :=
    (isOpenEmbedding_planarPortChart side).comp hi
  exact .of_comp _ GlobalPlumbingBoundarySeam.isOpen_baseAnnulus.isOpenEmbedding_subtypeVal hg

def portDomain (negative side : Bool) : Set Spatial :=
  phaseShear negative side ⁻¹' (planarPortDomain side ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_portDomain (negative side : Bool) : IsOpen (portDomain negative side) :=
  ((isOpen_planarPortDomain side).prod isOpen_Ioo).preimage (phaseShear negative side).continuous

def portDomainHomeomorph (negative side : Bool) :
    portDomain negative side ≃ₜ (planarPortDomain side × AngleWindow) :=
  ((phaseShear negative side).sets rfl).trans (Homeomorph.Set.prod _ _)

def portCoordinates (negative side : Bool) :
    portDomain negative side → GlobalPlumbingBoundarySeam.baseAnnulus × sphere (0:Plane) normalRadius :=
  Prod.map (planarPortMap side) (radiusWindow normalRadius (by norm_num) (Real.pi/2)) ∘
    portDomainHomeomorph negative side

theorem isOpenEmbedding_portCoordinates (negative side : Bool) :
    IsOpenEmbedding (portCoordinates negative side) :=
  ((isOpenEmbedding_planarPortMap side).prodMap
    (isOpenEmbedding_radiusWindow normalRadius (by norm_num) (Real.pi/2))).comp
      (portDomainHomeomorph negative side).isOpenEmbedding

/-- The produced actual boundary chart crosses the glued port face. -/
def actualPortLocalMap (negative side : Bool) : portDomain negative side → BoundarySpace negative :=
  GlobalPlumbingBoundarySeam.boundarySeamChart negative side ∘ portCoordinates negative side

theorem isOpenEmbedding_actualPortLocalMap (negative side : Bool) :
    IsOpenEmbedding (actualPortLocalMap negative side) :=
  (GlobalPlumbingBoundarySeam.isOpenEmbedding_boundarySeamChart negative side).comp
    (isOpenEmbedding_portCoordinates negative side)

theorem pastedBase_center (side : Bool) : pastedBase side (0,0) = portRadius • Complex.I := by
  classical
  simp [pastedBase,lowHalf,Set.piecewise,lowBase,signedAngle,direction]

theorem phaseOffset_center (negative side : Bool) : phaseOffset negative side (0,0) = 0 := by
  classical
  cases side <;> simp [phaseOffset,lowHalf,Set.piecewise,lowOffset,BoundaryPeriodicLocal.normalAngle]

theorem center_mem_portDomain (negative side : Bool) : ((0,0),0) ∈ portDomain negative side := by
  refine ⟨⟨center_mem_planarPortChart side,?_⟩,?_⟩
  · change pastedBase side (0,0) ∈ GlobalPlumbingBoundarySeam.baseAnnulus
    rw [pastedBase_center]
    simp [GlobalPlumbingBoundarySeam.baseAnnulus,
      GlobalPlumbingBoundarySeam.width,portRadius]
  · change 0+phaseOffset negative side (0,0) ∈ Ioo (-Real.pi) Real.pi
    rw [phaseOffset_center,add_zero]
    exact ⟨by linarith [Real.pi_pos],Real.pi_pos⟩

theorem portCoordinates_base (negative side : Bool) (p : portDomain negative side) :
    ((portCoordinates negative side p).1 : Plane) = pastedBase side p.1.1 := rfl

theorem portCoordinates_normal (negative side : Bool) (p : portDomain negative side) :
    ((portCoordinates negative side p).2 : Plane) =
      normalRadius • (Circle.exp (Real.pi/2+(p.1.2+phaseOffset negative side p.1.1)) : Plane) := rfl


theorem pastedBase_low (side : Bool) (p : Planar) (hp : p.1 ≤ 0) :
    pastedBase side p = (portRadius+3*portRadius*p.1) • direction (signedAngle side p.2) := by
  classical
  simp [pastedBase,lowHalf,Set.piecewise,hp,lowBase]

theorem pastedBase_high (side : Bool) (p : Planar) (hp : 0 ≤ p.1) :
    pastedBase side p = gamma (timeSide side p.1) p.2 - center side := by
  classical
  by_cases hz : p.1 = 0
  · have he : p = (0,p.2) := Prod.ext hz rfl
    rw [he]
    simpa [pastedBase,lowHalf,Set.piecewise,highBase] using lowBase_face side p.2
  · simp [pastedBase,lowHalf,Set.piecewise,not_le.mpr (lt_of_le_of_ne hp (Ne.symm hz)),highBase]

theorem phase_low (negative side : Bool) (p : Spatial) (hp : p.1.1 ≤ 0) :
    Real.pi/2+(p.2+phaseOffset negative side p.1) =
      BoundaryPeriodicLocal.normalAngle negative side p.1.2 p.2 := by
  classical
  simp only [phaseOffset,Set.piecewise,lowHalf,mem_preimage,mem_Iic,ite_eq_left hp]
  unfold lowOffset BoundaryPeriodicLocal.normalAngle
  ring

theorem phase_high (negative side : Bool) (p : Spatial) (hp : 0 ≤ p.1.1) :
    Real.pi/2+(p.2+phaseOffset negative side p.1) =
      BoundaryPeriodicFamily.normalAngle negative (timeSide side p.1.1) p.1.2 p.2 := by
  classical
  by_cases hz : p.1.1 = 0
  · rw [phase_low negative side p hz.le]
    cases side <;> simp [timeSide,hz,BoundaryPeriodicFamily.normalAngle_zero,
      BoundaryPeriodicFamily.normalAngle_one]
  · simp only [phaseOffset,Set.piecewise,lowHalf,mem_preimage,mem_Iic,
      ite_eq_right (not_le.mpr (lt_of_le_of_ne hp (Ne.symm hz)))]
    unfold highOffset BoundaryPeriodicFamily.normalAngle
    ring

/-- Both whole transverse formula branches are preserved by the produced
chart; these identities are not restricted to its zero section. -/
theorem portCoordinates_low (negative side : Bool) (p : portDomain negative side)
    (hp : p.1.1.1 ≤ 0) :
    (((portCoordinates negative side p).1 : Plane),((portCoordinates negative side p).2 : Plane)) =
      ((portRadius+3*portRadius*p.1.1.1) • direction (signedAngle side p.1.1.2),
        normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative side p.1.1.2 p.1.2) : Plane)) := by
  rw [portCoordinates_base,portCoordinates_normal,pastedBase_low side _ hp,phase_low negative side _ hp]

theorem portCoordinates_high (negative side : Bool) (p : portDomain negative side)
    (hp : 0 ≤ p.1.1.1) :
    (((portCoordinates negative side p).1 : Plane),((portCoordinates negative side p).2 : Plane)) =
      (gamma (timeSide side p.1.1.1) p.1.1.2-center side,
        normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative
          (timeSide side p.1.1.1) p.1.1.2 p.1.2) : Plane)) := by
  rw [portCoordinates_base,portCoordinates_normal,pastedBase_high side _ hp,phase_high negative side _ hp]

/-- The actual seam parameter before passing to the quotient. -/
def seamPoint (negative side : Bool) (p : portDomain negative side) :
    GlobalPlumbingBoundarySeam.Source :=
  GlobalPlumbingBoundarySeam.sourceHomeomorph.symm (portCoordinates negative side p)

theorem actualPortLocalMap_seam (negative side : Bool) (p : portDomain negative side) :
    actualPortLocalMap negative side p =
      GlobalPlumbingBoundarySeam.boundarySeamMap negative side (seamPoint negative side p) := rfl

theorem seamPoint_coordinates (negative side : Bool) (p : portDomain negative side) :
    ((seamPoint negative side p : KinkyPlumbing.Ambient).1,
      (seamPoint negative side p : KinkyPlumbing.Ambient).2) =
      (pastedBase side p.1.1, normalRadius •
        (Circle.exp (Real.pi/2+(p.1.2+phaseOffset negative side p.1.1)) : Plane)) := rfl


theorem outsideBase_norm_sub_center {z : Plane} (hz : z ∈ outsideBase) (side : Bool) :
    portRadius ≤ ‖z-center side‖ := by
  apply le_of_not_gt
  intro h
  have hb : z ∈ ball (center side) portRadius := by simpa only [mem_ball,dist_eq_norm] using h
  cases side
  · exact hz.2 (Or.inl hb)
  · exact hz.2 (Or.inr hb)

def familyCoordinates (τ : ℝ) (q : BoundaryPeriodicFamily.Transverse) : Spatial := ((τ,q.1),q.2)

/-- The entire outside family near either port is exactly the high branch
of the produced chart, with the actual time reversal on the right. -/
theorem actualPortLocalMap_eq_outsideFamily (negative side : Bool) (τ : ℝ)
    (q : BoundaryPeriodicFamily.Transverse) (hτ : 0 ≤ τ)
    (ht : timeSide side τ ∈ Icc 0 1)
    (hp : familyCoordinates τ q ∈ portDomain negative side) :
    actualPortLocalMap negative side ⟨familyCoordinates τ q,hp⟩ =
      BoundaryPeriodicFamily.outsideFamily negative (⟨timeSide side τ,ht⟩,q) := by
  let p : portDomain negative side := ⟨familyCoordinates τ q,hp⟩
  let a := seamPoint negative side p
  have hb : (a : KinkyPlumbing.Ambient).1 = gamma (timeSide side τ) q.1-center side :=
    congrArg Prod.fst (portCoordinates_high negative side p hτ)
  have hn : (a : KinkyPlumbing.Ambient).2 = normalRadius •
      (Circle.exp (BoundaryPeriodicFamily.normalAngle negative (timeSide side τ) q.1 q.2) : Plane) :=
    congrArg Prod.snd (portCoordinates_high negative side p hτ)
  have ha : a ∈ GlobalPlumbingBoundarySeam.highPiece := by
    change portRadius ≤ ‖(a : KinkyPlumbing.Ambient).1‖
    rw [hb]
    exact outsideBase_norm_sub_center (BoundaryPeriodicFamily.outsidePoint negative
      ⟨timeSide side τ,ht⟩ q).1.2 side
  apply Subtype.ext
  change (GlobalPlumbingBoundarySeam.boundarySeamMap negative side a : Space negative) =
    outsideInclusion negative (BoundaryPeriodicFamily.outsidePoint negative ⟨timeSide side τ,ht⟩ q)
  rw [GlobalPlumbingBoundarySeam.boundarySeamMap_high_val negative side ⟨a,ha⟩]
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · apply Subtype.ext
    change center side+(a : KinkyPlumbing.Ambient).1 = gamma (timeSide side τ) q.1
    rw [hb]
    abel
  · exact Subtype.ext hn


open BoundaryPeriodicLocal

def localLongitudinal (negative side : Bool) (τ : ℝ) : ℝ :=
  if side then rightParameter negative+3*portRadius*τ else leftParameter negative-3*portRadius*τ

def portSigma (τ : ℝ) : ℝ := gap+3*portRadius*τ

theorem weight_zero_near {σ : ℝ} (hσ : gap/2 ≤ σ) : weight σ = 0 := by
  have hh : (gap/2-σ)/gap ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) gap_pos.le
  simp [weight,max_eq_left hh]

theorem weight_one_near {σ : ℝ} (hσ : σ ≤ -gap/2) : weight σ = 1 := by
  have hh : 1 ≤ (gap/2-σ)/gap := (le_div_iff₀ gap_pos).mpr (by linarith)
  simp [weight,max_eq_right (by linarith : 0 ≤ (gap/2-σ)/gap),min_eq_left hh]

theorem base_near_left (negative : Bool) (τ u : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    baseHomeomorph negative (localLongitudinal negative false τ,u) =
      (portSigma τ,Real.pi/2+u/2) := by
  cases negative
  · apply Prod.ext <;> simp [baseHomeomorph,positiveBaseHomeomorph,
      localLongitudinal,leftParameter,portSigma]
    ring
  · have ht : Real.pi/2-gap-3*portRadius*τ+u/2 ≤ Real.pi/2 := by
      linarith [(abs_lt.mp hu).2]
    change negativeBaseMap (Real.pi/2-gap-3*portRadius*τ,u) = _
    simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_left ht]
    apply Prod.ext <;> dsimp [portSigma] <;> ring

theorem base_near_right (negative : Bool) (τ u : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    baseHomeomorph negative (localLongitudinal negative true τ,u) =
      (-portSigma τ,(if negative then 3*Real.pi/2 else Real.pi/2)+u/2) := by
  cases negative
  · apply Prod.ext <;> simp [baseHomeomorph,positiveBaseHomeomorph,
      localLongitudinal,rightParameter,portSigma]
  · have ht : 3*Real.pi/2 ≤ 3*Real.pi/2+gap+3*portRadius*τ+u/2 := by
      linarith [(abs_lt.mp hu).1]
    change negativeBaseMap (3*Real.pi/2+gap+3*portRadius*τ,u) = _
    simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_right ht]
    apply Prod.ext <;> dsimp [portSigma] <;> ring

theorem coordinates_near_left (negative : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    localCoordinates negative (localLongitudinal negative false τ,u,v) =
      (portSigma τ,Real.pi/2+u/2,Real.pi/2-epsilon negative*u/2+v) := by
  change angleMap negative ((baseHomeomorph negative (localLongitudinal negative false τ,u)).1,
    (baseHomeomorph negative (localLongitudinal negative false τ,u)).2,v) = _
  rw [base_near_left negative τ u hτ hu]
  have hw : weight (portSigma τ) = 0 := weight_zero_near (by dsimp [portSigma]; linarith)
  cases negative <;> apply Prod.ext <;> simp [angleMap,epsilon,phaseConstant,hw]
  all_goals ring

theorem coordinates_near_right (negative : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    localCoordinates negative (localLongitudinal negative true τ,u,v) =
      (-portSigma τ,(if negative then 3*Real.pi/2+u/2-v else Real.pi/2+u/2+v),
        (if negative then 3*Real.pi/2+u/2 else Real.pi/2-u/2)) := by
  change angleMap negative ((baseHomeomorph negative (localLongitudinal negative true τ,u)).1,
    (baseHomeomorph negative (localLongitudinal negative true τ,u)).2,v) = _
  rw [base_near_right negative τ u hτ hu]
  have hw : weight (-portSigma τ) = 1 := weight_one_near (by dsimp [portSigma]; linarith)
  cases negative <;> apply Prod.ext <;> simp [angleMap,epsilon,phaseConstant,hw]
  all_goals ring

theorem polar_near_left (negative : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    polarMap (localCoordinates negative (localLongitudinal negative false τ,u,v)) =
      ((portRadius+3*portRadius*τ) • direction u,
        normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative false u v) : Plane)) := by
  rw [coordinates_near_left negative τ u v hτ hu]
  have hs : 0 ≤ portSigma τ := by
    change 0 ≤ gap+3*portRadius*τ
    norm_num [gap,portRadius,normalRadius] at hτ ⊢
    linarith
  have hr : LocalPlumbingBoundary.firstRadius normalRadius (portSigma τ) = portRadius+3*portRadius*τ := by
    simp only [LocalPlumbingBoundary.firstRadius,max_eq_left hs]
    dsimp [portSigma,gap]
    ring
  have hr' : LocalPlumbingBoundary.secondRadius normalRadius (portSigma τ) = normalRadius := by
    simp [LocalPlumbingBoundary.secondRadius,max_eq_right (neg_nonpos.mpr hs)]
  have hd : (Circle.exp (Real.pi/2+u/2) : Plane) = direction u := by
    rw [Circle.exp_add,Circle.coe_mul]
    have hi : (Circle.exp (Real.pi/2) : Plane) = Complex.I := by
      simpa only [phaseWindow_zero] using phaseWindow_pi_div_two_zero
    rw [hi]
    rfl
  change (LocalPlumbingBoundary.firstRadius normalRadius (portSigma τ) • _,
    LocalPlumbingBoundary.secondRadius normalRadius (portSigma τ) • _) = _
  rw [hr,hr',hd]
  have hn : BoundaryPeriodicLocal.normalAngle negative false u v =
      Real.pi/2-epsilon negative*u/2+v := by
    dsimp [BoundaryPeriodicLocal.normalAngle]
    ring
  rw [hn]


theorem direction_eq_exp (u : ℝ) : direction u = (Circle.exp (Real.pi/2+u/2) : Plane) := by
  rw [Circle.exp_add,Circle.coe_mul]
  have hi : (Circle.exp (Real.pi/2) : Plane) = Complex.I := by
    simpa only [phaseWindow_zero] using phaseWindow_pi_div_two_zero
  rw [hi]
  rfl

theorem polar_near_right (negative : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    polarMap (localCoordinates negative (localLongitudinal negative true τ,u,v)) =
      KinkyPlumbing.signedSwap negative
        ((portRadius+3*portRadius*τ) • direction (-u),
          normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative true u v) : Plane)) := by
  rw [coordinates_near_right negative τ u v hτ hu]
  have hs : 0 ≤ portSigma τ := by
    change 0 ≤ gap+3*portRadius*τ
    norm_num [gap,portRadius,normalRadius] at hτ ⊢
    linarith
  have hr : LocalPlumbingBoundary.secondRadius normalRadius (-portSigma τ) = portRadius+3*portRadius*τ := by
    simp only [LocalPlumbingBoundary.secondRadius,neg_neg,max_eq_left hs]
    dsimp [portSigma,gap]
    ring
  have hr' : LocalPlumbingBoundary.firstRadius normalRadius (-portSigma τ) = normalRadius := by
    simp [LocalPlumbingBoundary.firstRadius,max_eq_right (neg_nonpos.mpr hs)]
  simp only [polarMap,hr,hr',direction_eq_exp,neg_div]
  cases negative
  · have hn : BoundaryPeriodicLocal.normalAngle false true u v = Real.pi/2+u/2+v := by
      dsimp [BoundaryPeriodicLocal.normalAngle,epsilon]; ring
    change (normalRadius • (Circle.exp (Real.pi/2+u/2+v) : Plane),
      (portRadius+3*portRadius*τ) • (Circle.exp (Real.pi/2-u/2) : Plane)) =
      (normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle false true u v) : Plane),
       (portRadius+3*portRadius*τ) • (Circle.exp (Real.pi/2-u/2) : Plane))
    rw [hn]
  · have hn : BoundaryPeriodicLocal.normalAngle true true u v = Real.pi/2-u/2+v := by
      dsimp [BoundaryPeriodicLocal.normalAngle,epsilon]; ring
    change (normalRadius • (Circle.exp (3*Real.pi/2+u/2-v) : Plane),
      (portRadius+3*portRadius*τ) • (Circle.exp (3*Real.pi/2+u/2) : Plane)) =
      (KinkyPlumbing.planeTwist true (normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle true true u v) : Plane)),
       KinkyPlumbing.planeTwist true ((portRadius+3*portRadius*τ) • (Circle.exp (Real.pi/2-u/2) : Plane)))
    rw [hn,(KinkyPlumbing.planeTwist true).map_smul,(KinkyPlumbing.planeTwist true).map_smul]
    rw [show 3*Real.pi/2+u/2-v = 2*Real.pi-(Real.pi/2-u/2+v) by ring,
      show 3*Real.pi/2+u/2 = 2*Real.pi-(Real.pi/2-u/2) by ring,
      exp_two_pi_sub,exp_two_pi_sub]

theorem polar_near_port (negative side : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hu : |u| < gap) :
    polarMap (localCoordinates negative (localLongitudinal negative side τ,u,v)) =
      if side then KinkyPlumbing.signedSwap negative
        ((portRadius+3*portRadius*τ) • direction (signedAngle side u),
          normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative side u v) : Plane))
      else ((portRadius+3*portRadius*τ) • direction (signedAngle side u),
        normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative side u v) : Plane)) := by
  cases side
  · exact polar_near_left negative τ u v hτ hu
  · exact polar_near_right negative τ u v hτ hu


theorem localSigma_mem (negative side : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hτ0 : τ ≤ 0) (hu : |u| < gap) :
    (localCoordinates negative (localLongitudinal negative side τ,u,v)).1 ∈ Icc (-gap) gap := by
  have hs : portSigma τ ∈ Icc (-gap) gap := by
    change -gap ≤ gap+3*portRadius*τ ∧ gap+3*portRadius*τ ≤ gap
    norm_num [gap,portRadius,normalRadius] at hτ ⊢
    constructor <;> linarith
  cases side
  · rw [coordinates_near_left negative τ u v hτ hu]
    exact hs
  · rw [coordinates_near_right negative τ u v hτ hu]
    exact ⟨by linarith [hs.2],by linarith [hs.1]⟩

theorem actualPortLocalMap_eq_closedBoundaryPoint (negative side : Bool) (τ u v : ℝ)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hτ0 : τ ≤ 0) (hu : |u| < gap)
    (hp : ((τ,u),v) ∈ portDomain negative side) :
    actualPortLocalMap negative side ⟨((τ,u),v),hp⟩ =
      closedBoundaryPoint negative (localLongitudinal negative side τ,u,v)
        (localSigma_mem negative side τ u v hτ hτ0 hu) := by
  let p : portDomain negative side := ⟨((τ,u),v),hp⟩
  let a := seamPoint negative side p
  have hc := portCoordinates_low negative side p hτ0
  have hb : (a : KinkyPlumbing.Ambient).1 =
      (portRadius+3*portRadius*τ) • direction (signedAngle side u) := congrArg Prod.fst hc
  have ha : a ∈ GlobalPlumbingBoundarySeam.lowPiece := by
    change ‖(a : KinkyPlumbing.Ambient).1‖ ≤ portRadius
    rw [hb,norm_smul,Real.norm_eq_abs,norm_direction,mul_one]
    have hr : 0 ≤ portRadius+3*portRadius*τ := by
      norm_num [gap,portRadius,normalRadius] at hτ ⊢
      linarith
    rw [abs_of_nonneg hr]
    nlinarith [show 0 < portRadius by norm_num]
  apply Subtype.ext
  change (GlobalPlumbingBoundarySeam.boundarySeamMap negative side a : Space negative) =
    localInclusion negative _
  rw [GlobalPlumbingBoundarySeam.boundarySeamMap_low_val negative side ⟨a,ha⟩]
  apply congrArg (localInclusion negative)
  apply (Subtype.val_injective.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective)
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
    (GlobalPlumbingBoundarySeam.tubeMap negative side (GlobalPlumbingBoundarySeam.lowTube ⟨a,ha⟩)) =
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (physicalPoint (localCoordinates negative (localLongitudinal negative side τ,u,v))
          (localSigma_mem negative side τ u v hτ hτ0 hu)))
  rw [GlobalPlumbingBoundarySeam.tubeMap_realization]
  have hh := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply
      (⟨polarMap (localCoordinates negative (localLongitudinal negative side τ,u,v)),
        (polarMap_mem _ (localSigma_mem negative side τ u v hτ hτ0 hu)).1⟩))
  change (if side then KinkyPlumbing.signedSwap negative (a : KinkyPlumbing.Ambient)
    else (a : KinkyPlumbing.Ambient)) = _
  have hreal : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (physicalPoint (localCoordinates negative (localLongitudinal negative side τ,u,v))
          (localSigma_mem negative side τ u v hτ hτ0 hu))) =
      polarMap (localCoordinates negative (localLongitudinal negative side τ,u,v)) := hh
  rw [hreal,polar_near_port negative side τ u v hτ hu]
  change (if side then KinkyPlumbing.signedSwap negative
    (((portCoordinates negative side p).1 : Plane),((portCoordinates negative side p).2 : Plane))
    else (((portCoordinates negative side p).1 : Plane),((portCoordinates negative side p).2 : Plane))) = _
  rw [hc]

/-- Actual whole transverse local-family matching, with a marked actual
affine longitudinal coordinate rather than a zero-section assumption. -/
theorem actualPortLocalMap_eq_localFamily (negative side : Bool) (τ : ℝ)
    (q : BoundaryPeriodicFamily.Transverse) (t : unitInterval)
    (hτ : -(gap/2) ≤ 3*portRadius*τ) (hτ0 : τ ≤ 0)
    (ht : longitudinal negative t = localLongitudinal negative side τ)
    (hp : familyCoordinates τ q ∈ portDomain negative side) :
    actualPortLocalMap negative side ⟨familyCoordinates τ q,hp⟩ =
      BoundaryPeriodicFamily.localFamily negative (t,q) := by
  have hu : |(q.1 : ℝ)| < gap :=
    (abs_lt.mpr q.1.2).trans BoundaryPeriodicFamily.width_lt_local
  unfold familyCoordinates at hp ⊢
  rw [actualPortLocalMap_eq_closedBoundaryPoint negative side τ q.1 q.2 hτ hτ0 hu hp]
  change closedBoundaryPoint negative (localLongitudinal negative side τ,q.1,q.2) _ =
    closedBoundaryPoint negative (longitudinal negative t,q.1,q.2) _
  simp only [ht]


end Poincare4D.BoundaryPeriodicPortInverse
