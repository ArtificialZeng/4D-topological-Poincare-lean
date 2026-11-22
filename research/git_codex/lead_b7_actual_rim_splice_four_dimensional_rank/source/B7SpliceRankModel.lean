import B7SpliceRankTarget
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7SpliceRank

open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap)
open SmoothStageLead (argNear)
open SSRimCharts (polar norm_polar polar_argNear polar_rotate polar_mem_slitPlane)
open B7RimGerm (radialDepth)
open B7SectorSplice (Scale normalXY normal_full_rank normal_contDiffAt realCoords rad_im)
open SSLeafPow (pow32 pow23 sector halfPlane)

def wNormal (P : Scale) (w : E4) : ℂ :=
  B7SectorSplice.normal P (pow32 (B7RimGerm.normal w))

def polarLift (P : Scale) (r : ℝ) (w : E4) : Ambient :=
  ((w 1 : ℂ) + ((wNormal P w).im : ℂ) * Complex.I, polar (r + (wNormal P w).re) (w 3))

def hostOut (P : Scale) (r : ℝ) (w : E4) : E4 := expMap (ambientEquiv (polarLift P r w))

def readBack (inv : ℂ → ℂ) (r θ : ℝ) (q : Ambient) : E4 :=
  let w := pow23 (inv (radialDepth r q))
  !₂[w.re,q.1.re,w.im,argNear θ q.2]

theorem pow32_contDiffAt {z : ℂ} (hz : z ∈ halfPlane) (hn : z ≠ 0) :
    ContDiffAt ℝ ∞ pow32 z := by
  have h : z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    have ha : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz
    exact ⟨fun he => by rw [he,abs_of_pos Real.pi_pos] at ha; linarith [Real.pi_pos],hn⟩
  apply SSLeafPow.contDiffOn_pow32.contDiffAt
  exact (Complex.isOpen_slitPlane.inter isOpen_compl_singleton).mem_nhds ⟨h,hn⟩

theorem pow23_contDiffAt {u : ℂ} (hu : u ∈ sector) (hn : u ≠ 0) :
    ContDiffAt ℝ ∞ pow23 u :=
  SSLeafPow.contDiffOn_pow23.contDiffAt
    ((Complex.isOpen_slitPlane.inter isOpen_compl_singleton).mem_nhds
      ⟨SSRimCompat.sector_mem_slitPlane hu hn,hn⟩)

theorem polarLift_contDiffAt (P : Scale) (r : ℝ) {w : E4}
    (hw : B7RimGerm.normal w ∈ halfPlane) (hn : B7RimGerm.normal w ≠ 0) :
    ContDiffAt ℝ ∞ (polarLift P r) w := by
  have hz : pow32 (B7RimGerm.normal w) ≠ 0 := by
    intro he
    have h := SSLeafPow.pow23_pow32 hw
    rw [he] at h
    apply hn
    simpa [pow23, Complex.zero_cpow (by norm_num : (2 / 3 : ℂ) ≠ 0)] using h.symm
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun w : E4 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcoe (i : Fin 4) : ContDiff ℝ ∞ (fun w : E4 => (w i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hproj i)
  have hN : ContDiff ℝ ∞ B7RimGerm.normal :=
    (hcoe 0).add ((hcoe 2).mul contDiff_const)
  have hPow : ContDiffAt ℝ ∞ (fun w : E4 => pow32 (B7RimGerm.normal w)) w :=
    (pow32_contDiffAt hw hn).comp w hN.contDiffAt
  have hW : ContDiffAt ℝ ∞ (wNormal P) w :=
    (normal_contDiffAt P (SSLeafPow.pow32_mem hw) hz).comp w hPow
  have hr : ContDiffAt ℝ ∞ (fun w => r + (wNormal P w).re) w :=
    contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp w hW)
  have hi : ContDiffAt ℝ ∞ (fun w => (wNormal P w).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w hW
  have hphase : ContDiff ℝ ∞ (fun w : E4 => (Circle.exp (w 3) : ℂ)) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((hcoe 3).mul contDiff_const)
  exact ((hcoe 1).contDiffAt.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp w hi).mul
    contDiffAt_const)).prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp w hr).mul hphase.contDiffAt)

theorem hostOut_contDiffAt (P : Scale) (r : ℝ) {w : E4}
    (hw : B7RimGerm.normal w ∈ halfPlane) (hn : B7RimGerm.normal w ≠ 0) :
    ContDiffAt ℝ ∞ (hostOut P r) w :=
  contDiff_expMap.contDiffAt.comp w (ambientEquiv.contDiff.contDiffAt.comp w
    (polarLift_contDiffAt P r hw hn))

/-- The accepted positive two-dimensional determinant supplies a smooth
inverse on an open full-model neighborhood of each nonzero sector point. -/
theorem exists_smooth_inverse (P : Scale) {u : ℂ} (hu : u ∈ sector) (hn : u ≠ 0) :
    ∃ inv : ℂ → ℂ, ContDiffAt ℝ ∞ inv (B7SectorSplice.normal P u) ∧
      (fun v => inv (B7SectorSplice.normal P v)) =ᶠ[𝓝 u] id := by
  let v := realCoords u
  have hsm : ContDiffAt ℝ ∞ (normalXY P) v := by
    have hc : ContDiffAt ℝ ∞ (B7SectorSplice.normal P) (realCoords.symm v) := by
      change ContDiffAt ℝ ∞ (B7SectorSplice.normal P) (realCoords.symm (realCoords u))
      rw [realCoords.symm_apply_apply]
      exact normal_contDiffAt P hu hn
    exact realCoords.contDiff.contDiffAt.comp v (hc.comp v realCoords.symm.contDiff.contDiffAt)
  let L := fderiv ℝ (normalXY P) v
  have hL : Injective L := normal_full_rank P hu hn
  have hsurj : Surjective L := LinearMap.injective_iff_surjective.mp hL
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr hsurj)
  have hD : HasFDerivAt (normalXY P) (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) v := by
    have he : (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
      exact ContinuousLinearEquiv.coe_ofBijective L _ _
    rw [he]
    exact (hsm.differentiableAt (by simp)).hasFDerivAt
  let e := hsm.toOpenPartialHomeomorph (normalXY P) hD (by simp)
  let inv := fun y : ℂ => realCoords.symm (e.symm (realCoords y))
  have hsrc : v ∈ e.source := hsm.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hs : ContDiffAt ℝ ∞ e.symm (realCoords (B7SectorSplice.normal P u)) := by
    have he : (e.symm : (ℝ × ℝ) → (ℝ × ℝ)) = hsm.localInverse hD (by simp) := rfl
    rw [he]
    have hf := hsm.to_localInverse hD (by simp)
    have hv : normalXY P v = realCoords (B7SectorSplice.normal P u) := by
      change realCoords (B7SectorSplice.normal P (realCoords.symm (realCoords u))) = _
      rw [realCoords.symm_apply_apply]
    rw [hv] at hf
    exact hf
  refine ⟨inv,realCoords.symm.contDiff.contDiffAt.comp _ (hs.comp _ realCoords.contDiff.contDiffAt),?_⟩
  filter_upwards [realCoords.continuous.continuousAt.eventually
    (e.open_source.mem_nhds hsrc)] with y hy
  change realCoords.symm (e.symm (realCoords (B7SectorSplice.normal P y))) = y
  have ht : realCoords (B7SectorSplice.normal P y) = e (realCoords y) := by
    change _ = normalXY P (realCoords y)
    unfold normalXY
    rw [realCoords.symm_apply_apply]
  rw [ht,e.left_inv hy,realCoords.symm_apply_apply]

theorem radialDepth_contDiffAt (r : ℝ) {q : Ambient} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (radialDepth r) q := by
  have hn : ContDiffAt ℝ ∞ (fun q : Ambient => ‖q.2‖) q :=
    (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
  have hi : ContDiffAt ℝ ∞ (fun q : Ambient => q.1.im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q (f := Prod.fst) contDiffAt_fst
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q (hn.sub contDiffAt_const)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hi).mul contDiffAt_const)

theorem readBack_contDiffAt (inv : ℂ → ℂ) (r θ : ℝ) {q : Ambient}
    (ha : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane)
    (hi : ContDiffAt ℝ ∞ inv (radialDepth r q))
    (hsec : inv (radialDepth r q) ∈ sector) (hn : inv (radialDepth r q) ≠ 0) :
    ContDiffAt ℝ ∞ (readBack inv r θ) q := by
  have hq : q.2 ≠ 0 := fun h => Complex.slitPlane_ne_zero ha (by simp [h])
  have hnorm := (pow23_contDiffAt hsec hn).comp q (hi.comp q (radialDepth_contDiffAt r hq))
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp q hnorm
  · exact Complex.reCLM.contDiff.contDiffAt.comp q (f := Prod.fst) contDiffAt_fst
  · exact Complex.imCLM.contDiff.contDiffAt.comp q hnorm
  · exact (SSRimCompat.contDiffAt_argNear θ ha).comp q (f := Prod.snd) contDiffAt_snd

theorem polarLift_normal (P : Scale) (r : ℝ) {w : E4}
    (hr : 0 < r + (wNormal P w).re) : radialDepth r (polarLift P r w) = wNormal P w := by
  unfold radialDepth
  rw [show ‖(polarLift P r w).2‖ = r + (wNormal P w).re from norm_polar hr.le _]
  have hi : (polarLift P r w).1.im = (wNormal P w).im := by simp [polarLift]
  rw [hi,add_sub_cancel_left,Complex.re_add_im]

theorem readBack_polarLift (P : Scale) (r θ : ℝ) {w : E4} {inv : ℂ → ℂ}
    (hr : 0 < r + (wNormal P w).re) (ht : |w 3 - θ| < Real.pi)
    (hw : B7RimGerm.normal w ∈ halfPlane)
    (hi : inv (wNormal P w) = pow32 (B7RimGerm.normal w)) :
    readBack inv r θ (polarLift P r w) = w := by
  unfold readBack
  rw [polarLift_normal P r hr, hi, SSLeafPow.pow23_pow32 hw]
  have harg : argNear θ (polarLift P r w).2 = w 3 := polar_argNear hr ht
  rw [harg]
  ext i
  fin_cases i <;> simp [polarLift,B7RimGerm.normal]

end Poincare4D.B7SpliceRank
