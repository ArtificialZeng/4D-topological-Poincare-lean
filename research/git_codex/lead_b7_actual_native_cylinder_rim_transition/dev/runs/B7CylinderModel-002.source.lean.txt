import B7ScaleSupport
import B7ScalePinned
import LocalCylinder

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.B7CylinderRim

open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead (argNear)
open SSRimCharts (polar norm_polar polar_argNear polar_reconstruct polar_rotate polar_mem_slitPlane)
open B7OuterCollar (CylinderCoords)

abbrev N : ℝ := normalRadius

theorem N_pos : 0 < N := by norm_num [N, normalRadius]

/-- On the first local arm, the large-radius coordinate has the indicated
affine radial law. The other complex coordinate is the height coordinate. -/
def armFactor (t r : ℝ) : ℝ := t + (1-t)*(2*(r-N)/r)

def height (q : Ambient) : ℝ := ‖q.2‖ / N

def recoverRadius (t r : ℝ) : ℝ := (r+2*(1-t)*N)/(2-t)

def armForward (p : CylinderCoords) : Ambient :=
  (armFactor p.2 ‖p.1.2‖ • p.1.2,polar (p.2*N) p.1.1)

def armInverse (θ : ℝ) (q : Ambient) : CylinderCoords :=
  ((argNear θ q.2,(recoverRadius (height q) ‖q.1‖ / ‖q.1‖) • q.1),height q)

def outsideForward (p : CylinderCoords) : Ambient :=
  (p.1.2,polar (p.2*N) p.1.1)

def outsideInverse (θ : ℝ) (q : Ambient) : CylinderCoords :=
  ((argNear θ q.2,q.1),height q)

def angleRoom (θ : ℝ) : Set CylinderCoords := {p | |p.1.1-θ| < Real.pi ∧ 0 < p.2}

def armRoom (θ : ℝ) : Set CylinderCoords :=
  {p | p ∈ angleRoom θ ∧ 0 < ‖p.1.2‖ ∧ p.2 < 2 ∧ 0 < armFactor p.2 ‖p.1.2‖}

def inverseRoom (θ : ℝ) : Set Ambient := {q | q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane}

theorem polar_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => polar p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 • Complex.exp ((p.2 : ℂ)*Complex.I))
  exact contDiff_fst.smul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

theorem positive_polar_slit {θ α r : ℝ} (hr : 0 < r) (ha : |α-θ| < Real.pi) :
    polar r α * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane := by
  rw [polar_rotate]
  exact polar_mem_slitPlane hr ha

theorem angleRoom_open (θ : ℝ) : IsOpen (angleRoom θ) :=
  (isOpen_lt ((continuous_fst.comp continuous_fst).sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_const continuous_snd)

theorem armForward_smoothAt {p : CylinderCoords} (hp : 0 < ‖p.1.2‖) :
    ContDiffAt ℝ ∞ armForward p := by
  have hz : ContDiffAt ℝ ∞ (fun p : CylinderCoords => p.1.2) p := contDiffAt_snd.comp p contDiffAt_fst
  have ha : ContDiffAt ℝ ∞ (fun p : CylinderCoords => p.1.1) p := contDiffAt_fst.comp p contDiffAt_fst
  have hr := ContDiffAt.norm ℝ hz (norm_pos_iff.mp hp)
  have ht : ContDiffAt ℝ ∞ (fun p : CylinderCoords => p.2) p := contDiffAt_snd
  have hes : ContDiffAt ℝ ∞ (fun p : CylinderCoords => armFactor p.2 ‖p.1.2‖) p :=
    ht.add ((contDiffAt_const.sub ht).mul
      ((contDiffAt_const.mul (hr.sub contDiffAt_const)).div hr hp.ne'))
  exact (hes.smul hz).prodMk (polar_smooth.contDiffAt.comp p ((ht.mul contDiffAt_const).prodMk ha))

theorem armRoom_open (θ : ℝ) : IsOpen (armRoom θ) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hz : Continuous (fun p : CylinderCoords => p.1.2) := continuous_snd.comp continuous_fst
  have hr : ContinuousAt (fun p : CylinderCoords => ‖p.1.2‖) p := hz.norm.continuousAt
  have ht : ContinuousAt (fun p : CylinderCoords => p.2) p := continuous_snd.continuousAt
  have hf : ContinuousAt (fun p : CylinderCoords => armFactor p.2 ‖p.1.2‖) p :=
    ht.add ((continuousAt_const.sub ht).mul
      ((continuousAt_const.mul (hr.sub continuousAt_const)).div hr hp.2.1.ne'))
  filter_upwards [(angleRoom_open θ).mem_nhds hp.1,continuousAt_const.eventually_lt hr hp.2.1,
    ht.eventually_lt continuousAt_const hp.2.2.1,continuousAt_const.eventually_lt hf hp.2.2.2]
    with q ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

theorem outsideForward_smooth : ContDiff ℝ ∞ outsideForward :=
  (contDiff_snd.comp contDiff_fst).prodMk
    (polar_smooth.comp ((contDiff_snd.mul contDiff_const).prodMk (contDiff_fst.comp contDiff_fst)))

theorem inverseRoom_nonzero {θ : ℝ} {q : Ambient} (hq : q ∈ inverseRoom θ) : q.2 ≠ 0 := by
  intro h
  have hd := (Complex.mem_slitPlane_iff_arg.mp hq).2
  exact hd (by rw [h,zero_mul])

theorem height_smoothAt {q : Ambient} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ height q :=
  (ContDiffAt.norm ℝ contDiffAt_snd hq).div_const _

theorem armInverse_smoothAt {θ : ℝ} {q : Ambient} (hq : q ∈ inverseRoom θ)
    (hu : q.1 ≠ 0) (ht : height q ≠ 2) : ContDiffAt ℝ ∞ (armInverse θ) q := by
  have hα := (SSRimCompat.contDiffAt_argNear θ hq).comp q (f := Prod.snd) contDiffAt_snd
  have hT := height_smoothAt (inverseRoom_nonzero hq)
  have hR : ContDiffAt ℝ ∞ (fun q : Ambient => ‖q.1‖) q := ContDiffAt.norm ℝ contDiffAt_fst hu
  have hρ : ContDiffAt ℝ ∞ (fun q : Ambient => recoverRadius (height q) ‖q.1‖) q :=
    (hR.add ((contDiffAt_const.mul (contDiffAt_const.sub hT)).mul contDiffAt_const)).div
      (contDiffAt_const.sub hT) (sub_ne_zero.mpr ht.symm)
  exact (hα.prodMk ((hρ.div hR (norm_ne_zero_iff.mpr hu)).smul contDiffAt_fst)).prodMk hT

theorem outsideInverse_smoothAt {θ : ℝ} {q : Ambient} (hq : q ∈ inverseRoom θ) :
    ContDiffAt ℝ ∞ (outsideInverse θ) q :=
  (((SSRimCompat.contDiffAt_argNear θ hq).comp q (f := Prod.snd) contDiffAt_snd).prodMk
    contDiffAt_fst).prodMk (height_smoothAt (inverseRoom_nonzero hq))

theorem armForward_height {p : CylinderCoords} (ht : 0 < p.2) : height (armForward p) = p.2 := by
  simp only [height,armForward,norm_polar (mul_nonneg ht.le N_pos.le),mul_div_cancel_right₀ _ N_pos.ne']

theorem outsideForward_height {p : CylinderCoords} (ht : 0 < p.2) : height (outsideForward p) = p.2 := by
  simp only [height,outsideForward,norm_polar (mul_nonneg ht.le N_pos.le),mul_div_cancel_right₀ _ N_pos.ne']

theorem armInverse_forward {θ : ℝ} {p : CylinderCoords} (hp : p ∈ armRoom θ) :
    armInverse θ (armForward p) = p := by
  have hT := armForward_height hp.1.2
  have hF := hp.2.2.2
  have hw := hp.2.1
  let w := p.1.2
  let t := p.2
  let a := armFactor t ‖w‖
  have hn : ‖a • w‖ = a*‖w‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hF]
  have hr : recoverRadius t (a*‖w‖) = ‖w‖ := by
    have hd : 2 - t ≠ 0 := sub_ne_zero.mpr hp.2.2.1.ne'
    have hnon : ‖w‖ ≠ 0 := hw.ne'
    have he : a*‖w‖ = t*‖w‖+(1-t)*(2*(‖w‖-N)) := by
      unfold a armFactor
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hnon]
    unfold recoverRadius
    rw [he]
    apply (div_eq_iff hd).2
    ring
  apply Prod.ext
  · apply Prod.ext
    · exact polar_argNear (mul_pos hp.1.2 N_pos) hp.1.1
    · change (recoverRadius (height (armForward p)) ‖a • w‖ / ‖a • w‖) • (a • w) = w
      rw [hT,hn,hr,smul_smul]
      have ha : a ≠ 0 := hF.ne'
      have hnon : ‖w‖ ≠ 0 := hw.ne'
      have he : ‖w‖ / (a*‖w‖) * a = 1 := by
        rw [div_mul_eq_mul_div,mul_comm ‖w‖ a,div_self (mul_ne_zero ha hnon)]
      rw [he,one_smul]
  · exact hT

theorem outsideInverse_forward {θ : ℝ} {p : CylinderCoords} (hp : p ∈ angleRoom θ) :
    outsideInverse θ (outsideForward p) = p :=
  Prod.ext (Prod.ext (polar_argNear (mul_pos hp.2 N_pos) hp.1) rfl) (outsideForward_height hp.2)

theorem injective_fderiv_of_eventual_left_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) : Function.Injective (fderiv ℝ f x) := by
  have hd := (((hg.differentiableAt (by simp)).hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  intro v w hv
  have h := congrArg (fderiv ℝ g (f x)) hv
  change ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) v =
    ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) w at h
  simpa only [hd,ContinuousLinearMap.id_apply] using h

theorem arm_rank {θ : ℝ} {p : CylinderCoords} (hp : p ∈ armRoom θ) :
    Function.Injective (fderiv ℝ armForward p) := by
  apply injective_fderiv_of_eventual_left_inverse (armForward_smoothAt hp.2.1)
    (armInverse_smoothAt (θ := θ) ?_ ?_ ?_)
  · filter_upwards [(armRoom_open θ).mem_nhds hp] with q hq
    exact armInverse_forward hq
  · exact positive_polar_slit (mul_pos hp.1.2 N_pos) hp.1.1
  · change armFactor p.2 ‖p.1.2‖ • p.1.2 ≠ 0
    exact smul_ne_zero hp.2.2.2.ne' (norm_pos_iff.mp hp.2.1)
  · rw [armForward_height hp.1.2]
    exact hp.2.2.1.ne

theorem outside_rank {θ : ℝ} {p : CylinderCoords} (hp : p ∈ angleRoom θ) :
    Function.Injective (fderiv ℝ outsideForward p) := by
  apply injective_fderiv_of_eventual_left_inverse outsideForward_smooth.contDiffAt
    (outsideInverse_smoothAt (θ := θ) (positive_polar_slit (mul_pos hp.2 N_pos) hp.1))
  filter_upwards [(angleRoom_open θ).mem_nhds hp] with q hq
  exact outsideInverse_forward hq

end Poincare4D.B7CylinderRim
