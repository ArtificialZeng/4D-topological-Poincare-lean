import WholeCoreFingerMove

/-! A concrete auxiliary disk and arc for the relative connected finger.
One transverse interior intersection with the ENTIRE source is pushed out
through the actual boundary of this disk, while the two new self-intersection
pairs are the ones already computed in WholeCoreFingerMove. This is not a
complement-group assertion or the general Freedman disk-pushing theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.AuxiliaryDiskFingerMove
open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)

def vertical (q : ℝ) : Plane := ⟨0,q⟩

@[simp] theorem norm_vertical (q : ℝ) : ‖vertical q‖ = |q| := by
  have h : vertical q = (q : Plane)*Complex.I := by apply Complex.ext <;> simp [vertical]
  rw [h,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]

@[simp] theorem vertical_zero : vertical 0 = 0 := by apply Complex.ext <;> simp [vertical]

def b : ℝ := 1/128
abbrev AuxDisk := closedBall (0 : Plane) (a/2)

def diskPoint (w : Plane) : Ambient := (⟨1,b⟩,w+vertical (2*a))

theorem b_sq : b^2 = a := by norm_num [b,a]

def disk : C(AuxDisk,Ambient) :=
  ⟨fun w => diskPoint w, by unfold diskPoint; fun_prop⟩

theorem isClosedEmbedding_disk : IsClosedEmbedding disk := by
  apply disk.continuous.isClosedEmbedding
  intro w v h
  apply Subtype.ext
  exact add_right_cancel (congrArg Prod.snd h)

/-- This uses the whole relative immersion, not a restriction to two sheets. -/
theorem map_eq_diskPoint_iff (t : ℝ) (z w : Plane) :
    RelativeConnectedFinger.map t z = diskPoint w ↔
      (z = ConnectedFinger.positiveSource b ∧ w = vertical (-(t+a))) ∨
      (z = ConnectedFinger.negativeSource b ∧ w = vertical (t-3*a)) := by
  constructor
  · intro h
    have hx : z.re^2 = 1 := by
      simpa only [RelativeConnectedFinger.map,diskPoint,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,mul_one,zero_add,add_zero,sub_self] using congrArg (fun p : Ambient => p.1.re) h
    have hy : z.im = b := by
      simpa only [RelativeConnectedFinger.map,diskPoint,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,mul_one,zero_add,add_zero,sub_self] using congrArg (fun p : Ambient => p.1.im) h
    rcases sq_eq_one_iff.mp hx with hx | hx
    all_goals
      have hp := RelativeConnectedFinger.map_eq_polynomial (t := t) (z := z)
        (by rw [hx]; norm_num) (by rw [hy]; norm_num [b])
      rw [hp] at h
    · left
      refine ⟨Complex.ext (by simpa using hx) (by simpa using hy),?_⟩
      have hr := congrArg (fun p : Ambient => p.2.re) h
      have hi := congrArg (fun p : Ambient => p.2.im) h
      simp only [ConnectedFinger.map_snd_re,ConnectedFinger.map_snd_im,diskPoint,Complex.add_re,Complex.add_im,vertical,hx,hy,b_sq,one_pow,mul_zero,sub_self,one_mul,add_zero] at hr hi
      apply Complex.ext <;> simp only [vertical] <;> linarith
    · right
      refine ⟨Complex.ext (by simpa using hx) (by simpa using hy),?_⟩
      have hr := congrArg (fun p : Ambient => p.2.re) h
      have hi := congrArg (fun p : Ambient => p.2.im) h
      simp only [ConnectedFinger.map_snd_re,ConnectedFinger.map_snd_im,diskPoint,Complex.add_re,Complex.add_im,vertical,hx,hy,b_sq,neg_one_sq,mul_zero,sub_self,one_mul,neg_mul,add_zero] at hr hi
      apply Complex.ext <;> simp only [vertical] <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals
      rw [RelativeConnectedFinger.map_eq_polynomial (by norm_num) (by norm_num [b])]
      apply Prod.ext <;> apply Complex.ext <;>
        simp [diskPoint,vertical,ConnectedFinger.map,b,RelativeConnectedFinger.a,-Complex.ofReal_pow]; ring

theorem map_eq_disk_iff (t : ActualConnectedFinger.Time) (z : Plane) (w : AuxDisk) :
    RelativeConnectedFinger.map t z = disk w ↔
      z = ConnectedFinger.positiveSource b ∧
        (w : Plane) = vertical (-(t.val+a)) := by
  change RelativeConnectedFinger.map t z = diskPoint w ↔ _
  rw [map_eq_diskPoint_iff]
  constructor
  · rintro (h|⟨_,he⟩)
    · exact h
    · have hb := mem_closedBall_zero_iff.mp w.2
      have hm : |(w : Plane).im| ≤ a/2 := (Complex.abs_im_le_norm _).trans hb
      rw [he] at hm
      change |t.val-3*a| ≤ a/2 at hm
      have ht := t.2.2
      have hab := (abs_le.mp hm).1
      exfalso
      linarith [a_pos]
  · exact Or.inl

/-- There is exactly one initial intersection, and it lies at the center of Δ. -/
theorem initial_intersection_iff (z : Plane) (w : AuxDisk) :
    RelativeConnectedFinger.map (-a) z = disk w ↔
      z = ConnectedFinger.positiveSource b ∧ (w : Plane) = 0 := by
  simpa [ActualConnectedFinger.initialTime] using map_eq_disk_iff ActualConnectedFinger.initialTime z w

/-- The ENTIRE connected source has become disjoint from Δ at the final time. -/
theorem final_disjoint (z : Plane) (w : AuxDisk) :
    RelativeConnectedFinger.map a z ≠ disk w := by
  intro h
  have he := (map_eq_disk_iff ActualConnectedFinger.finalTime z w).mp h
  have hb := mem_closedBall_zero_iff.mp w.2
  have hm := (Complex.abs_im_le_norm (w : Plane)).trans hb
  rw [he.2] at hm
  change |-(a+a)| ≤ a/2 at hm
  have hp : 0 < a := a_pos
  rw [abs_of_nonpos (by linarith : -(a+a) ≤ 0)] at hm
  linarith

/-- The entire intersection criterion during the motion. -/
theorem meets_disk_iff (t : ActualConnectedFinger.Time) :
    (∃ (z : Plane) (w : AuxDisk), RelativeConnectedFinger.map t z = disk w) ↔
      t.val ≤ -a/2 := by
  constructor
  · rintro ⟨z,w,h⟩
    have he := (map_eq_disk_iff t z w).mp h
    have hn := (Complex.abs_im_le_norm (w : Plane)).trans (mem_closedBall_zero_iff.mp w.2)
    rw [he.2] at hn
    change |-(t.val+a)| ≤ a/2 at hn
    have ha := (abs_le.mp hn).1
    linarith
  · intro ht
    let w : AuxDisk := ⟨vertical (-(t.val+a)), mem_closedBall_zero_iff.mpr (by
      rw [norm_vertical]
      rw [abs_of_nonpos (by linarith [t.2.1] : -(t.val+a) ≤ 0)]
      linarith)⟩
    exact ⟨ConnectedFinger.positiveSource b,w,(map_eq_disk_iff t _ _).mpr ⟨rfl,rfl⟩⟩

/-- An explicit radial arc in Δ from the original intersection to ∂Δ. -/
def exitArc (u : unitInterval) : AuxDisk :=
  ⟨vertical (-(u.val*(a/2))), mem_closedBall_zero_iff.mpr (by
    rw [norm_vertical]
    rw [abs_of_nonpos (by nlinarith [u.2.1,a_pos] : -(u.val*(a/2)) ≤ 0)]
    nlinarith [u.2.2,a_pos])⟩

theorem exitArc_zero : (exitArc 0 : Plane) = 0 := by apply Complex.ext <;> simp [exitArc,vertical]
theorem exitArc_one_sphere : (exitArc 1 : Plane) ∈ sphere (0 : Plane) (a/2) := by
  rw [mem_sphere_zero_iff_norm]
  change ‖vertical (-((1:ℝ)*(a/2)))‖ = a/2
  rw [norm_vertical]
  rw [abs_of_nonpos (by linarith [a_pos] : -((1:ℝ)*(a/2)) ≤ 0)]
  ring

def exitTime (u : unitInterval) : ActualConnectedFinger.Time :=
  ⟨-a+u.val*(a/2),by constructor <;> nlinarith [u.2.1,u.2.2,a_pos]⟩

theorem follows_exitArc (u : unitInterval) :
    RelativeConnectedFinger.map (exitTime u) (ConnectedFinger.positiveSource b) = disk (exitArc u) := by
  apply (map_eq_disk_iff _ _ _).mpr
  refine ⟨rfl,?_⟩
  change vertical (-(u.val*(a/2))) = vertical (-((-a+u.val*(a/2))+a))
  congr 1
  ring


/-- The initial auxiliary intersection has genuinely independent tangent
planes, before transport through the explicit smooth normalization. -/
def initialFrame : Ambient →L[ℝ] Ambient :=
  (ConnectedFinger.derivative (-a) (ConnectedFinger.positiveSource b)).coprod
    (ContinuousLinearMap.inr ℝ Plane Plane)

theorem initialFrame_injective : Function.Injective initialFrame := by
  intro p q h
  have hr := congrArg (fun x : Ambient => x.1.re) h
  have hi := congrArg (fun x : Ambient => x.1.im) h
  simp only [initialFrame,ContinuousLinearMap.coprod_apply,Prod.fst_add,ContinuousLinearMap.inr_apply,ConnectedFinger.derivative_fst_re,
    ConnectedFinger.derivative_fst_im,ConnectedFinger.positiveSource_re,add_zero, mul_one] at hr hi
  have he : p.1 = q.1 := Complex.ext (by linarith) hi
  have hs := congrArg Prod.snd h
  simp only [initialFrame,ContinuousLinearMap.coprod_apply,Prod.snd_add,
    ContinuousLinearMap.inr_apply,he] at hs
  exact Prod.ext he (add_left_cancel hs)

theorem hasFDerivAt_diskPoint (w : Plane) :
    HasFDerivAt diskPoint (ContinuousLinearMap.inr ℝ Plane Plane) w := by
  convert (hasFDerivAt_const (⟨1,b⟩ : Plane) w).prodMk
    ((hasFDerivAt_id w).add_const (vertical (2*a))) using 1
  · rfl
  · ext u <;> simp

/-- The displayed frame is the derivative of the actual initial immersion
and the actual auxiliary disk; no transverse label is supplied as input. -/
theorem initialFrame_eq_actual : initialFrame =
    (fderiv ℝ (RelativeConnectedFinger.map (-a)) (ConnectedFinger.positiveSource b)).coprod
      (fderiv ℝ diskPoint 0) := by
  have he : RelativeConnectedFinger.map (-a) = ConnectedFinger.map (-a) := by
    funext z
    exact RelativeConnectedFinger.map_initial z
  rw [he,ConnectedFinger.fderiv_map,(hasFDerivAt_diskPoint 0).fderiv]
  rfl

end Poincare4D.CoreReembedding.AuxiliaryDiskFingerMove
