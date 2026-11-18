import H1I3DiskSource

noncomputable section
open Set Function Metric Topology
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I3Collar
open I3DiskSource

/-- The actual complex annulus, with both walls included. -/
abbrev CollarAnnulus (r : ℝ) := {z : ℂ // r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

def diskRadius (z : ClosedDisk) : ℝ := ‖(z : ℂ)‖

theorem diskRadius_le (z : ClosedDisk) : diskRadius z ≤ 1 := by
  simpa only [diskRadius,Metric.mem_closedBall,dist_zero_right] using z.property

theorem diskRadius_continuous : Continuous diskRadius :=
  continuous_subtype_val.norm

def diskInAnnulus {r : ℝ} (z : ClosedDisk) (h : r ≤ diskRadius z) : CollarAnnulus r :=
  ⟨z.val,h,diskRadius_le z⟩

def innerRegion (u : ℝ) : Set ClosedDisk := {z | diskRadius z ≤ u}

def middleRegion (u v : ℝ) : Set ClosedDisk :=
  {z | u ≤ diskRadius z ∧ diskRadius z ≤ v}

def outerRegion (v : ℝ) : Set ClosedDisk := {z | v ≤ diskRadius z}

theorem innerRegion_closed (u : ℝ) : IsClosed (innerRegion u) :=
  isClosed_le diskRadius_continuous continuous_const

theorem outerRegion_closed (v : ℝ) : IsClosed (outerRegion v) :=
  isClosed_le continuous_const diskRadius_continuous

theorem middleRegion_closed (u v : ℝ) : IsClosed (middleRegion u v) :=
  (outerRegion_closed u).inter (innerRegion_closed v)

def innerPoint {u : ℝ} (hu : 0 < u) (z : ClosedDisk) (hz : z ∈ innerRegion u) : ClosedDisk :=
  ⟨u⁻¹ • z.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu)]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hu.le)).trans
      (inv_mul_cancel₀ hu.ne').le⟩

theorem innerPoint_continuous {u : ℝ} (hu : 0 < u) :
    Continuous (fun z : innerRegion u => innerPoint hu z.val z.property) := by
  apply Continuous.subtype_mk
  have hz : Continuous (fun z : innerRegion u => (z.val : ℂ)) :=
    (continuous_subtype_val : Continuous (Subtype.val : ClosedDisk → ℂ)).comp
      (continuous_subtype_val : Continuous (Subtype.val : innerRegion u → ClosedDisk))
  have hc : Continuous (fun _ : innerRegion u => u⁻¹) := continuous_const
  exact hc.smul hz

def middleRadius (u v t : ℝ) : ℝ := 1 - (1-v) * ((t-u)/(v-u))

theorem middleRadius_inner (u v : ℝ) : middleRadius u v u = 1 := by
  simp [middleRadius]

theorem middleRadius_outer {u v : ℝ} (huv : u < v) : middleRadius u v v = v := by
  rw [middleRadius,div_self (sub_ne_zero.mpr huv.ne')]
  ring

theorem middleRadius_mem {u v t : ℝ} (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Icc u v) : middleRadius u v t ∈ Icc v 1 := by
  have h₀ : 0 ≤ (t-u)/(v-u) :=
    div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr huv.le)
  have h₁ : (t-u)/(v-u) ≤ 1 :=
    (div_le_one (sub_pos.mpr huv)).mpr (sub_le_sub_right ht.2 u)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hv)
  have h₃ := mul_nonneg (sub_nonneg.mpr hv) h₀
  exact ⟨by unfold middleRadius; linarith,by unfold middleRadius; linarith⟩

theorem middleRadius_continuous (u v : ℝ) : Continuous (middleRadius u v) :=
  continuous_const.sub (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))

def middlePoint {r u v : ℝ} (hu : 0 < u) (huv : u < v) (hrv : r ≤ v) (hv : v ≤ 1)
    (z : ClosedDisk) (hz : z ∈ middleRegion u v) : CollarAnnulus r :=
  ⟨(middleRadius u v (diskRadius z)/diskRadius z) • z.val, by
    have hn : 0 < diskRadius z := hu.trans_le hz.1
    have hρ := middleRadius_mem huv hv hz
    have hρ0 : 0 ≤ middleRadius u v (diskRadius z) := hu.le.trans (huv.le.trans hρ.1)
    have he : ‖(middleRadius u v (diskRadius z)/diskRadius z) • z.val‖ =
        middleRadius u v (diskRadius z) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hρ0 hn.le)]
      change _ / diskRadius z * diskRadius z = _
      exact div_mul_cancel₀ _ hn.ne'
    rw [he]
    exact ⟨hrv.trans hρ.1,hρ.2⟩⟩

theorem middlePoint_continuous {r u v : ℝ} (hu : 0 < u) (huv : u < v) (hrv : r ≤ v)
    (hv : v ≤ 1) :
    Continuous (fun z : middleRegion u v => middlePoint hu huv hrv hv z.val z.property) := by
  apply Continuous.subtype_mk
  have hrad : Continuous (fun z : middleRegion u v => diskRadius z.val) :=
    diskRadius_continuous.comp continuous_subtype_val
  exact (((middleRadius_continuous u v).comp hrad).div hrad
    (fun z => (hu.trans_le z.property.1).ne')).smul
      (continuous_subtype_val.comp continuous_subtype_val)

theorem radius_innerPoint_at_wall {u : ℝ} (hu : 0 < u) (z : ClosedDisk)
    (h : diskRadius z = u) : diskRadius (innerPoint hu z h.le) = 1 := by
  change ‖u⁻¹ • z.val‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu)]
  change u⁻¹ * diskRadius z = 1
  rw [h,inv_mul_cancel₀ hu.ne']

theorem middlePoint_inner_wall {r u v : ℝ} (hu : 0 < u) (huv : u < v) (hrv : r ≤ v)
    (hv : v ≤ 1) (z : ClosedDisk) (h : diskRadius z = u) :
    middlePoint hu huv hrv hv z ⟨h.ge,h.le.trans huv.le⟩ =
      diskInAnnulus (innerPoint hu z h.le)
        ((hrv.trans hv).trans (radius_innerPoint_at_wall hu z h).ge) := by
  apply Subtype.ext
  change (middleRadius u v (diskRadius z)/diskRadius z) • z.val = u⁻¹ • z.val
  rw [h,middleRadius_inner,one_div]

theorem middlePoint_outer_wall {r u v : ℝ} (hu : 0 < u) (huv : u < v) (hrv : r ≤ v)
    (hv : v ≤ 1) (z : ClosedDisk) (h : diskRadius z = v) :
    middlePoint hu huv hrv hv z ⟨huv.le.trans h.ge,h.le⟩ =
      diskInAnnulus z (hrv.trans h.ge) := by
  apply Subtype.ext
  change (middleRadius u v (diskRadius z)/diskRadius z) • z.val = z.val
  rw [h,middleRadius_outer huv,div_self (hu.trans huv).ne',one_smul]

end Poincare4D.H1.Handle.I3Collar
