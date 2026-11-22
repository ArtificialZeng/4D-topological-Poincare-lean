import R11FWindingGauge
import R11FRelativeProduct

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace ReferenceWhitneyIsotopy
open scoped ContinuousMap

def normalProbe (n : ℝ) : ℂ := ((n/2 : ℝ) : ℂ)

def innerPoint {r : ℝ} (z : GaugeCircle r) : disk r :=
  ⟨z.val,sphere_subset_closedBall z.property⟩

def outerPoint {r : ℝ} (z : GaugeCircle r) : disk (2*r) :=
  ⟨2*z.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_mul,mem_sphere_zero_iff_norm.mp z.property]
    norm_num)⟩

def seamProbeParam {r n : ℝ} (hn : 0 < n) (z : GaugeCircle r) : disk r × disk n :=
  (innerPoint z,⟨normalProbe n,mem_closedBall_zero_iff.mpr (by
    rw [normalProbe,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith)⟩)

def seamProbe {S : Type} [TopologicalSpace S] {r n : ℝ}
    (ret : C(disk r × disk n,S)) (hn : 0 < n) : C(GaugeCircle r,S) :=
  ret.comp ⟨seamProbeParam hn,
    (continuous_subtype_val.subtype_mk (fun z => (innerPoint z).property)).prodMk continuous_const⟩

/-- A fixed actual Whitney ray at the outer boundary, read in the normal
coordinates of the reference sheets. The two germs must already be coherent
along this boundary. The chosen ray is sampled at one positive radius. -/
structure OuterWhitneyRay {S : Type} [TopologicalSpace S] (r n : ℝ)
    (g : C(disk (2*r),S)) (D A : Set S) where
  reference : OpenPartialHomeomorph (ℂ × ℂ) Standard
  collar : OpenPartialHomeomorph Standard S
  center_domain : ∀ z : GaugeCircle r, (2*z.val,0) ∈ reference.source ∧
    reference (2*z.val,0) ∈ collar.source
  center_read : ∀ z : GaugeCircle r, collar (reference (2*z.val,0)) = g (outerPoint z)
  sample_domain : ∀ z : GaugeCircle r, (2*z.val,normalProbe n) ∈ reference.source ∧
    reference (2*z.val,normalProbe n) ∈ collar.source
  sample_normal : ∀ z : GaugeCircle r,
    coordN (reference (2*z.val,normalProbe n)) 2 = n/2 ∧
    coordN (reference (2*z.val,normalProbe n)) 3 = 0
  d_read : ∀ x ∈ collar.source, collar x ∈ D ↔ x ∈ modelD
  a_read : ∀ x ∈ collar.source, collar x ∈ A ↔ x ∈ modelA

def OuterWhitneyRay.sample {S : Type} [TopologicalSpace S] {r n : ℝ}
    {g : C(disk (2*r),S)} {D A : Set S} (K : OuterWhitneyRay r n g D A) :
    C(GaugeCircle r,S) :=
  ⟨fun z => K.collar (K.reference (2*z.val,normalProbe n)),
    K.collar.continuousOn.comp_continuous
      (K.reference.continuousOn.comp_continuous
        ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
        (fun z => (K.sample_domain z).1)) (fun z => (K.sample_domain z).2)⟩

/-- Both measured rays use the same trivialization along the literal glued
annulus. The seam ray is obtained from the returned compact chart at its
original angular point. The rim ray is the independently fixed Whitney ray. -/
structure RelativePhaseRead {S : Type} [TopologicalSpace S] (r n : ℝ)
    (ret : C(disk r × disk n,S)) (g : C(disk (2*r),S)) (D A : Set S) where
  radius_pos : 0 < n
  outer : OuterWhitneyRay r n g D A
  tube : OpenPartialHomeomorph (ℂ × ℂ) S
  center_read : ∀ z : annulus r, (z.val,0) ∈ tube.source ∧
    tube (z.val,0) = g (annulusInDisk z)
  seam_in : ∀ z, seamProbe ret radius_pos z ∈ tube.target
  outer_in : ∀ z, outer.sample z ∈ tube.target
  seam_base : ∀ z, (tube.symm (seamProbe ret radius_pos z)).1 = z.val
  outer_base : ∀ z, (tube.symm (outer.sample z)).1 = 2*z.val
  seam_nonzero : ∀ z, (tube.symm (seamProbe ret radius_pos z)).2 ≠ 0
  outer_nonzero : ∀ z, (tube.symm (outer.sample z)).2 ≠ 0

private def normalValue {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    (e : OpenPartialHomeomorph (ℂ × ℂ) S) (f : C(X,S)) (hf : ∀ x, f x ∈ e.target) : C(X,ℂ) :=
  ⟨fun x => (e.symm (f x)).2,continuous_snd.comp
    (e.symm.continuousOn.comp_continuous f.continuous hf)⟩

def normalizePhase {X : Type} [TopologicalSpace X] (f : C(X,ℂ)) (h : ∀ x,f x ≠ 0) :
    C(X,Circle) := by
  have hnorm (x : X) : ((‖f x‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (h x)
  have hUnit (x : X) : ‖f x / ((‖f x‖ : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (h x))]
  exact ⟨fun x => ⟨f x / ((‖f x‖ : ℝ) : ℂ),mem_sphere_zero_iff_norm.mpr (hUnit x)⟩,
    (f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) hnorm).subtype_mk
      (fun x => mem_sphere_zero_iff_norm.mpr (hUnit x))⟩

section Read
variable {S : Type} [TopologicalSpace S] {r n : ℝ} {ret : C(disk r × disk n,S)}
    {g : C(disk (2*r),S)} {D A : Set S} (K : RelativePhaseRead r n ret g D A)

def RelativePhaseRead.seamGauge : C(GaugeCircle r,Circle) :=
  normalizePhase (normalValue K.tube (seamProbe ret K.radius_pos) K.seam_in) K.seam_nonzero

def RelativePhaseRead.outerGauge : C(GaugeCircle r,Circle) :=
  normalizePhase (normalValue K.tube K.outer.sample K.outer_in) K.outer_nonzero

/-- Compare the winding of the prescribed outer Whitney ray with the
winding read from the H4-compatible seam marking. -/
def RelativePhaseRead.defect (hr : 0 < r) : ℤ :=
  gaugeWinding hr K.outerGauge - gaugeWinding hr K.seamGauge

theorem RelativePhaseRead.defect_zero_iff_extensions (hr : 0 < r) :
    K.defect hr = 0 ↔ RelativeGaugeExtension hr K.seamGauge K.outerGauge := by
  rw [relativeGaugeExtension_iff_winding]
  unfold RelativePhaseRead.defect
  rw [sub_eq_zero,eq_comm]

end Read
end Poincare4D.R11F
