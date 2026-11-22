import R10FH4Port
import H3TargetR4
import ReferenceWhitneyIsotopy
import Poincare4D.CircleDegreeWinding
import Poincare4D.FreeNormalLoopClassification

/-!
T4 (Part 1): Self-contained Whitney framing gauge, winding defect, and annular
phase comparison types over `R10FH4Port` + `H3TargetR4`, matching Row 11's
`FOR_ROW10.md` specification without creating an import cycle.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval Topology

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree)
open ReferenceWhitneyIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open FramingInvariant CircleDegreeWinding NativeWindingTransport CircleHomologyWinding

abbrev GaugeCircle (r : ℝ) := sphere (0 : ℂ) r
abbrev disk (r : ℝ) := closedBall (0 : ℂ) r

def annulus (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * r}

def annulusInDisk {r : ℝ} (z : annulus r) : disk (2 * r) :=
  ⟨z.val, mem_closedBall_zero_iff.mpr z.property.2⟩

def rootR (Q : LevelTree) : ℝ :=
  FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)

def normalProbe (n : ℝ) : ℂ := ((n / 2 : ℝ) : ℂ)

def innerPoint {r : ℝ} (z : GaugeCircle r) : disk r :=
  ⟨z.val, sphere_subset_closedBall z.property⟩

def outerPoint {r : ℝ} (z : GaugeCircle r) : disk (2 * r) :=
  ⟨2 * z.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_mul, mem_sphere_zero_iff_norm.mp z.property]
    norm_num)⟩

def seamProbeParam {r n : ℝ} (hn : 0 < n) (z : GaugeCircle r) : disk r × disk n :=
  (innerPoint z, ⟨normalProbe n, mem_closedBall_zero_iff.mpr (by
    rw [normalProbe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith)⟩)

def seamProbe {S : Type} [TopologicalSpace S] {r n : ℝ}
    (ret : C(disk r × disk n, S)) (hn : 0 < n) : C(GaugeCircle r, S) :=
  ret.comp ⟨seamProbeParam hn,
    (continuous_subtype_val.subtype_mk (fun z => (innerPoint z).property)).prodMk continuous_const⟩

private def radialPoint {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : GaugeCircle r) : annulus r :=
  ⟨((1 + t.val : ℝ) : ℂ) * x.val, by
    have hpos : 0 < 1 + t.val := by linarith [t.property.1]
    change r ≤ ‖((1 + t.val : ℝ) : ℂ) * x.val‖ ∧ ‖((1 + t.val : ℝ) : ℂ) * x.val‖ ≤ 2 * r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      mem_sphere_zero_iff_norm.mp x.property]
    constructor <;> nlinarith [t.property.1, t.property.2]⟩

private theorem radialPoint_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (fun z : unitInterval × GaugeCircle r => radialPoint hr z.1 z.2) :=
  ((Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def gaugeTime {r : ℝ} (hr : 0 < r) (z : annulus r) : unitInterval :=
  ⟨‖z.val‖ / r - 1, by
    constructor
    · have h : 1 ≤ ‖z.val‖ / r := (le_div_iff₀ hr).mpr (by simpa using z.property.1)
      linarith
    · have h : ‖z.val‖ / r ≤ 2 := (div_le_iff₀ hr).mpr z.property.2
      linarith⟩

private def gaugeDirection {r : ℝ} (hr : 0 < r) (z : annulus r) : GaugeCircle r :=
  ⟨((r / ‖z.val‖ : ℝ) : ℂ) * z.val, by
    have hz := hr.trans_le z.property.1
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hr hz).le]
    field_simp⟩

private theorem radial_norm {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : GaugeCircle r) :
    ‖(radialPoint hr t x).val‖ = (1 + t.val) * r := by
  have hpos : 0 < 1 + t.val := by linarith [t.property.1]
  change ‖((1 + t.val : ℝ) : ℂ) * x.val‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    mem_sphere_zero_iff_norm.mp x.property]

def RelativeGaugeExtension {G : Type} [TopologicalSpace G] {r : ℝ} (hr : 0 < r)
    (inner outer : C(GaugeCircle r, G)) : Prop :=
  ∃ E : C(annulus r, G), (∀ z, E (radialPoint hr 0 z) = inner z) ∧
    ∀ z, E (radialPoint hr 1 z) = outer z

theorem relativeGaugeExtension_iff_homotopic {G : Type} [TopologicalSpace G] {r : ℝ} (hr : 0 < r)
    (inner outer : C(GaugeCircle r, G)) :
    RelativeGaugeExtension hr inner outer ↔ inner.Homotopic outer := by
  constructor
  · rintro ⟨E, h₀, h₁⟩
    exact ⟨{ toContinuousMap := E.comp ⟨_, radialPoint_continuous hr⟩
             map_zero_left := h₀
             map_one_left := h₁ }⟩
  · rintro ⟨H⟩
    have ht : Continuous (gaugeTime hr) :=
      (((continuous_norm.comp continuous_subtype_val).div_const r).sub continuous_const).subtype_mk _
    have hd : Continuous (gaugeDirection hr) :=
      ((Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_norm.comp continuous_subtype_val)
        (fun z : annulus r => (hr.trans_le z.property.1).ne'))).mul
        continuous_subtype_val).subtype_mk _
    let E := H.toContinuousMap.comp ⟨_, ht.prodMk hd⟩
    have he (t : unitInterval) (z : GaugeCircle r) : E (radialPoint hr t z) = H (t, z) := by
      have h1 : gaugeTime hr (radialPoint hr t z) = t := by
        apply Subtype.ext
        change ‖(radialPoint hr t z).val‖ / r - 1 = t.val
        rw [radial_norm, mul_div_assoc, div_self hr.ne', mul_one]; ring
      have h2 : gaugeDirection hr (radialPoint hr t z) = z := by
        apply Subtype.ext
        change ((r / ‖(radialPoint hr t z).val‖ : ℝ) : ℂ) *
          (((1 + t.val : ℝ) : ℂ) * z.val) = z.val
        rw [radial_norm, ← mul_assoc, ← Complex.ofReal_mul]
        have hpos : 0 < 1 + t.val := by linarith [t.property.1]
        have hmul : r / ((1 + t.val) * r) * (1 + t.val) = 1 := by field_simp
        rw [hmul, Complex.ofReal_one, one_mul]
      change H (gaugeTime hr (radialPoint hr t z), gaugeDirection hr (radialPoint hr t z)) = _
      rw [h1, h2]
    exact ⟨E, fun z => (he 0 z).trans (H.apply_zero z), fun z => (he 1 z).trans (H.apply_one z)⟩

def unitGaugeCircle {r : ℝ} (hr : 0 < r) : GaugeCircle r ≃ₜ Circle where
  toFun z := ⟨(1 / (r : ℂ)) * z.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp z.property]
    field_simp)⟩
  invFun z := ⟨(r : ℂ) * z.val, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]⟩
  left_inv z := by
    apply Subtype.ext
    change (r : ℂ) * ((1 / (r : ℂ)) * z.val) = z.val
    have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  right_inv z := by
    apply Subtype.ext
    change (1 / (r : ℂ)) * ((r : ℂ) * z.val) = z.val
    have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

private def angularModel : loopCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

private def gaugedAngle {r : ℝ} (hr : 0 < r) (φ : C(GaugeCircle r, Circle)) :
    C(loopCircle, loopCircle) :=
  (angularModel.symm : C(Circle, loopCircle)).comp
    (φ.comp (((unitGaugeCircle hr).trans angularModel.symm).symm : C(loopCircle, GaugeCircle r)))

def gaugeWinding {r : ℝ} (hr : 0 < r) (φ : C(GaugeCircle r, Circle)) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath ⟦baseCircleLoop.map (gaugedAngle hr φ).continuous⟧)

theorem relativeGaugeExtension_iff_winding {r : ℝ} (hr : 0 < r)
    (φ ψ : C(GaugeCircle r, Circle)) :
    RelativeGaugeExtension hr φ ψ ↔ gaugeWinding hr φ = gaugeWinding hr ψ := by
  let e := (unitGaugeCircle hr).trans angularModel.symm
  have hhom : (gaugedAngle hr φ).Homotopic (gaugedAngle hr ψ) ↔ φ.Homotopic ψ := by
    constructor
    · rintro ⟨H⟩
      let hmap : C(unitInterval × GaugeCircle r, Circle) :=
        (angularModel : C(loopCircle, Circle)).comp
          (H.toContinuousMap.comp ⟨fun tx => (tx.1, e tx.2),
            continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
      refine ⟨{ toContinuousMap := hmap, map_zero_left := ?_, map_one_left := ?_ }⟩
      · intro z; change angularModel (H (0, e z)) = φ z
        rw [H.apply_zero]
        change angularModel (angularModel.symm (φ (e.symm (e z)))) = φ z
        rw [e.symm_apply_apply, angularModel.apply_symm_apply]
      · intro z; change angularModel (H (1, e z)) = ψ z
        rw [H.apply_one]
        change angularModel (angularModel.symm (ψ (e.symm (e z)))) = ψ z
        rw [e.symm_apply_apply, angularModel.apply_symm_apply]
    · rintro ⟨H⟩
      exact ⟨(ContinuousMap.Homotopy.refl (angularModel.symm : C(Circle, loopCircle))).comp
        (H.comp (ContinuousMap.Homotopy.refl (e.symm : C(loopCircle, GaugeCircle r))))⟩
  rw [relativeGaugeExtension_iff_homotopic, ← hhom]
  constructor
  · rintro ⟨H⟩
    let c := ComplexBoundaryDegree.circleCoordinates
    have hd := euclideanSphereDegree_eq_of_homotopy
      ((ContinuousMap.Homotopy.refl (c : C(loopCircle, EuclideanSphere 1))).comp
        (H.comp (ContinuousMap.Homotopy.refl (c.symm : C(EuclideanSphere 1, loopCircle)))))
    change euclideanSphereDegree (conjugateMap c (gaugedAngle hr φ)) =
      euclideanSphereDegree (conjugateMap c (gaugedAngle hr ψ)) at hd
    rw [degree_eq_native_winding, degree_eq_native_winding,
      standardCircleLoop_eq_baseCircleLoop] at hd
    exact hd
  · intro h
    exact FreeNormalLoopClassification.circleMaps_homotopic_of_native_winding_eq _ _ h

abbrev Standard := Fin 4 → ℝ
abbrev modelD : Set Standard := whitneyA 4 2
abbrev modelA : Set Standard := whitneyB 4 2

/-- Fixed outer Whitney ray at the outer boundary of a glued shadow disk,
matching Row 11's `OuterWhitneyRay` verbatim. -/
structure OuterWhitneyRay {S : Type} [TopologicalSpace S] (r n : ℝ)
    (g : C(disk (2 * r), S)) (D A : Set S) where
  reference : OpenPartialHomeomorph (ℂ × ℂ) Standard
  collar : OpenPartialHomeomorph Standard S
  center_domain : ∀ z : GaugeCircle r, (2 * z.val, 0) ∈ reference.source ∧
    reference (2 * z.val, 0) ∈ collar.source
  center_read : ∀ z : GaugeCircle r, collar (reference (2 * z.val, 0)) = g (outerPoint z)
  sample_domain : ∀ z : GaugeCircle r, (2 * z.val, normalProbe n) ∈ reference.source ∧
    reference (2 * z.val, normalProbe n) ∈ collar.source
  sample_normal : ∀ z : GaugeCircle r,
    coordN (reference (2 * z.val, normalProbe n)) 2 = n / 2 ∧
    coordN (reference (2 * z.val, normalProbe n)) 3 = 0
  d_read : ∀ x ∈ collar.source, collar x ∈ D ↔ x ∈ modelD
  a_read : ∀ x ∈ collar.source, collar x ∈ A ↔ x ∈ modelA

def OuterWhitneyRay.sample {S : Type} [TopologicalSpace S] {r n : ℝ}
    {g : C(disk (2 * r), S)} {D A : Set S} (K : OuterWhitneyRay r n g D A) :
    C(GaugeCircle r, S) :=
  ⟨fun z => K.collar (K.reference (2 * z.val, normalProbe n)),
    K.collar.continuousOn.comp_continuous
      (K.reference.continuousOn.comp_continuous
        ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
        (fun z => (K.sample_domain z).1)) (fun z => (K.sample_domain z).2)⟩

def normalValue {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    (e : OpenPartialHomeomorph (ℂ × ℂ) S) (f : C(X, S)) (hf : ∀ x, f x ∈ e.target) : C(X, ℂ) :=
  ⟨fun x => (e.symm (f x)).2, continuous_snd.comp
    (e.symm.continuousOn.comp_continuous f.continuous hf)⟩

def normalizePhase {X : Type} [TopologicalSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    C(X, Circle) := by
  have hnorm (x : X) : ((‖f x‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (h x)
  have hUnit (x : X) : ‖f x / ((‖f x‖ : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (h x))]
  exact ⟨fun x => ⟨f x / ((‖f x‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.mpr (hUnit x)⟩,
    (f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) hnorm).subtype_mk
      (fun x => mem_sphere_zero_iff_norm.mpr (hUnit x))⟩

/-- Measured boundary phase comparison on a returned compact handle, matching
Row 11's `RelativePhaseRead` verbatim. -/
structure RelativePhaseRead {S : Type} [TopologicalSpace S] (r n : ℝ)
    (ret : C(disk r × disk n, S)) (g : C(disk (2 * r), S)) (D A : Set S) where
  radius_pos : 0 < n
  outer : OuterWhitneyRay r n g D A
  tube : OpenPartialHomeomorph (ℂ × ℂ) S
  center_read : ∀ z : annulus r, (z.val, 0) ∈ tube.source ∧ tube (z.val, 0) = g (annulusInDisk z)
  seam_in : ∀ z, seamProbe ret radius_pos z ∈ tube.target
  outer_in : ∀ z, outer.sample z ∈ tube.target
  seam_base : ∀ z, (tube.symm (seamProbe ret radius_pos z)).1 = z.val
  outer_base : ∀ z, (tube.symm (outer.sample z)).1 = 2 * z.val
  seam_nonzero : ∀ z, (tube.symm (seamProbe ret radius_pos z)).2 ≠ 0
  outer_nonzero : ∀ z, (tube.symm (outer.sample z)).2 ≠ 0

def RelativePhaseRead.seamGauge {S : Type} [TopologicalSpace S] {r n : ℝ}
    {ret : C(disk r × disk n, S)} {g : C(disk (2 * r), S)} {D A : Set S}
    (K : RelativePhaseRead r n ret g D A) : C(GaugeCircle r, Circle) :=
  normalizePhase (normalValue K.tube (seamProbe ret K.radius_pos) K.seam_in) K.seam_nonzero

def RelativePhaseRead.outerGauge {S : Type} [TopologicalSpace S] {r n : ℝ}
    {ret : C(disk r × disk n, S)} {g : C(disk (2 * r), S)} {D A : Set S}
    (K : RelativePhaseRead r n ret g D A) : C(GaugeCircle r, Circle) :=
  normalizePhase (normalValue K.tube K.outer.sample K.outer_in) K.outer_nonzero

def RelativePhaseRead.defect {S : Type} [TopologicalSpace S] {r n : ℝ}
    {ret : C(disk r × disk n, S)} {g : C(disk (2 * r), S)} {D A : Set S}
    (K : RelativePhaseRead r n ret g D A) (hr : 0 < r) : ℤ :=
  gaugeWinding hr K.outerGauge - gaugeWinding hr K.seamGauge

theorem RelativePhaseRead.defect_zero_iff_extensions {S : Type} [TopologicalSpace S] {r n : ℝ}
    {ret : C(disk r × disk n, S)} {g : C(disk (2 * r), S)} {D A : Set S}
    (K : RelativePhaseRead r n ret g D A) (hr : 0 < r) :
    K.defect hr = 0 ↔ RelativeGaugeExtension hr K.seamGauge K.outerGauge := by
  rw [relativeGaugeExtension_iff_winding]
  unfold RelativePhaseRead.defect
  rw [sub_eq_zero, eq_comm]

end Poincare4D.R10F.R44
