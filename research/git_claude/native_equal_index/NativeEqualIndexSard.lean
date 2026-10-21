import NativeRelativeSard
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# CL-NATIVE-EQUAL-INDEX, CP0: real native finite-image avoidance at a receiving index one

Root dispatch `0210928e3`, CP0. The context is EXACTLY the one of the actual native producer: the original `P`, `U`,
`W = CappedCylinder (U : Set P)`, `g`, `a`, `b`, `crit`, `D : GradientLikeStrip fiveModel g a b crit` and the ACTUAL
`F : RelativeGradientFlow D`. The objects are Codex's frozen `F.landing`, `F.sardMap` and `F.sardDom`
(`NativeRelativeSard`, `a4f1c3622`).

* Small PORTS, with provenance, of reference
  `DifferentialGeometry/Topology/Morse/Rearrangement/EqualIndexPosition.lean` lines 23–93:
  - `exists_avoid_finite` (reference line 23): a finite set has a small avoiding vector, in every Euclidean space of
    dimension `≥ 1`;
  - `toE_smul`, `sphereParam_smul` and `sphereParam_index_one` (reference lines 44–78): at index one the left model
    sphere has exactly TWO points.

  These generic lemmas depend on neither `Boundaryless` nor `D.flow`. The reference module itself is NOT imported.
* **`sardMap_image_subset_index_one`**: when `(D.chart q hq).k = 1`, the image of the actual
  `F.sardMap p hq ε c η hp` on the actual `F.sardDom` lies in the two values at `fun _ => 1` and at its negative. This
  follows the true `sphereParam` equality through the actual `F.landing`.
* **`exists_sard_z_index_one`**: when `(D.chart q hq).k = 1` and `1 ≤ (D.chart p hp).k`, every `ρ > 0` admits an
  actual `z` in the exact target Euclidean space with `‖z‖ < ρ`, outside that EXISTING image. The proof is finite
  avoidance; no `hsard` hypothesis and no general Sard theorem are used.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.EqualIndex

/-- Port of reference `EqualIndexPosition.lean:23` (`ModelField.exists_avoid_finite`). -/
theorem exists_avoid_finite {l : ℕ} (hl : 1 ≤ l) {F : Set (EuclideanSpace ℝ (Fin l))}
    (hF : F.Finite) (z₀ : EuclideanSpace ℝ (Fin l)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z, ‖z - z₀‖ < ρ ∧ z ∉ F := by
  have : Nontrivial (EuclideanSpace ℝ (Fin l)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hl⟩ 1, 0, fun h => ?_⟩⟩
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin l) => (v : Fin l → ℝ)) h) ⟨0, hl⟩
    simp at this
  have hdense := Set.Countable.dense_compl ℝ hF.countable
  obtain ⟨z, hz, hzmem⟩ := hdense.exists_mem_open Metric.isOpen_ball ⟨z₀, Metric.mem_ball_self hρ⟩
  exact ⟨z, by simpa [dist_eq_norm] using hzmem, hz⟩

section SphereParam

open DifferentialGeometry.Topology

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {q : M} (e : MorseNormalChart I f q)

/-- Port of reference `EqualIndexPosition.lean:44` (`MorseNormalChart.toE_smul`). -/
theorem toE_smul (t : ℝ) (w : Fin e.k → ℝ) : e.toE (t • w) = t • e.toE w :=
  (EuclideanSpace.equiv (Fin e.k) ℝ).symm.map_smul t w

/-- Port of reference `EqualIndexPosition.lean:47` (`MorseNormalChart.sphereParam_smul`). -/
theorem sphereParam_smul (ε : ℝ) {t : ℝ} (ht : 0 < t) {w : Fin e.k → ℝ} (hw : w ≠ 0) :
    e.sphereParam ε (t • w) = e.sphereParam ε w := by
  unfold MorseNormalChart.sphereParam
  rw [toE_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 2
  have h : ‖e.toE w‖ ≠ 0 := norm_ne_zero_iff.2 (e.toE_ne_zero hw)
  field_simp

/-- Port of reference `EqualIndexPosition.lean:55` (`MorseNormalChart.sphereParam_index_one`): at index one the left
model sphere has exactly the two points at `fun _ => 1` and at its negative. -/
theorem sphereParam_index_one (hk : e.k = 1) (ε : ℝ) {w : Fin e.k → ℝ} (hw : w ≠ 0) :
    e.sphereParam ε w = e.sphereParam ε (fun _ => 1) ∨
      e.sphereParam ε w = e.sphereParam ε (-fun _ => 1) := by
  have hi : ∀ i : Fin e.k, i = ⟨0, by omega⟩ := fun i => Fin.ext (by have := i.isLt; omega)
  set i₀ : Fin e.k := ⟨0, by omega⟩
  have hw' : w = w i₀ • (fun _ => (1 : ℝ)) := by
    funext i; rw [hi i]; simp
  have hne : w i₀ ≠ 0 := fun h => hw (by rw [hw', h, zero_smul])
  have hone : (fun _ : Fin e.k => (1 : ℝ)) ≠ 0 := fun h => by
    have := congrFun h i₀; simp at this
  rcases lt_or_gt_of_ne hne with h | h
  · right
    have : w = (-w i₀) • (-fun _ : Fin e.k => (1 : ℝ)) := by rw [smul_neg, neg_smul, neg_neg, ← hw']
    rw [this, sphereParam_smul e ε (by linarith) (neg_ne_zero.2 hone)]
  · left
    rw [hw', sphereParam_smul e ε h hone]

end SphereParam

/-! ### The actual native statements -/

section Native

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
variable (p : CappedCylinder (U:Set P)) {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) (ε c η : ℝ)
  (hp : p ∈ crit)

omit [T2Space P] in
/-- **The actual native finite image at a receiving index one** (native form of reference
`EqualIndexPosition.lean:85`, with the reference `D.sardMap` replaced by the actual `F.sardMap`). -/
theorem sardMap_image_subset_index_one (hk : (D.chart q hq).k = 1) :
    F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp ⊆
      {F.sardMap p hq ε c η hp (fun _ => 1), F.sardMap p hq ε c η hp (-fun _ => 1)} := by
  rintro _ ⟨w, ⟨hw0, -⟩, rfl⟩
  have hw0' : w ≠ 0 := hw0
  rcases sphereParam_index_one (D.chart q hq) hk ε hw0' with h | h
  · left
    simp only [RelativeGradientFlow.sardMap, RelativeGradientFlow.landing, h]
  · right
    simp only [RelativeGradientFlow.sardMap, RelativeGradientFlow.landing, h, mem_singleton_iff]

omit [T2Space P] in
/-- **The genuine native index-one Sard witness**: finite avoidance replaces the strict-index Sard theorem. -/
theorem exists_sard_z_index_one (hkq : (D.chart q hq).k = 1) (hkp : 1 ≤ (D.chart p hp).k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : EuclideanSpace ℝ (Fin (D.chart p hp).k), ‖z‖ < ρ ∧
      z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp := by
  obtain ⟨z, hz, hz'⟩ := exists_avoid_finite hkp ((Set.finite_singleton _).insert _) 0 hρ
  exact ⟨z, by simpa using hz, fun h => hz' (sardMap_image_subset_index_one F p hq ε c η hp hkq h)⟩

end Native

end Poincare4D.NativeRelativeCriticalSwap.EqualIndex
