import HTAShrinkFlow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

theorem hta_fc_smul {k : ℕ} (a : ℝ) (x : Disk k) : fc (a • x) = a * fc x := by
  unfold fc
  split_ifs <;> simp [PiLp.smul_apply]

theorem hta_domain_smul {k : ℕ} (p : Placement) {a : ℝ} (ha : 0 < a) (w : MS k) :
    a • w ∈ modelDomain p k ↔ w ∈ modelDomain p k := by
  cases p with
  | interior => simp [modelDomain]
  | half s =>
    change 0 ≤ fc (a • w.2) ↔ 0 ≤ fc w.2
    rw [hta_fc_smul, mul_nonneg_iff_of_pos_left ha]
  | mixed s =>
    change 0 ≤ fc (a • w.1) ↔ 0 ≤ fc w.1
    rw [hta_fc_smul, mul_nonneg_iff_of_pos_left ha]

theorem hta_face_smul {k : ℕ} (p : Placement) {a : ℝ} (ha : 0 < a) (w : MS k) :
    a • w ∈ modelFace p k ↔ w ∈ modelFace p k := by
  cases p with
  | interior => simp [modelFace]
  | half s =>
    change fc (a • w.2) = 0 ↔ fc w.2 = 0
    rw [hta_fc_smul, mul_eq_zero]
    simp [ha.ne']
  | mixed s =>
    change fc (a • w.1) = 0 ↔ fc w.1 = 0
    rw [hta_fc_smul, mul_eq_zero]
    simp [ha.ne']

theorem hta_norm_smul {k : ℕ} {a : ℝ} (ha : 0 < a) (x : Disk k) :
    ‖a • x‖ = a * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]

theorem hta_box_smul {k : ℕ} (p : Placement) {a : ℝ} (ha : 0 < a)
    (r : ℝ) (w : MS k) : a • w ∈ haBox p k (a * r) ↔ w ∈ haBox p k r := by
  simp only [haBox, mem_inter_iff, mem_setOf_eq, hta_domain_smul p ha]
  change (_ ∧ ‖a • w.1‖ < a * r ∧ ‖a • w.2‖ < a * r) ↔ _
  rw [hta_norm_smul ha, hta_norm_smul ha]
  simp only [mul_lt_mul_iff_right₀ ha]

theorem hta_scaled_region {k : ℕ} (p : Placement) {a r : ℝ} (ha : 0 < a)
    (har : a * 40 < r) : MapsTo (fun w : MS k => a • w) (modelRegion p k) (haBox p k r) := by
  intro w hw
  refine ⟨(hta_domain_smul p ha w).mpr hw.1, ?_, ?_⟩
  · change ‖a • w.1‖ < r
    rw [hta_norm_smul ha]
    exact (mul_le_mul_of_nonneg_left hw.2.1 ha.le).trans_lt har
  · change ‖a • w.2‖ < r
    rw [hta_norm_smul ha]
    exact (mul_le_mul_of_nonneg_left hw.2.2 ha.le).trans_lt har

theorem hta_scaled_open {k : ℕ} (p : Placement) {a : ℝ} (ha : 0 < a) :
    (fun w : MS k => a • w) '' modelOpen p k = haBox p k (a * 40) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hta_box_smul p ha 40 v).mpr hv
  · intro hw
    refine ⟨a⁻¹ • w, ?_, smul_inv_smul₀ ha.ne' w⟩
    apply (hta_box_smul p ha 40 (a⁻¹ • w)).mp
    simpa only [smul_inv_smul₀ ha.ne'] using hw

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Every smaller coordinate box has open image under the supplied centre chart. -/
theorem HACenterChart.small_image_open {X : Set (W U)} {N : NeatFrontier U X}
    {S : HandleSiteR2 X N .attach} {G : Set (W U)} (C : HACenterChart S G)
    {q : ℝ} (hqr : q ≤ C.r) : IsOpen (C.chart '' haBox S.placement S.k q) := by
  let B : Set (MS S.k) := {w | ‖w.1‖ < q ∧ ‖w.2‖ < q}
  have hB : IsOpen B := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have heq : C.chart '' haBox S.placement S.k q =
      (C.chart '' haBox S.placement S.k C.r) ∩ C.inv ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwr : w ∈ haBox S.placement S.k C.r :=
        ⟨hw.1, hw.2.1.trans_le hqr, hw.2.2.trans_le hqr⟩
      refine ⟨⟨w, hwr, rfl⟩, ?_⟩
      change C.inv (C.chart w) ∈ B
      rw [C.left_inv w hwr]
      exact hw.2
    · rintro ⟨⟨w, hw, rfl⟩, hb⟩
      rw [mem_preimage, C.left_inv w hw] at hb
      exact ⟨w, ⟨hw.1, hb⟩, rfl⟩
  rw [heq]
  exact C.inv_smooth.continuousOn.isOpen_inter_preimage C.isOpen_image hB

end Poincare4D.H1.Handle
