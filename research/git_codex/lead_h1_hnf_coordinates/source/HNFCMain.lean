import HNFCInverse

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology Metric
open scoped ContDiff Manifold
namespace Poincare4D.H1.Handle.HNFC

def firstScale {k : ℕ} (a : ℝ) (ha : 0 < a) (w : MS k) : ℝ :=
  radialCoeff (compress a ha) ‖(height w.2)⁻¹ • w.1‖ * (height w.2)⁻¹

theorem firstScale_pos {k : ℕ} {a : ℝ} (ha : 0 < a) (w : MS k) :
    0 < firstScale a ha w :=
  mul_pos (radialCoeff_pos (fun _ ht => compress_pos ha ht) (norm_nonneg _))
    (inv_pos.mpr (height_pos w.2))

theorem forward_fc_fst {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (w : MS k) :
    fc (forward k a ha b w).1 = firstScale a ha w * fc w.1 := by
  simp only [forward, radial_fc, fc_smul, firstScale]
  ring

theorem forward_domain {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Placement) (w : MS k) :
    forward k a ha b w ∈ modelDomain p k ↔ w ∈ modelDomain p k := by
  cases p with
  | interior => simp [modelDomain]
  | half s =>
    change 0 ≤ fc (transverse b • w.2) ↔ 0 ≤ fc w.2
    rw [fc_smul, mul_nonneg_iff_of_pos_left (transverse_pos hb)]
  | mixed s =>
    change 0 ≤ fc (forward k a ha b w).1 ↔ 0 ≤ fc w.1
    rw [forward_fc_fst ha, mul_nonneg_iff_of_pos_left (firstScale_pos ha w)]

theorem forward_face {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Placement) (w : MS k) :
    forward k a ha b w ∈ modelFace p k ↔ w ∈ modelFace p k := by
  cases p with
  | interior => simp [modelFace]
  | half s =>
    change fc (transverse b • w.2) = 0 ↔ fc w.2 = 0
    rw [fc_smul, mul_eq_zero]
    simp [(transverse_pos hb).ne']
  | mixed s =>
    change fc (forward k a ha b w).1 = 0 ↔ fc w.1 = 0
    rw [forward_fc_fst ha, mul_eq_zero]
    simp [(firstScale_pos ha w).ne']

theorem forward_to_open {k : ℕ} {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (p : Placement) : MapsTo (forward k a ha b) (modelRegion p k) (modelOpen p k) := by
  intro w hw
  refine ⟨(forward_domain ha hb p w).mpr hw.1, ?_, ?_⟩
  · have h := forward_small_fst ha b hw.2.1
    linarith
  · rw [norm_forward_snd ha hb]
    have h := mul_le_mul_of_nonneg_left hw.2.2 (transverse_pos hb).le
    have h' := transverse_lt_one hb
    nlinarith

theorem forward_core {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (p : Placement) (x : Disk k) (hx : x ∈ coreDom p k) :
    forward k a ha b (x, 0) = (x, 0) := by
  have hx' : ‖x‖ ≤ 1 := by
    cases p with
    | interior => simpa [coreDom, mem_closedBall_zero_iff] using hx
    | half s => simpa [coreDom, mem_closedBall_zero_iff] using hx
    | mixed s => exact mem_closedBall_zero_iff.mp hx.1
  simp only [forward, height_zero, inv_one, one_smul, smul_zero]
  rw [radial_eq (fun _ ht => compress_eq ha ht) hx']

theorem forward_open_image {k : ℕ} {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (p : Placement) : ∃ V : Set (MS k), IsOpen V ∧
      forward k a ha b '' modelOpen p k = V ∩ modelOpen p k := by
  let D : Set (MS k) := {w | ‖w.1‖ < 40 ∧ ‖w.2‖ < 40}
  let e := coordinatesHomeomorph k a ha b hb
  refine ⟨e '' D, e.isOpenMap D ?_, ?_⟩
  · exact (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw.2, rfl⟩, forward_to_open ha ha1 hb p ⟨hw.1, hw.2.1.le, hw.2.2.le⟩⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨w, ⟨(forward_domain ha hb p w).mp hy.1, hw⟩, rfl⟩

/-- The compressed Euclidean chart, with an ambient smooth inverse. -/
def coordinates (p : Placement) (k : ℕ) (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    HNFCoordinates p k a b where
  map := forward k a ha b
  inv := backward k a b
  smooth := (forward_smooth k ha b).contMDiff.contMDiffOn
  inv_smooth := (backward_smooth k a b).contMDiff.contMDiffOn
  left_inv := fun w _ => backward_forward k ha hb w
  to_open := forward_to_open ha ha1 hb p
  open_image := forward_open_image ha ha1 hb p
  core := forward_core ha b p
  face := fun w _ => forward_face ha hb p w
  small_fst := fun _ hw => forward_small_fst ha b hw.2.1
  small_snd := fun _ hw => forward_small_snd ha hb hw.2.2
  sign := fun w _ => forward_sign ha b w

end HNFC

theorem hnf_coordinatesTarget_holds : hnf_coordinatesTarget := by
  intro p k _ _ a b ha ha1 hb
  exact ⟨HNFC.coordinates p k a b ha ha1 hb⟩

end Poincare4D.H1.Handle
