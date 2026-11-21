import H2FRadialStretchR31

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open Poincare4D.CompactTriadInterface (Handle Foot)
open DifferentialGeometry.Topology (Disk)

namespace Poincare4D.H2F

private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev HandleVec (k : ℕ) := Vec k × Vec (5-k)

private def handleBall (k : ℕ) : Handle k ≃ₜ {x : HandleVec k // ‖x‖ ≤ 1} where
  toFun q := ⟨(q.1.val,q.2.val),by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨mem_closedBall_zero_iff.mp q.1.property,mem_closedBall_zero_iff.mp q.2.property⟩⟩
  invFun q := by
    have h := q.property
    rw [Prod.norm_def,max_le_iff] at h
    exact (⟨q.val.1,mem_closedBall_zero_iff.mpr h.1⟩,⟨q.val.2,mem_closedBall_zero_iff.mpr h.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def compressLinear (k : ℕ) : HandleVec k ≃L[ℝ] HandleVec k where
  toFun q := (q.1, (1/2 : ℝ) • q.2)
  invFun q := (q.1, (2 : ℝ) • q.2)
  left_inv q := by ext : 1 <;> simp [smul_smul]
  right_inv q := by ext : 1 <;> simp [smul_smul]
  map_add' x y := by simp [smul_add]
  map_smul' r x := by
    change (r • x.1, (1/2 : ℝ) • (r • x.2)) = (r • x.1, r • ((1/2 : ℝ) • x.2))
    rw [smul_comm (1/2 : ℝ) r]
  continuous_toFun := continuous_fst.prodMk ((continuous_const :
    Continuous (fun _ : HandleVec k => (1/2 : ℝ))).smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_const :
    Continuous (fun _ : HandleVec k => (2 : ℝ))).smul continuous_snd)

/-- The full handle is relabelled by a homeomorphism. On the foot the
positive disk is compressed into its concentric disk of radius 1/2. -/
def footCompressR31 (k : ℕ) : Handle k ≃ₜ Handle k :=
  (handleBall k).trans (((radialLinearHomeomorphR31 (compressLinear k)).subtype
    (fun x => by change ‖x‖ ≤ 1 ↔ ‖radialLinearR31 (compressLinear k) x‖ ≤ 1
                 rw [radialLinear_norm_R31])).trans (handleBall k).symm)

theorem footCompress_apply_foot_R31 {k : ℕ} (q : Foot k) :
    (footCompressR31 k q.val).1.val = q.val.1.val ∧
    (footCompressR31 k q.val).2.val = (1/2 : ℝ) • q.val.2.val := by
  let x : HandleVec k := (q.val.1.val,q.val.2.val)
  have hx : ‖x.1‖ = 1 := q.property
  have hy : ‖x.2‖ ≤ 1 := mem_closedBall_zero_iff.mp q.val.2.property
  have hc : ‖(compressLinear k) x‖ = ‖x‖ := by
    change ‖(x.1,(1/2 : ℝ) • x.2)‖ = ‖x‖
    rw [Prod.norm_def, Prod.norm_def, hx, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      max_eq_left hy, max_eq_left (by linarith)]
  have he := radialLinear_eq_of_norm_eq_R31 (compressLinear k) hc
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem footCompress_maps_R31 (k : ℕ) : MapsTo (footCompressR31 k) (Foot k) (Foot k) := by
  intro q hq
  change ‖(footCompressR31 k q).1.val‖ = 1
  rw [(footCompress_apply_foot_R31 ⟨q,hq⟩).1]
  exact hq

private def unitDiskVector (k : ℕ) (hk : 0 < k) : Disk k :=
  ⟨EuclideanSpace.single ⟨0,hk⟩ (1 : ℝ),by
    rw [mem_closedBall_zero_iff]
    simp [EuclideanSpace.single,PiLp.norm_single]⟩

private theorem unitDiskVector_norm (k : ℕ) (hk : 0 < k) : ‖(unitDiskVector k hk).val‖ = 1 := by
  simp [unitDiskVector,EuclideanSpace.single,PiLp.norm_single]

/-- A literal corner in the original foot is outside the compressed foot.
This is non-vacuous in both indices 2 and 3. -/
theorem footCompress_omits_R31 {k : ℕ} (hk : 0 < k) (hk' : k < 5) :
    ∃ q : Foot k, q.val ∉ (footCompressR31 k) '' Foot k := by
  let c : Handle k := (unitDiskVector k hk,unitDiskVector (5-k) (by omega))
  have hc : c ∈ Foot k := unitDiskVector_norm k hk
  refine ⟨⟨c,hc⟩,?_⟩
  rintro ⟨q,hq,he⟩
  have hn : ‖(footCompressR31 k q).2.val‖ = 1 :=
    (congrArg (fun x : Handle k => ‖x.2.val‖) he).trans (unitDiskVector_norm _ _)
  rw [(footCompress_apply_foot_R31 ⟨q,hq⟩).2,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hn
  have hq' := mem_closedBall_zero_iff.mp q.2.property
  linarith

end Poincare4D.H2F
