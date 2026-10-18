import SupportedCornerShear
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Sets.Opens

/-! One real polygonal corner in an ARBITRARILY SMALL ORIGINAL open corridor.
No arbitrary matching chart/frame or unproved tube certificate is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace

namespace LashofCorridorSupportedCorner
open LashofPolygonalCorner LashofSupportedCornerShear

/-- Compactness chooses ONE positive scale for the whole actual box. -/
theorem exists_scale_box_in_open {M : Type*} [TopologicalSpace M]
    (j : E4 → M) (hj : Continuous j) (z : E4) (B : E4 ≃L[ℝ] E4)
    (O : Opens M) (hz : j z ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ box, j (z + ε • B x) ∈ O := by
  have hc : Continuous (fun p : ℝ × E4 => j (z + p.1 • B p.2)) :=
    hj.comp (continuous_const.add
      (continuous_fst.smul (B.continuous.comp continuous_snd)))
  have he : ∀ᶠ ε : ℝ in nhds 0, ∀ x ∈ box, j (z + ε • B x) ∈ O := by
    apply isCompact_box.eventually_forall_of_forall_eventually
    intro x hx
    exact (O.isOpen.preimage hc).mem_nhds (by simpa using hz)
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r/2,by linarith,hh ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < r/2)]
  linarith

/-- Actual rescaled affine ambient chart; its topology and inverse are genuine. -/
def rescale (z : E4) (B : E4 ≃L[ℝ] E4) (ε : ℝ) (hε : ε ≠ 0) : E4 ≃ₜ E4 :=
  (B.toHomeomorph.trans (Homeomorph.smulOfNeZero ε hε)).trans (Homeomorph.addLeft z)

@[simp] theorem rescale_apply (z : E4) (B : E4 ≃L[ℝ] E4) (ε : ℝ)
    (hε : ε ≠ 0) (x : E4) : rescale z B ε hε x = z + ε • B x := rfl

/-- Genuine arbitrary-small original-corridor bending, preserving the WHOLE
incoming halfspace in the ACTUALLY CONSTRUCTED linear coordinates. -/
theorem exists_corridor_supported_corner {M : Type*} [TopologicalSpace M] [T2Space M]
    (j : E4 → M) (hj : IsOpenEmbedding j) (z u v : E4)
    (huv : LinearIndependent ℝ ![u,v]) (O : Opens M) (hz : j z ∈ O) :
    ∃ (ε : ℝ) (B : E4 ≃L[ℝ] E4) (H : M ≃ₜ M),
      0 < ε ∧ B e0 = -u ∧ B e1 = v+u ∧
      (∀ x : M, x ∉ O → H x = x) ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      closure {x : M | H x ≠ x} ⊆ O ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ε → H (j (z-t • u)) = j (z+t • v)) ∧
      (∀ x ∈ j '' {x : E4 | (B.symm (x-z)) 0 ≤ 0}, H x = x) ∧
      H (j z) = j z ∧ H ≠ Homeomorph.refl M := by
  obtain ⟨L,hL0,hL1⟩ := exists_linear_pair (-u) (v+u) (corner_pair_independent u v huv)
  let B := L.toContinuousLinearEquiv
  have hB0 : B e0 = -u := hL0
  have hB1 : B e1 = v+u := hL1
  obtain ⟨ε,hε,hfit⟩ := exists_scale_box_in_open j hj.continuous z B O hz
  let a := rescale z B ε hε.ne'
  let jε : E4 → M := j ∘ a
  have hjε : IsOpenEmbedding jε := hj.comp a.isOpenEmbedding
  obtain ⟨H,hH,hout,himage⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
      hjε supportedShear isCompact_box (fun x hx => supportedShear_fixed_outside hx)
  have hc : IsCompact (jε '' box) := isCompact_box.image hjε.continuous
  have hsub : jε '' box ⊆ O := by
    rintro x ⟨y,hy,rfl⟩
    exact hfit y hy
  have hfixO (x : M) (hx : x ∉ O) : H x = x :=
    hout x (fun hb => hx (hsub hb))
  have hcarrier : closure {x : M | H x ≠ x} ⊆ jε '' box := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hn
    exact hx (hout x hn)
  have hcompact := hc.of_isClosed_subset isClosed_closure hcarrier
  have hsupp : closure {x : M | H x ≠ x} ⊆ O := hcarrier.trans hsub
  have hbend (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ ε) :
      H (j (z-t • u)) = j (z+t • v) := by
    have hs0 : 0 ≤ t/ε := div_nonneg h0 hε.le
    have hs1 : t/ε ≤ 1 := (div_le_one hε).mpr h1
    have hscale : ε * (t/ε) = t := by field_simp
    have hsrc : a ((t/ε) • e0) = z-t • u := by
      change z + ε • B ((t/ε) • e0) = _
      rw [map_smul,hB0,smul_smul,hscale]
      simp [sub_eq_add_neg]
    have hb : B ((t/ε) • e0 + (t/ε) • e1) = (t/ε) • v := by
      rw [map_add,map_smul,map_smul,hB0,hB1]
      module
    have htarget : a (supportedShear ((t/ε) • e0)) = z+t • v := by
      rw [supportedShear_axis (t/ε) hs0 hs1]
      change z + ε • B ((t/ε) • e0 + (t/ε) • e1) = _
      rw [hb,smul_smul,hscale]
    have hh := hH ((t/ε) • e0)
    change H (j (a ((t/ε) • e0))) = j (a (supportedShear ((t/ε) • e0))) at hh
    rw [hsrc,htarget] at hh
    exact hh
  have hincoming (x : E4) (hx : (B.symm (x-z)) 0 ≤ 0) : H (j x) = j x := by
    let y : E4 := ε⁻¹ • B.symm (x-z)
    have hy : y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) hx
    have hay : a y = x := by
      change z + ε • B (ε⁻¹ • B.symm (x-z)) = x
      simp [smul_smul,hε.ne']
    have hh := hH y
    rw [supportedShear_fixed_nonpos hy] at hh
    change H (j (a y)) = j (a y) at hh
    simpa only [hay] using hh
  have hkeep : ∀ x ∈ j '' {x : E4 | (B.symm (x-z)) 0 ≤ 0}, H x = x := by
    rintro x ⟨y,hy,rfl⟩
    exact hincoming y hy
  have hzero : H (j z) = j z := hincoming z (by simp)
  have hne : H ≠ Homeomorph.refl M := by
    intro hId
    have hh := hbend ε hε.le le_rfl
    simp only [hId,Homeomorph.refl_apply] at hh
    have hh' := hj.injective hh
    change z + -(ε • u) = z + ε • v at hh'
    have hs : (-ε) • u + (0 : ℝ) • v = (0 : ℝ) • u + ε • v := by
      simpa only [zero_smul,add_zero,zero_add,neg_smul] using add_left_cancel hh'
    have hc := huv.eq_of_pair hs
    exact hε.ne' hc.2.symm
  exact ⟨ε,B,H,hε,hB0,hB1,hfixO,hcompact,hsupp,hbend,hkeep,hzero,hne⟩

end LashofCorridorSupportedCorner
