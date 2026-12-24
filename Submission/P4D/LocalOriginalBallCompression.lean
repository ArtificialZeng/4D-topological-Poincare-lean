import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Compression of an entire ORIGINAL closed chart ball, inside its actual partial
chart source. No fitted homeomorphism is supplied. -/
noncomputable section
set_option autoImplicit false
namespace OriginalHoleFamilyCompression
open Set Metric Topology
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A homeomorphism fixed outside a set preserves that set exactly. -/
theorem image_eq_self_of_fixed_compl {X : Type*} [TopologicalSpace X]
    (H : X ≃ₜ X) (C : Set X) (hfix : ∀ x, x ∉ C → H x = x) : H '' C = C := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hout
    have he : H x = x := H.injective (hfix (H x) hout)
    exact hout (he.symm ▸ hx)
  · intro hy
    refine ⟨H.symm y, ?_, H.apply_symm_apply y⟩
    by_contra hout
    have he : y = H.symm y := (H.apply_symm_apply y).symm.trans (hfix (H.symm y) hout)
    exact hout (he ▸ hy)

/-- One original chart: the full original unit ball is compressed into an arbitrary
open neighborhood of its center. The map is supported strictly inside the radius2
carrier, fixes the original center, and preserves that same carrier. -/
theorem exists_local_original_ball_compression {M : Type*}
    [TopologicalSpace M] [T2Space M]
    (c : OpenPartialHomeomorph E4 M)
    (hc : closedBall (0 : E4) 2 ⊆ c.source)
    (W : Set M) (hW : IsOpen W) (hcenter : c 0 ∈ W) :
    ∃ H : M ≃ₜ M,
      H '' (c '' closedBall (0 : E4) 1) ⊆ W ∧
      H (c 0) = c 0 ∧
      (∀ x, x ∉ c '' ball (0 : E4) 2 → H x = x) ∧
      H '' (c '' closedBall (0 : E4) 2) = c '' closedBall (0 : E4) 2 := by
  have h0 : (0 : E4) ∈ c.source := hc (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_inter_preimage hW) 0 ⟨h0, hcenter⟩
  let ε := min (r / 2) (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεr : ε < r := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨e, he0, hesmall, heout⟩ :=
    DifferentialGeometry.Topology.exists_radial_compression_supported (E := E4)
      (δ := ε / 2) (ε := ε) (R := 1) (S := 3 / 2)
      (by positivity) (by linarith) hε1 (by norm_num)
  have efix : ∀ x, x ∉ c.source → e x = x := by
    intro x hx
    apply heout
    by_contra hn
    apply hx
    apply hc
    rw [mem_closedBall_zero_iff]
    linarith
  have hinv : ∀ x : E4, x ∈ c.source ↔ e x ∈ c.source := by
    intro x
    constructor
    · intro hx
      by_contra hout
      have he : e x = x := e.injective (efix (e x) hout)
      exact hout (he.symm ▸ hx)
    · intro hx
      by_contra hout
      exact hout (efix x hout ▸ hx)
  let es : c.source ≃ₜ c.source := e.subtype hinv
  let j : c.source → M := fun x => c x
  have hj : IsOpenEmbedding j :=
    c.open_target.isOpenEmbedding_subtypeVal.comp c.toHomeomorphSourceTarget.isOpenEmbedding
  let K : Set c.source := Subtype.val ⁻¹' closedBall (0 : E4) (3 / 2)
  have hKimage : Subtype.val '' K = closedBall (0 : E4) (3 / 2) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      exact ⟨⟨x, hc ((closedBall_subset_closedBall (by norm_num)) hx)⟩, hx, rfl⟩
  have hK : IsCompact K := IsEmbedding.subtypeVal.isCompact_iff.mpr
    (hKimage.symm ▸ isCompact_closedBall (0 : E4) (3 / 2))
  have hKfix : ∀ x : c.source, x ∉ K → es x = x := by
    intro x hx
    apply Subtype.ext
    exact heout x (le_of_lt (lt_of_not_ge (by simpa only [K, mem_preimage,
      mem_closedBall_zero_iff] using hx)))
  obtain ⟨H, hH, hHout, _⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding hj es hK hKfix
  have hvalue (x : E4) (hx : x ∈ c.source) : H (c x) = c (e x) := hH ⟨x, hx⟩
  have hout : ∀ x, x ∉ c '' ball (0 : E4) 2 → H x = x := by
    intro x hx
    apply hHout
    rintro ⟨y, hy, hyx⟩
    apply hx
    refine ⟨y, ?_, hyx⟩
    have hb : ‖(y : E4)‖ ≤ 3 / 2 := mem_closedBall_zero_iff.mp hy
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨H, ?_, ?_, hout, ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hvalue x (hc ((closedBall_subset_closedBall (by norm_num)) hx))]
    have hs : e x ∈ ball (0 : E4) ε := hesmall hx
    exact (hball (ball_subset_ball hεr.le hs)).2
  · rw [hvalue 0 h0, he0 0 (by simpa using (half_pos hε).le)]
  · apply image_eq_self_of_fixed_compl
    intro x hx
    exact hout x (fun h => hx (image_mono ball_subset_closedBall h))
end OriginalHoleFamilyCompression
