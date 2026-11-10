import HoleConeTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def holeTop (H : ℝ × ℝ → ℝ) (j m : ℝ) : Set (BundleBase H j) :=
  {z | z.val ∈ bundleHole (m-j) (m+j)}

theorem compact_holeTop {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j) (m : ℝ) :
    IsCompact (holeTop H j m) := by
  let : CompactSpace (BundleBase H j) := isCompact_iff_compactSpace.mp (compact_bundleBase hH hj)
  exact isCompact_univ.of_isClosed_subset ((compact_bundleHole _ _).isClosed.preimage continuous_subtype_val)
    (subset_univ _)

theorem polar_holeTop {H : ℝ × ℝ → ℝ} {j m : ℝ} (hj : 0 < j)
    (hEdge : ∀ p ∈ truncEdge 2, H p = m) {z : BundleBase H j} (hz : z ∈ holeTop H j m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : bundlePolar H j (z,t) ∈ bundleHole (m-j) (m+j) := by
  have he : nonnegTime (max t 0) (le_max_right _ _) = nonnegTime t ht.1 :=
    Subtype.ext (max_eq_left ht.1)
  unfold bundlePolar
  rw [he]
  exact bundleHole_radial hj hEdge _ ht.2 hz

/-- A single ratio greater than one works uniformly on every face direction.
Only compactness and the actual open ambient source are used. -/
theorem exists_face_extension {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j m : ℝ} (hj : 0 < j)
    (hEdge : ∀ p ∈ truncEdge 2, H p = m) {B : Set Bundle} (hB : IsOpen B)
    (hKB : bundleHole (m-j) (m+j) ⊆ B) :
    ∃ L : ℝ, 1 < L ∧ L < 9/8 ∧ ∀ z ∈ holeTop H j m, ∀ t ∈ Icc (0 : ℝ) L,
      bundlePolar H j (z,t) ∈ B := by
  have hO : IsOpen (bundlePolar H j ⁻¹' B) := hB.preimage (continuous_bundlePolar hH j)
  have hseg : holeTop H j m ×ˢ Icc (0 : ℝ) 1 ⊆ bundlePolar H j ⁻¹' B :=
    fun ⟨z,t⟩ h => hKB (polar_holeTop hj hEdge h.1 h.2)
  obtain ⟨u,v,hu,hv,hKu,hIv,huv⟩ := generalized_tube_lemma (compact_holeTop hH hj m) isCompact_Icc hO hseg
  obtain ⟨eta,heta,hball⟩ := Metric.isOpen_iff.mp hv 1 (hIv (by norm_num))
  let L := min (1+eta/2) (17/16 : ℝ)
  have hL : 1 < L := lt_min (by linarith) (by norm_num)
  refine ⟨L,hL,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro z hz t ht
  apply huv
  refine ⟨hKu hz,?_⟩
  by_cases ht1 : t ≤ 1
  · exact hIv ⟨ht.1,ht1⟩
  · apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < t-1)]
    have hle : L ≤ 1+eta/2 := min_le_left _ _
    linarith [ht.2]

end Poincare4D.IdealDesign.HoleParam
