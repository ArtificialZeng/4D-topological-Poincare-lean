import IdealHandleTargets
import IdealAmbientRelation

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals

/-- A middle-third gap is at least its own width from each global endpoint. -/
theorem gap_endpoint_margins (e : List Bool) :
    rightEndpoint e - leftEndpoint e ≤ leftEndpoint e ∧
    rightEndpoint e - leftEndpoint e ≤ 1 - rightEndpoint e := by
  have hpow : 0 < (3 : ℝ) ^ e.length := by positivity
  have hS := wordShift_nonneg e
  have hS' := wordShift_le e
  have he : rightEndpoint e - leftEndpoint e = (1 / 3 : ℝ) / 3 ^ e.length := by
    unfold rightEndpoint leftEndpoint
    rw [wordMap_eq, wordMap_eq, ← sub_div]
    congr 1
    ring
  rw [he]
  unfold rightEndpoint leftEndpoint
  rw [wordMap_eq, wordMap_eq]
  constructor
  · apply (div_le_div_iff_of_pos_right hpow).mpr
    linarith
  · apply (le_sub_iff_add_le).mpr
    rw [← add_div]
    exact (div_le_one hpow).mpr (by linarith)

/-- Even the enlarged disk-height interval stays strictly between 0 and 1. -/
theorem height_near_closedGap_mem_Ioo {e : List Bool} {t y : ℝ}
    (hy : y ∈ closedGap e) (ht : |t - y| < rightEndpoint e - leftEndpoint e) : t ∈ Ioo (0 : ℝ) 1 := by
  have hm := gap_endpoint_margins e
  have habs := abs_lt.mp ht
  constructor <;> linarith [hy.1, hy.2, hm.1, hm.2, habs.1, habs.2]

/-- Every actual placed-disk point has strict annular height; no finite-stage
padding interval is substituted for this bound. -/
theorem placedDisk_height_mem_Ioo
    {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
    {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) {X : Ambient}
    (hX : X ∈ placedDisk p (θ e p)) : X.2.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, _, rfl⟩ := mem_placedDisk hX
  obtain ⟨y, hy, hxy⟩ := hF.2.2.2 e p hp x
  exact height_near_closedGap_mem_Ioo hy ((hxy.trans_le (hF.1 e).2.2).trans (hρ e))

end Poincare4D.IdealHandleModel
