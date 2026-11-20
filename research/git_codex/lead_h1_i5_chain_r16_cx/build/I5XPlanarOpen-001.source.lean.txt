import I5XContourLeaf
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
set_option autoImplicit false

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

/-- A planar full-rank point has a local open chart whose forward function is the given map. -/
theorem planar_chart_at {e : Disk 2 → Disk 2} (he : ContDiff ℝ ∞ e)
    {z : Disk 2} (h : Injective (fderiv ℝ e z)) :
    ∃ p : OpenPartialHomeomorph (Disk 2) (Disk 2), (p : Disk 2 → Disk 2) = e ∧
      z ∈ p.source := by
  let d := fderiv ℝ e z
  have hd : Bijective d := ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  let L := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective d.toLinearMap hd)
  have hstrict : HasStrictFDerivAt e (L : Disk 2 →L[ℝ] Disk 2) z := by
    change HasStrictFDerivAt e d z
    exact he.contDiffAt.hasStrictFDerivAt (by simp)
  exact ⟨hstrict.toOpenPartialHomeomorph e, hstrict.toOpenPartialHomeomorph_coe,
    hstrict.mem_toOpenPartialHomeomorph_source⟩

/-- Only local inverses near the closed disk are required to make each sufficiently
small enlargement have open image. -/
theorem planar_open_enlargement {e : Disk 2 → Disk 2} (he : ContDiff ℝ ∞ e)
    (hd : ∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z))
    {V : Set (Disk 2)} (hV : IsOpen V) (hK : e '' closedBall 0 1 ⊆ V) :
    ∃ R : ℝ, 1 < R ∧ ∀ r, r ≤ R → IsOpen (e '' ball 0 r) ∧ e '' ball 0 r ⊆ V := by
  let C : Set (Disk 2) := ⋃ p : {p : OpenPartialHomeomorph (Disk 2) (Disk 2) //
    (p : Disk 2 → Disk 2) = e}, p.val.source
  have hC : IsOpen C := isOpen_iUnion fun p => p.val.open_source
  have hKC : closedBall (0 : Disk 2) 1 ⊆ C := by
    intro z hz
    obtain ⟨p, hpe, hzp⟩ := planar_chart_at he (hd z hz)
    exact mem_iUnion.mpr ⟨⟨p, hpe⟩, hzp⟩
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : Disk 2) 1).exists_thickening_subset_open
    (hC.inter (hV.preimage he.continuous))
    (subset_inter hKC (fun _ hz => hK (mem_image_of_mem e hz)))
  rw [thickening_closedBall hδ zero_le_one] at hsub
  refine ⟨δ + 1, by linarith, fun r hr => ⟨?_, ?_⟩⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hsub (ball_subset_ball hr hz)).1
    let w := (ball (0 : Disk 2) r) ∩ p.val.source
    have hOpen : IsOpen (p.val '' w) := p.val.isOpen_image_of_subset_source
      (isOpen_ball.inter p.val.open_source) inter_subset_right
    have hmem : e z ∈ p.val '' w := ⟨z, ⟨hz, hp⟩, congrFun p.property z⟩
    exact Filter.mem_of_superset (hOpen.mem_nhds hmem) (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha.1, (congrFun p.property a).symm⟩)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub (ball_subset_ball hr hz)).2

end Poincare4D.H1.Handle.I5X
