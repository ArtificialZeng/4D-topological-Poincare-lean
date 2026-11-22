import I5XScalarRegionSigns
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Function Topology TopologicalSpace Metric
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

private theorem strict_convex_mix_neg {a t : ℝ} (ha : a < 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * a + (1 - t) * (-1) < 0 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; norm_num
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h ha)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (by norm_num))

private theorem strict_convex_mix_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < t * a + (1 - t) * 1 := by
  have h := strict_convex_mix_neg (neg_lt_zero.mpr ha) ht
  linarith [show t * -a = -(t * a) by ring]

/-- A global regular defining function for the selected disk. The construction
keeps the given scalar function up to sign near the contour and uses constants
to normalize its deep interior and far exterior. -/
theorem scalar_contour_as_regular_sublevel (g : Disk 2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : IsCompact (contourLevel g)) (hn : (contourLevel g).Nonempty)
    (hr : ∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) :
    ∃ (F : Disk 2 ≃ₜ Disk 2) (f : Disk 2 → ℝ),
      ContDiff ℝ ∞ f ∧ IsCompact {x | f x ≤ 1 / 2} ∧
      (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) ∧
      {x | f x ≤ 0} = F '' closedBall 0 1 ∧ {x | f x = 0} = F '' sphere 0 1 ∧
      F '' closedBall 0 1 ⊆ ball 0 1 ∧
      F '' sphere 0 1 ⊆ contourLevel g ∧ Disjoint (F '' ball 0 1) (contourLevel g) := by
  classical
  obtain ⟨F,W,q,hW,hWball,hKW,hWlevel,hq,hqIn,hqOut,hqC⟩ :=
    scalar_innermost_signed_disk g hg hc hn hr
  let K := F '' closedBall (0 : Disk 2) 1
  let C := F '' sphere (0 : Disk 2) 1
  let J := F '' ball (0 : Disk 2) 1
  have hCclosed : IsClosed C := ((isCompact_sphere (0 : Disk 2) 1).image F.continuous).isClosed
  have hKclosed : IsClosed K := ((isCompact_closedBall (0 : Disk 2) 1).image F.continuous).isClosed
  have hCK : C ⊆ K := image_mono sphere_subset_closedBall
  have hCW : C ⊆ W := hCK.trans hKW
  have hfrontier : frontier K = C := by
    rw [show K = F '' closedBall 0 1 from rfl, ← F.image_frontier, frontier_closedBall _ one_ne_zero]
  have hKunion : K = J ∪ C := by
    have hsplit : closedBall (0 : Disk 2) 1 = ball 0 1 ∪ sphere 0 1 := by
      ext x
      simp [le_iff_lt_or_eq]
    change F '' closedBall 0 1 = F '' ball 0 1 ∪ F '' sphere 0 1
    rw [← image_union, ← hsplit]
  have hJC : Disjoint J C := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,hww⟩
    have heq := F.injective hww
    subst w
    exact (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hw)
  obtain ⟨χ, hχ₁, hχ₀, hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, Disk 2)) (n := ⊤)
      hCclosed (by rwa [hW.interior_eq])
  have hχ : ContDiff ℝ ∞ (χ : Disk 2 → ℝ) := χ.contMDiff.contDiff
  let f (x : Disk 2) := χ x * q x + (1 - χ x) * (if x ∈ K then (-1 : ℝ) else 1)
  have hnear (x : Disk 2) (hx : x ∈ C) : f =ᶠ[𝓝 x] q := by
    filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [f, hy]
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ C
    · exact hq.contDiffAt.congr_of_eventuallyEq (hnear x hx)
    · by_cases hk : x ∈ K
      · have hi : x ∈ interior K := by
          by_contra hI
          apply hx
          rw [← hfrontier]
          exact ⟨subset_closure hk, hI⟩
        have hEq : f =ᶠ[𝓝 x] (fun y => χ y * q y + (1 - χ y) * (-1)) := by
          filter_upwards [isOpen_interior.mem_nhds hi] with y hy
          simp [f, interior_subset hy]
        exact ((hχ.mul hq).add ((contDiff_const.sub hχ).mul contDiff_const)).contDiffAt.congr_of_eventuallyEq hEq
      · have hEq : f =ᶠ[𝓝 x] (fun y => χ y * q y + (1 - χ y) * 1) := by
          filter_upwards [hKclosed.isOpen_compl.mem_nhds hk] with y hy
          have hny : y ∉ K := hy
          simp [f, hny]
        exact ((hχ.mul hq).add ((contDiff_const.sub hχ).mul contDiff_const)).contDiffAt.congr_of_eventuallyEq hEq
  have hIn (x : Disk 2) (hx : x ∈ J) : f x < 0 := by
    have hk : x ∈ K := hKunion.symm ▸ Or.inl hx
    simpa only [f, if_pos hk] using strict_convex_mix_neg (hqIn x hx) (hχrange x)
  have hZero (x : Disk 2) (hx : x ∈ C) : f x = 0 := (hnear x hx).eq_of_nhds.trans (hqC x hx).1
  have hFar (x : Disk 2) (hx : x ∉ W) : f x = 1 := by
    have hK : x ∉ K := fun h => hx (hKW h)
    simp [f, hχ₀ x hx, hK]
  have hOut (x : Disk 2) (hx : x ∉ K) : 0 < f x := by
    by_cases hw : x ∈ W
    · simpa only [f, if_neg hx] using strict_convex_mix_pos (hqOut x ⟨hw,hx⟩) (hχrange x)
    · rw [hFar x hw]
      norm_num
  have hKf : {x | f x ≤ 0} = K := by
    ext x
    constructor
    · intro hx
      by_contra h
      exact (not_le_of_gt (hOut x h)) hx
    · intro hx
      rw [hKunion] at hx
      exact hx.elim (fun hj => (hIn x hj).le) (fun hc' => (hZero x hc').le)
  have hCf : {x | f x = 0} = C := by
    ext x
    constructor
    · intro hx
      have hx₀ : f x = 0 := hx
      have hk : x ∈ K := hKf ▸ (hx₀.le : x ∈ {x | f x ≤ 0})
      rw [hKunion] at hk
      exact hk.resolve_left (fun hi => (hIn x hi).ne hx₀)
    · exact hZero x
  have hCompact : IsCompact {x | f x ≤ 1/2} := by
    apply (isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset
      (isClosed_le hf.continuous continuous_const)
    intro x hx
    have hx' : f x ≤ 1/2 := hx
    by_cases hw : x ∈ W
    · exact ball_subset_closedBall (hWball hw)
    · rw [hFar x hw] at hx'
      norm_num at hx'
  refine ⟨F,f,hf,hCompact,?_,hKf,hCf,hKW.trans hWball,?_,?_⟩
  · intro x hx
    have hxC : x ∈ C := hCf ▸ hx
    rw [(hnear x hxC).fderiv_eq]
    exact (hqC x hxC).2
  · rw [← hWlevel]
    exact inter_subset_right
  · apply disjoint_left.mpr
    intro x hx hlevel
    have hxW : x ∈ W := hKW ((image_mono ball_subset_closedBall) hx)
    have hh : x ∈ W ∩ contourLevel g := ⟨hxW, hlevel⟩
    rw [hWlevel] at hh
    exact disjoint_left.mp hJC hx hh

end Poincare4D.H1.Handle.I5X
