import LocalCircularBandTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalCircularBandPair
open CleanArcRealization WhitneyBoundaryRealization

/-- Extend only near the actual compact arc, retaining a genuine open
equality region. Vanishing on a neighborhood of the complement makes the
global extension smooth without a global regularity assumption on f. -/
theorem exists_smooth_extension_near_compact (f : Plane → FourSpace)
    (K U : Set Plane) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Plane → FourSpace, ContDiff ℝ ∞ g ∧
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn g f V := by
  obtain ⟨b,hb0,hb1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,Plane)) hU.isClosed_compl hK.isClosed
      (disjoint_left.mpr (fun x hx hk => hx (hKU hk))) (n := (⊤ : ℕ∞))
  let g : Plane → FourSpace := fun x => b x • f x
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact b.contMDiff.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hb0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      change b y • f y = 0
      rw [hy,zero_smul]
  let V : Set Plane := U ∩ interior {x | b x = 1}
  refine ⟨g,hg,V,hU.inter isOpen_interior,?_,inter_subset_left,?_⟩
  · intro x hx
    exact ⟨hKU hx,mem_interior_iff_mem_nhds.mpr
      (hb1.filter_mono (nhds_le_nhdsSet hx))⟩
  · intro x hx
    change b x • f x = f x
    have hbx : b x = 1 :=
      (interior_subset (s := {y : Plane | b y = 1}) hx.2)
    rw [hbx,one_smul]

end Poincare4D.ActualLocalCircularBandPair
