import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

/-! A global smooth proper exhaustion, including manifolds with corners.
The compact-exhaustion rank has local constant upper bounds. The native
smooth convex-selection theorem constructs a smooth majorant of that rank.
No proper function, boundaryless structure, or regular-level data is input. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperSmoothExhaustion
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- A smooth majorant of the actual rank of any prescribed compact exhaustion.
In particular, all real sublevels are compact and the integral sublevels
are contained in the corresponding prescribed compact sets. -/
theorem exists_smooth_proper_for_exhaustion (K : CompactExhaustion M) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ IsProperMap f ∧
      (∀ a : ℝ, IsCompact {x | f x ≤ a}) ∧
      (∀ n : ℕ, {x | f x ≤ (n : ℝ)} ⊆ K n) ∧
      (∀ L : Set M, IsCompact L → ∃ n : ℕ, L ⊆ {x | f x ≤ (n : ℝ)}) := by
  classical
  let t : M → Set ℝ := fun x => Ici (K.find x : ℝ)
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) I (t := t) (fun _ => convex_Ici _) (fun x => by
      obtain ⟨n,hn⟩ := K.exists_mem_nhds x
      refine ⟨(n : ℝ), ?_⟩
      filter_upwards [hn] with y hy
      change (K.find y : ℝ) ≤ (n : ℝ)
      exact_mod_cast (K.mem_iff_find_le.mp hy))
  have hfind (x : M) : (K.find x : ℝ) ≤ g x := hg x
  have hsub (n : ℕ) : {x | g x ≤ (n : ℝ)} ⊆ K n := by
    intro x hx
    apply K.mem_iff_find_le.mpr
    exact_mod_cast (hfind x).trans hx
  have hcompact (a : ℝ) : IsCompact {x | g x ≤ a} := by
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact (K.isCompact n).of_isClosed_subset
      (isClosed_le g.contMDiff.continuous continuous_const)
      (fun x hx => hsub n (hx.trans hn.le))
  have hproper : IsProperMap (fun x => g x) := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨g.contMDiff.continuous, fun L hL => ?_⟩
    obtain ⟨a,ha⟩ := hL.bddAbove
    exact (hcompact a).of_isClosed_subset (hL.isClosed.preimage g.contMDiff.continuous)
      (fun x hx => ha hx)
  refine ⟨g,g.contMDiff,fun x => (Nat.cast_nonneg (K.find x)).trans (hfind x),
    hproper,hcompact,hsub,?_⟩
  intro L hL
  obtain ⟨a,ha⟩ := (hL.image g.contMDiff.continuous).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt a
  exact ⟨n,fun x hx => (ha (mem_image_of_mem g hx)).trans hn.le⟩

/-- Every finite-dimensional real smooth Hausdorff sigma-compact manifold
with corners has a nonnegative smooth proper function. -/
theorem exists_nonnegative_smooth_proper :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ IsProperMap f ∧
      (∀ a : ℝ, IsCompact {x | f x ≤ a}) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨f,hf,hn,hp,hc,_,_⟩ :=
    exists_smooth_proper_for_exhaustion I (CompactExhaustion.choice M)
  exact ⟨f,hf,hn,hp,hc⟩

end Poincare4D.ProperSmoothExhaustion
