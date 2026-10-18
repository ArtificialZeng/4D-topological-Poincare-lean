import FiniteFamilyDiskClearing

/-! The one-disk consumer of actual finite-family clearing. The protected
set is the entire original inverse image of the disk boundary. Besides
fixing that set, clearing preserves every boundary fiber and its source
germ, and is a finite chain of actual proper regular moves. -/

noncomputable section

namespace Poincare4D.WhitneyExit.SingleDiskClearing

open Set Filter Metric Topology
open scoped ContDiff Manifold
open Poincare4D.CoreReembedding.FiniteActualDiskClearing

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]

/-- Clear a single finitely exceptional immersed disk without changing any
fiber over its boundary. All protection conditions involving other disks
are proved empty using the actual one-element family. -/
theorem exists_single_disk_clearing
    (d : ℂ → ℂ × ℂ)
    (hdcont : ContinuousOn d (closedBall (0 : ℂ) 1))
    (E : Set ℂ) (hE : E.Finite) (hd : ContDiffOn ℝ ∞ d Eᶜ)
    (hdimm : ∀ z, ‖z‖ ≤ 1 → z ∉ E → Function.Injective (fderiv ℝ d z))
    (hdunique : ∀ z, ‖z‖ ≤ 1 → z ∉ E →
      ∀ w, ‖w‖ ≤ 1 → d w = d z → w = z)
    (q : ℂ) (hq : ‖q‖ = 1) (hqE : q ∉ E)
    (f : C(N, ℂ × ℂ)) (hf : Position f d E q) :
    ∃ g : C(N, ℂ × ℂ), Position g d E q ∧
      Disjoint (range g) (d '' ball (0 : ℂ) 1) ∧
      Nonempty (f.HomotopyRel g (f ⁻¹' (d '' sphere (0 : ℂ) 1))) ∧
      (∀ x ∈ f ⁻¹' (d '' sphere (0 : ℂ) 1), g x = f x) ∧
      CoreReembedding.FiniteFamilyDiskClearing.BoundaryAgreement f g
        (fun _ : Unit => d) ∧
      (∀ x y, y ∈ d '' sphere (0 : ℂ) 1 → (g x = y ↔ f x = y)) ∧
      (∀ x, f x ∈ d '' sphere (0 : ℂ) 1 → g =ᶠ[𝓝 x] f) ∧
      Relation.ReflTransGen (RegularStep (f ⁻¹' (d '' sphere (0 : ℂ) 1))) f g := by
  let disks : Unit → ℂ → ℂ × ℂ := fun _ => d
  have hother (i : Unit) :
      CoreReembedding.FiniteFamilyDiskClearing.otherDisks disks i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    obtain ⟨hji, _⟩ := mem_iUnion.mp hj
    exact hji (Subsingleton.elim j i)
  have hfamily : CoreReembedding.FiniteFamilyDiskClearing.FamilyPosition
      f disks (fun _ => E) (fun _ => q) := by
    refine ⟨fun _ => hf, ?_⟩
    intro i p _
    rw [hother i]
    exact notMem_empty _
  obtain ⟨g, hg, hclear, hhom, hfix, hagree, hchain⟩ :=
    CoreReembedding.FiniteFamilyDiskClearing.exists_finite_family_clearing
      disks (fun _ => hdcont) (fun _ => E) (fun _ => hE) (fun _ => hd)
      (fun _ => hdimm) (fun _ => hdunique)
      (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
      (fun _ => q) (fun _ => hq) (fun _ => hqE)
      (fun i => by rw [hother i]; exact notMem_empty _)
      f hfamily (f ⁻¹' (d '' sphere (0 : ℂ) 1))
      (fun _ hx => mem_iUnion.mpr ⟨(), hx⟩)
  refine ⟨g, hg.position (), hclear (), hhom, hfix, hagree, ?_, ?_, hchain⟩
  · intro x y hy
    exact hagree.1 x y (mem_iUnion.mpr ⟨(), hy⟩)
  · intro x hx
    exact hagree.2 x (mem_iUnion.mpr ⟨(), hx⟩)

end Poincare4D.WhitneyExit.SingleDiskClearing
