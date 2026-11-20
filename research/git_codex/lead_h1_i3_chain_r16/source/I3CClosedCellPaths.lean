import I3CDiskOverlap
import I3CRadialRetract
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology

namespace ClosedTwoCell

variable {Z : Type*} [TopologicalSpace Z] [T1Space Z] {X : Set Z} {ι : Type*} [Finite ι]

/-- The closed two-cell union receives every relative-endpoint path class from
the old space. Disconnected old spaces and empty batches are included. -/
theorem old_path_surjective (D : ι → ClosedTwoCell X) (hX : IsClosed X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk))
    (a b : X) (γ : Path (ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left) a) (ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left) b)) :
    ∃ δ : Path a b, γ.Homotopic (δ.map (ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left)).continuous) := by
  let e := ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left)
  have ha (x : X) : e x ∈ outer D := by
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (D i).center_not_mem (show (D i).center ∈ X from hi ▸ x.property)
  let a' : outer D := ⟨e a, ha a⟩
  let b' : outer D := ⟨e b, ha b⟩
  obtain ⟨q, hq⟩ := pathLift_star_open_cover (isOpen_outer D) (isOpen_inner D hX hD)
    (cover_outer_inner D) (pairwise_inner D hD) (simplyConnected_inner D)
    (overlap_pathConnected D hD) a' b' γ
  obtain ⟨r, F, h0, h1, hfix⟩ := outer_retracts_to_old D hX hD
  have hr (x : X) : r ⟨e x, ha x⟩ = x := by
    apply Subtype.ext
    exact congrArg (fun z : carrier D => z.val)
      ((h1 ⟨e x, ha x⟩).symm.trans (hfix 1 ⟨e x, ha x⟩ x.property))
  let δ : Path a b := (q.map r.continuous).cast (hr a).symm (hr b).symm
  let H : C(unitInterval × unitInterval, carrier D) :=
    F.comp ⟨fun p => (p.1, q p.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hS := square_boundary_homotopic (q.map continuous_subtype_val) (δ.map e.continuous)
    (Path.refl (e a)) (Path.refl (e b)) H
    (fun _ => h0 _) (fun _ => h1 _) (by intro t; change F (t, q 0) = e a; rw [q.source]; exact hfix t _ a.property)
    (by intro t; change F (t, q 1) = e b; rw [q.target]; exact hfix t _ b.property)
  exact ⟨δ, hq.trans ((Path.Homotopic.trans_refl _).symm.trans
    (hS.trans (Path.Homotopic.refl_trans _)))⟩

end ClosedTwoCell
end Poincare4D.H1.Handle.I3C
