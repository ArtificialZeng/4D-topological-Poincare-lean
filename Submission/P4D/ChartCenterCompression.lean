import Submission.P4D.Port436
import Submission.P4D.PrecompactChartCenters
import Submission.P4D.BoundedFinitePointMove
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual coordinate moves and their original-space extension. The full original
producer still has to construct this precompact cell using the separate DS010 proof. -/
noncomputable section
set_option autoImplicit false
namespace OriginalCenterCompression
open Set Metric Topology

/-- Internal chart step. No point-move or wanted homeomorphism is an input. -/
theorem exists_compression_in_precompact_chart {M ι : Type*} [MetricSpace M]
    (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (E : Set M) (hE : IsOpen E) (hbad : {i | f i ∉ E}.Finite)
    (u : E4 → M) (hu : IsOpenEmbedding u) (hc : IsCompact (closure (range u)))
    (hbadU : ∀ i, f i ∉ E → f i ∈ range u)
    (hOverlap : (E ∩ range u).Nonempty) :
    ∃ H : M ≃ₜ M,
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (f i) ∈ E) ∧ (∀ i, f i ∈ E → H (f i) = f i) := by
  classical
  let B : Set ι := {i | f i ∉ E}
  let : Fintype B := hbad.fintype
  let n := Fintype.card B
  let ε : Fin n ≃ B := (Fintype.equivFin B).symm
  have hsrc (i : Fin n) : ∃ y : E4, u y = f (ε i) := hbadU _ (ε i).property
  choose a haCoord using hsrc
  have ha : Function.Injective a := by
    intro i j h
    apply ε.injective
    apply Subtype.ext
    apply hf
    exact (haCoord i).symm.trans ((congrArg u h).trans (haCoord j))
  let A : Set E4 := u ⁻¹' range f
  have hA : A.Finite := finite_original_center_coordinates f hLF u hu hc
  have haA (i : Fin n) : a i ∈ A := ⟨ε i, (haCoord i).symm⟩
  let F : Set E4 := A \ range a
  have hF : F.Finite := hA.subset sdiff_subset
  obtain ⟨b, hb, hmem⟩ := exists_fresh_targets_in_precompact_chart f hLF u hu hc
    E hE hOverlap n
  have hfresh (i j : Fin n) : a i ≠ b j := by
    intro he
    exact (hmem j).2 ⟨ε i, (haCoord i).symm.trans (congrArg u he)⟩
  have hAB : (range a ∪ range b).Finite := (finite_range a).union (finite_range b)
  obtain ⟨R, _, hR⟩ := hAB.isBounded.subset_ball_lt (0 : ℝ) (0 : E4)
  have haBall (i : Fin n) : a i ∈ ball (0 : E4) R \ F := by
    exact ⟨hR (Or.inl (mem_range_self i)), fun h => h.2 (mem_range_self i)⟩
  have hbBall (i : Fin n) : b i ∈ ball (0 : E4) R \ F := by
    exact ⟨hR (Or.inr (mem_range_self i)), fun h => (hmem i).2 h.1⟩
  obtain ⟨e, heMap, heFix, heCompact, _⟩ :=
    BoundedFinitePointMove.exists_finite_point_move n 0 hF a b ha hb hfresh haBall hbBall
  obtain ⟨H, hChart, hExterior, _⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_of_compact_moved_closure
      hu e heCompact
  have hGood (i : ι) (hiE : f i ∈ E) : H (f i) = f i := by
    by_cases hiU : f i ∈ range u
    · obtain ⟨y, hy⟩ := hiU
      have hyF : y ∈ F := by
        refine ⟨⟨i, hy.symm⟩, ?_⟩
        rintro ⟨j, hj⟩
        have hij : (ε j).val = i := hf
          ((haCoord j).symm.trans ((congrArg u hj).trans hy))
        exact (ε j).property (hij ▸ hiE)
      calc H (f i) = H (u y) := congrArg H hy.symm
        _ = u (e y) := hChart y
        _ = u y := congrArg u (heFix hyF)
        _ = f i := hy
    · exact hExterior _ (fun h => hiU ((image_subset_range u _) h))
  have hImage : IsCompact (u '' closure {y : E4 | e y ≠ y}) :=
    heCompact.image hu.continuous
  have hMoved : {x : M | H x ≠ x} ⊆ u '' closure {y : E4 | e y ≠ y} := by
    intro x hx
    by_contra hn
    exact hx (hExterior x hn)
  refine ⟨H, hImage.of_isClosed_subset isClosed_closure
    (closure_minimal hMoved hImage.isClosed), ?_, hGood⟩
  intro i
  by_cases hiE : f i ∈ E
  · simpa only [hGood i hiE] using hiE
  · let j : Fin n := ε.symm ⟨i, hiE⟩
    have hji : (ε j).val = i := congrArg Subtype.val (ε.apply_symm_apply ⟨i, hiE⟩)
    have hcoord : u (a j) = f i := (haCoord j).trans (congrArg f hji)
    have hvalue : H (f i) = u (b j) := by
      rw [← hcoord, hChart, heMap]
    rw [hvalue]
    exact (hmem j).1

end OriginalCenterCompression
