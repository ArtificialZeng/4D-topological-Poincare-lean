import I5XCollarAnchoredChart

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport IndexOnePartner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The accepted one-slice approximation engine applies to an actual native
interior frontier, and the entire new loop stays in the prescribed open band. -/
theorem embedded_periodic_slice_in_band {X B : Set (W U)} (N : NeatFrontier U X) (hB : IsOpen B)
    {γ : ℝ → I5CollarInterior U}
    (hγ : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ γ) (hp : Periodic γ 1)
    (hlev : ∀ t, N.ρ (γ t).val = N.c) (hγB : ∀ t, (γ t).val ∈ B) :
    ∃ g : ℝ → I5CollarInterior U, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g ∧
      Periodic g 1 ∧ (∀ t, N.ρ (g t).val = N.c ∧ (g t).val ∈ B) ∧
      isEmbeddedSlice i5CollarInteriorModel (fun t _ => g t) 0 := by
  let V := (Subtype.val : I5CollarInterior U → W U) ⁻¹' B
  have hV : IsOpen V := hB.preimage continuous_subtype_val
  let K := range γ
  have hK : IsCompact K := hp.compact_of_continuous one_ne_zero hγ.continuous
  have hKV : K ⊆ V := by rintro _ ⟨t,rfl⟩; exact hγB t
  let O := (V ×ˢ V) ∪ (Kᶜ ×ˢ univ)
  have hO : IsOpen O := (hV.prod hV).union (hK.isClosed.isOpen_compl.prod isOpen_univ)
  have hdiag (x : I5CollarInterior U) : (x,x) ∈ O := by
    by_cases hx : x ∈ K
    · exact Or.inl ⟨hKV hx,hKV hx⟩
    · exact Or.inr ⟨hx,mem_univ x⟩
  let h : ℝ → ℝ → I5CollarInterior U := fun t _ => γ t
  have hsm : ContMDiff 𝓘(ℝ,ℝ×ℝ) i5CollarInteriorModel ∞ (uncurry h) :=
    hγ.comp contDiff_fst.contMDiff
  obtain ⟨a,ha,hap,hal,_,hnear,hemb⟩ :=
    exists_embedded_slices (I := i5CollarInteriorModel) (h := h)
      (U := ∅) (P := ∅) (O := O) (by decide : 5 ≤ 5)
      (N.smooth.comp i5CollarInterior_val_smooth) (i5CollarInterior_level_regular N)
      hsm (fun t _ => hp t) (fun t _ => hlev t)
      isOpen_empty (fun _ _ => Iff.rfl) isClosed_empty (fun _ _ => Iff.rfl) (Subset.rfl)
      (fun _ hz => hz.elim) (fun _ _ _ hz => hz.elim) hO hdiag
  refine ⟨fun t => a t 0,ha.comp (contDiff_id.prodMk contDiff_const).contMDiff,
    fun t => hap t 0,fun t => ⟨hal t 0,?_⟩,hemb 0 (by simp)⟩
  rcases hnear t 0 with ht | ht
  · exact ht.2
  · exact (ht.1 (mem_range_self t)).elim

/-- The embedded periodic slice engine accepts the literal constant input
at an interior point on the first positive actual anchored frontier. -/
theorem anchored_i5_embedded_periodic_slice (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let N := originalNeat S 4
    ∃ b : ℕ, 4 ≤ b ∧
      ∃ g : ℝ → I5CollarInterior U, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g ∧
      Periodic g 1 ∧ (∀ t, N.ρ (g t).val = N.c ∧ (g t).val ∈ band S 0 b) ∧
      isEmbeddedSlice i5CollarInteriorModel (fun t _ => g t) 0 := by
  let S := H1F.anchoredOriginalRealization R
  let N := originalNeat S 4
  obtain ⟨b,x,ψ,i,r,hb,hx,hr,hSrc,hx0,hB,_,_,hρ⟩ := anchored_i5_interior_level_chart R
  have hxB : x.val ∈ band S 0 b := by
    rw [← hx0]
    exact hB (Metric.mem_ball_self hr)
  rw [neat_frontier_eq N] at hx
  exact ⟨b,hb,embedded_periodic_slice_in_band N (isOpen_band S 0 b)
    (γ := fun _ => x) contMDiff_const (fun _ => rfl) (fun _ => hx) (fun _ => hxB)⟩

end Poincare4D.H1.Handle.I5X
