import I5XCollarInteriorAtlas
import I5XCollarExports
import H1I3NativeMiddle

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The actual positive-stage frontier has an interior regular chart within the
same open band as the genuine finite generator and contraction input. -/
theorem anchored_i5_interior_level_chart (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let N := originalNeat S 4
    ∃ (b : ℕ) (x : I5CollarInterior U)
      (ψ : OpenPartialHomeomorph (Fin 5 → ℝ) (I5CollarInterior U))
      (i : Fin 5) (r : ℝ), 4 ≤ b ∧ x.val ∈ frontier (originalTail S 4) ∧
      0 < r ∧ ball 0 r ⊆ ψ.source ∧ ψ 0 = x ∧
      MapsTo (Subtype.val ∘ ψ) (ball 0 r) (band S 0 b) ∧
      ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) i5CollarInteriorModel ∞ ψ ψ.source ∧
      ContMDiffOn i5CollarInteriorModel 𝓘(ℝ,Fin 5 → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.source, N.ρ (ψ y).val = N.c + y i := by
  let S := H1F.anchoredOriginalRealization R
  let N := originalNeat S 4
  obtain ⟨b,k,hb,hk,hB,f,hgen,hf,hF⟩ := anchored_i5_interiorCircle_actual_input R
  let j : Fin k := ⟨0,hk⟩
  let v := f j (collarTurn 0)
  have hvB := (hf j (collarTurn 0)).1
  have hvInt := (hf j (collarTurn 0)).2
  rw [I3Middle.physical_interior_native] at hvInt
  let x : I5CollarInterior U := ⟨v.val,hvInt⟩
  obtain ⟨ψ,i,r,hr,hsub,hψ0,hψ,hinv,hρ⟩ :=
    i5CollarInterior_level_chart N x v.property
  have hc := (continuous_subtype_val.comp_continuousOn ψ.continuousOn).continuousAt
    (ψ.open_source.mem_nhds (hsub (mem_ball_self hr)))
  have hxB : ((Subtype.val : I5CollarInterior U → W U) ∘ ψ) 0 ∈ band S 0 b := by
    change (ψ 0).val ∈ band S 0 b
    rw [hψ0]
    exact hvB
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hc (hB.mem_nhds hxB))
  have hmin : 0 < min d r := lt_min hd hr
  refine ⟨b,x,ψ,i,min d r,hb,v.property,hmin,?_,hψ0,?_,hψ,hinv,hρ⟩
  · exact (ball_subset_ball (min_le_right _ _)).trans hsub
  · exact fun _ h => hδ (ball_subset_ball (min_le_left _ _) h)

end Poincare4D.H1.Handle.I5X
