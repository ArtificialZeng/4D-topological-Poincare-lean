import MovingCornerSignCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualMovingCornerSignNormalization
open CleanArcRealization WhitneyBoundaryRealization

/-- Equal nonzero endpoint volume signs are normalized by one moving normal
reflection. No disk, stationary source, or real boundary parameter changes. -/
theorem movingCornerSignNormalization : movingCornerSignNormalizationTarget := by
  intro δ χ σ Uχ hUχ haxis hχ hprod
  rcases mul_pos_iff.mp hprod with ⟨hm,hp⟩ | ⟨hm,hp⟩
  · refine ⟨ContinuousLinearEquiv.refl ℝ Plane, Or.inl rfl,
      (fun _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hUχ
    · simpa using haxis
    · simpa using hχ
    · intro t ht hind
      simpa using hind
    · simpa using hm
    · simpa using hp
  · refine ⟨Complex.conjCLE, Or.inr rfl, normalReflection_real, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hUχ.preimage Complex.conjCLE.continuous
    · intro t ht
      change Complex.conjCLE (t : Plane) ∈ Uχ
      simpa only [normalReflection_real] using haxis t ht
    · exact hχ.comp Complex.conjCLE.contDiff.contDiffOn (fun _ hz => hz)
    · intro t ht hind
      exact cleanColumns_normalReflection δ χ Uχ hUχ hχ t (haxis t ht) hind
    · rw [cornerVolume_normalReflection δ χ Uχ hUχ hχ (-1)
        (haxis (-1) (by constructor <;> norm_num))]
      exact neg_pos.mpr hm
    · rw [cornerVolume_normalReflection δ χ Uχ hUχ hχ 1
        (haxis 1 (by constructor <;> norm_num))]
      exact neg_pos.mpr hp

end Poincare4D.ActualMovingCornerSignNormalization
