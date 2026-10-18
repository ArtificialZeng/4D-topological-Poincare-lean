import DifferentialGeometry.Topology.Morse.Attachment.ModelHandle

/-! The actual full quadratic model crossing restricted to a positive halfspace.
Both directions are explicit homeomorphisms. No smoothness of the square-root
boundary change, nor any global capped-slab conclusion, is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseFullSlab
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment

private theorem round_positive_coordinate {n k:ℕ} (hk:k≤n) (ε r δ:ℝ)
    (hδ:0<δ) (hδr:δ<r^2) (j:Fin (n-k)) (y:MorseModel n) :
    0≤posPart hk (modelSharpUnionRound hk ε r δ y) j ↔ 0≤posPart hk y j := by
  have hr:r≠0 := by intro h;rw [h] at hδr;nlinarith
  have hscale : 0<Real.sqrt (smoothCap ε r δ (‖negPart hk y‖^2)/
      modelSharpUnionBound ε r (‖negPart hk y‖^2)) :=
    Real.sqrt_pos.mpr (div_pos (smoothCap_pos hδ hδr) (modelSharpUnionBound_pos hr))
  unfold modelSharpUnionRound
  rw [posPart_recombine]
  change 0≤Real.sqrt _*posPart hk y j ↔ 0≤posPart hk y j
  exact mul_nonneg_iff_of_pos_left hscale

private theorem unstretch_positive_coordinate {n k:ℕ} (hk:k≤n) (ε r δ:ℝ)
    (hδ:0<δ) (hδr:δ<r^2) (j:Fin (n-k)) (y:MorseModel n) :
    0≤posPart hk (modelAttachedUnstretch hk ε r δ y) j ↔ 0≤posPart hk y j := by
  have hr:r≠0 := by intro h;rw [h] at hδr;nlinarith
  have hscale : 0<Real.sqrt ((‖negPart hk y‖^2+r^2)/smoothCap ε r δ (‖negPart hk y‖^2)) :=
    Real.sqrt_pos.mpr (div_pos (by nlinarith [sq_nonneg ‖negPart hk y‖,sq_pos_of_ne_zero hr])
      (smoothCap_pos hδ hδr))
  rw [modelAttachedUnstretch_posPart]
  change 0≤Real.sqrt _*posPart hk y j ↔ 0≤posPart hk y j
  exact mul_nonneg_iff_of_pos_left hscale

/-- The full model crossing preserves each positive-coordinate halfspace in
BOTH directions. This includes its entire coordinate-zero boundary. -/
theorem model_crossing_halfspace_iff {n k:ℕ} (hk:k≤n) (c ε r δ:ℝ)
    (hδ:0<δ) (hδr:δ<r^2) (j:Fin (n-k))
    (y:{y:MorseModel n // y∈sublevel (morseNormalForm hk c) (c-ε)∪modelHandle hk ε r}) :
    0≤posPart hk ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr) y).val j ↔
      0≤posPart hk y.val j := by
  change 0≤posPart hk (modelAttachedUnstretch hk ε r δ (modelSharpUnionRound hk ε r δ y.val)) j ↔ _
  rw [unstretch_positive_coordinate hk ε r δ hδ hδr,
    round_positive_coordinate hk ε r δ hδ hδr]

/-- An actual homeomorphism of the entire lower-sublevel/closed-handle union
in a positive halfspace onto the entire ORIGINAL upper quadratic sublevel in
that halfspace. The target is not the modified or rounded function. -/
def boundaryModelCrossing {n k:ℕ} (hk:k≤n) (c ε r δ:ℝ)
    (hδ:0<δ) (hδr:δ<r^2) (j:Fin (n-k)) :
    {y:MorseModel n // (y∈sublevel (morseNormalForm hk c) (c-ε)∪modelHandle hk ε r) ∧
      0≤posPart hk y j} ≃ₜ
    {y:MorseModel n // morseNormalForm hk c y≤c+r^2/2 ∧ 0≤posPart hk y j} where
  toFun y := ⟨((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr) ⟨y.val,y.property.1⟩).val,
    ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr) ⟨y.val,y.property.1⟩).property,
    (model_crossing_halfspace_iff hk c ε r δ hδ hδr j ⟨y.val,y.property.1⟩).mpr y.property.2⟩
  invFun z := ⟨((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm ⟨z.val,z.property.1⟩).val,
    ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm ⟨z.val,z.property.1⟩).property,by
      have h := model_crossing_halfspace_iff hk c ε r δ hδ hδr j
        ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm ⟨z.val,z.property.1⟩)
      rw [Homeomorph.apply_symm_apply] at h
      exact h.mp z.property.2⟩
  left_inv y := by
    apply Subtype.ext
    change (((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm
      ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr) ⟨y.val,y.property.1⟩)).val)=y.val
    exact congrArg Subtype.val ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm_apply_apply
      ⟨y.val,y.property.1⟩)
  right_inv z := by
    apply Subtype.ext
    change (((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr)
      ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm ⟨z.val,z.property.1⟩)).val)=z.val
    exact congrArg Subtype.val ((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).apply_symm_apply
      ⟨z.val,z.property.1⟩)
  continuous_toFun := (((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).continuous.comp
    (continuous_subtype_val.subtype_mk (fun y=>y.property.1))).subtype_val).subtype_mk _
  continuous_invFun := (((modelSharpUnionToUpperHomeo hk c ε r δ hδ hδr).symm.continuous.comp
    (continuous_subtype_val.subtype_mk (fun z=>z.property.1))).subtype_val).subtype_mk _

end Poincare4D.ProperMorseFullSlab
