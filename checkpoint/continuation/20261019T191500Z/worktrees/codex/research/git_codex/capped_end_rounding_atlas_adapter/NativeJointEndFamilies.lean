import NativeEndBoundary

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CappedEndRounding
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseSlabCrossing EndLocalRounding

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {k : ℕ} {hk : k≤4} {c : ℝ}

theorem bottomEndFamily_joint_smooth_at {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U:Set P))
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hz : z.val.1=D.χ y) :
    ContMDiffAt (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U:Set P) × ℝ => bottomEndFamily U D ε r δ R₀ R₁ w.2 w.1)
      (z,s) := by
  have hd : ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ,MorseModel 4) ∞ D.χ.symm z.val.1 :=
    hz ▸ original_chart_inverse_smooth D y hy
  have hc : ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      𝓘(ℝ,MorseModel 4 × ℝ) ∞
      (fun v : CappedCylinder (U:Set P) => (D.χ.symm v.val.1,(v.val.2:ℝ))) z := by
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact (hd.comp z (smooth_base U).contMDiffAt).prodMk (smooth_height U).contMDiffAt
  have ht : ContMDiffAt (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ))
      𝓘(ℝ,ℝ × (MorseModel 4 × ℝ)) ∞
      (fun w : CappedCylinder (U:Set P) × ℝ =>
        (w.2,(D.χ.symm w.1.val.1,(w.1.val.2:ℝ)))) (z,s) := by
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact contMDiffAt_snd.prodMk (hc.comp (z,s) contMDiffAt_fst)
  exact (contDiff_jointEndFamily hk c ε r δ R₀ R₁).contMDiff.contMDiffAt.comp (z,s) ht

theorem topEndFamily_joint_smooth_at {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U:Set P)) (hzU : z.val.1∈U)
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hz : (⟨z.val.1,hzU⟩ : U)=D.χ y) :
    ContMDiffAt (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U:Set P) × ℝ => topEndFamily U D ε r δ R₀ R₁ w.2 w.1)
      (z,s) := by
  let V : Opens (CappedCylinder (U:Set P) × ℝ) :=
    ⟨{w | w.1.val.1∈U},U.isOpen.preimage ((smooth_base U).continuous.comp continuous_fst)⟩
  let π : V → U := fun v => ⟨v.val.1.val.1,v.property⟩
  let v : V := ⟨(z,s),hzU⟩
  have hπ : ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ))
      𝓘(ℝ,Euclidean4) ∞ π := by
    apply (ContMDiff.subtypeVal_comp_iff U π).mp
    exact (smooth_base U).comp (contMDiff_fst.comp (contMDiff_subtype_val (U:=V)))
  have hd : ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ,MorseModel 4) ∞ D.χ.symm (π v) := by
    change ContMDiffAt _ _ _ _ (⟨z.val.1,hzU⟩ : U)
    rw [hz]
    exact original_chart_inverse_smooth D y hy
  have htime : ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : V => 1-(w.val.1.val.2:ℝ)) :=
    contMDiff_const.sub ((smooth_height U).comp
      (contMDiff_fst.comp (contMDiff_subtype_val (U:=V))))
  have hinner : ContMDiffAt (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ))
      𝓘(ℝ,MorseModel 4 × ℝ) ∞ (fun w : V => (D.χ.symm (π w),1-(w.val.1.val.2:ℝ))) v := by
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact (hd.comp v hπ.contMDiffAt).prodMk htime.contMDiffAt
  have htotal : ContMDiffAt (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ))
      𝓘(ℝ,ℝ × (MorseModel 4 × ℝ)) ∞
      (fun w : V => (w.val.2,(D.χ.symm (π w),1-(w.val.1.val.2:ℝ)))) v := by
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact (contMDiff_snd.comp (contMDiff_subtype_val (U:=V))).contMDiffAt.prodMk hinner
  have heq : (fun w : V => topEndFamily U D ε r δ R₀ R₁ w.val.2 w.val.1)=
      fun w : V => endFamily hk c ε r δ R₀ R₁ w.val.2 (D.χ.symm (π w),1-(w.val.1.val.2:ℝ)) := by
    funext w
    unfold topEndFamily
    rw [dite_eq_left (show w.val.1.val.1∈U from w.property)]
  apply (contMDiffAt_subtype_iff (U:=V) (x:=v)).mp
  rw [heq]
  exact (contDiff_jointEndFamily hk c ε r δ R₀ R₁).contMDiff.contMDiffAt.comp v htotal

end Poincare4D.CappedEndRounding
