import Submission.P4D.Port436
import Submission.P4D.NormalizedProductExtension
import Submission.P4D.OneParameterAmbientExtension
import Submission.P4D.ParametricNormalization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofCubeExtension

variable {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E]

/-- The actual induction step: first extend the distinguished parameter path,
normalize it out on one common source neighborhood, construct all normalized
slices using the induction hypothesis, and restore the original path. -/
theorem ExtensionProperty.prod_unitInterval
    (h4 : Module.finrank ℝ E = 4) {p₀ : P}
    (ih : ExtensionProperty E P p₀) :
    ExtensionProperty E (P × unitInterval) (p₀,0) := by
  intro Ω U hUΩ f hi hv hzero C hC hCU
  let f₀ : C(unitInterval × U,E) := ⟨fun z => f ((p₀,z.1),z.2),
    f.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨KB,hKB,B,hB,hBi,hBzero,hBfix,N₀,hCN₀,hN₀U,hBagr⟩ :=
    LashofOneParameterExtension.exists_one_parameter_ambient_extension h4 Ω U hUΩ f₀
      (fun t => hi (p₀,t)) (fun t => hv (p₀,t)) hzero C hC hCU
  let j : C(N₀,U) := ⟨fun x => ⟨x.val,hN₀U x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let F : C((P × unitInterval) × N₀,Ω) :=
    ⟨fun z => ⟨f (z.1,j z.2),hv z.1 (j z.2)⟩,
      (f.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _⟩
  let G := LashofParametricNormalization.normalize F B hBi
  let g : C((P × unitInterval) × N₀,E) :=
    ⟨fun z => (G z).val,continuous_subtype_val.comp G.continuous⟩
  have hgi (p : P × unitInterval) : Injective (fun x : N₀ => g (p,x)) := by
    intro x y he
    have heG : G (p,x) = G (p,y) := Subtype.ext he
    have heF : F (p,x) = F (p,y) := (B p.2).symm.injective heG
    exact Subtype.ext (congrArg (fun z : U => z.val) (hi p (congrArg Subtype.val heF)))
  have hgv : ∀ p x, g (p,x) ∈ Ω := fun p x => (G (p,x)).property
  have hgz (t : unitInterval) (x : N₀) : g ((p₀,t),x) = x.val := by
    have hb : B t ⟨x.val,hUΩ (hN₀U x.property)⟩ = F ((p₀,t),x) :=
      Subtype.ext (hBagr t x)
    change ((B t).symm (F ((p₀,t),x))).val = x.val
    rw [← hb,(B t).symm_apply_apply]
  obtain ⟨KA,hKA,A,hA,hAi,hAzero,hAfix,N,hCN,hNN₀,hAagr⟩ :=
    exists_normalized_product_extension h4 p₀ ih Ω N₀ (hN₀U.trans hUΩ)
      g hgi hgv hgz C hC hCN₀
  let R := LashofParametricNormalization.restore B A
  refine ⟨KB ∪ KA,hKB.union hKA,R,
    LashofParametricNormalization.continuous_restore B A hB hA,
    LashofParametricNormalization.continuous_restore_symm B A hBi hAi,
    LashofParametricNormalization.restore_base B A p₀ 0 hBzero (hAzero 0),
    LashofParametricNormalization.restore_fixed B A KB KA hBfix hAfix,
    N,hCN,hNN₀.trans hN₀U,?_⟩
  intro p x
  have ha : A p ⟨x.val,hUΩ (hN₀U (hNN₀ x.property))⟩ =
      (B p.2).symm (F (p,⟨x.val,hNN₀ x.property⟩)) :=
    Subtype.ext (hAagr p x)
  change (B p.2 (A p ⟨x.val,hUΩ (hN₀U (hNN₀ x.property))⟩)).val = _
  rw [ha,(B p.2).apply_symm_apply]
  rfl

end LashofCubeExtension
