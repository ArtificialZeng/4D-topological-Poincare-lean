import H2KFlowBox
import H2KTriadUnion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace

namespace Poincare4D.H2K

section Parameter
variable {A : Type} [TopologicalSpace A] [T2Space A]
variable {d : A → ℝ × ℝ} {K C : Set A} {a : ℝ}
variable (D : ProductFlowData d K C a) (hK : IsCompact K)
variable (l : C(unitInterval,ℝ × ℝ)) (hl : ∀ t, l t ∈ depthBox a) (hi : Injective l)

def stripParam : C(K × unitInterval,A) where
  toFun q := D.prodChart.symm (q.1,l q.2)
  continuous_toFun := D.prodChart.symm.continuousOn.comp_continuous
    (continuous_fst.prodMk (l.continuous.comp continuous_snd)) (fun q => hl q.2)

include hi in
theorem stripParam_injective : Injective (stripParam D l hl) := by
  intro x y h
  have he := congrArg D.prodChart h
  change D.prodChart (D.prodChart.symm (x.1,l x.2)) =
    D.prodChart (D.prodChart.symm (y.1,l y.2)) at he
  rw [D.prodChart.right_inv (hl x.2),D.prodChart.right_inv (hl y.2)] at he
  have h₁ := congrArg (fun z : K × (ℝ × ℝ) => z.1) he
  have h₂ := congrArg (fun z : K × (ℝ × ℝ) => z.2) he
  exact Prod.ext h₁ (hi h₂)

def stripSet : Set A := range (stripParam D l hl)

def stripEdge : Set A := range (fun x : K => stripParam D l hl (x,0))

include hK in
theorem stripSet_compact : IsCompact (stripSet D l hl) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isCompact_range (stripParam D l hl).continuous

include hK in
theorem stripEdge_compact : IsCompact (stripEdge D l hl) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isCompact_range ((stripParam D l hl).continuous.comp (continuous_id.prodMk continuous_const))

theorem stripParam_read (q : K × unitInterval) :
    d (stripParam D l hl q) = l q.2 :=
  congrArg Prod.snd (D.prodChart.right_inv (hl q.2))

theorem stripParam_region (q : K × unitInterval) :
    stripParam D l hl q ∈ D.region := D.prodChart.map_target (hl q.2)

theorem stripSet_iff {x : A} (hx : x ∈ D.region) :
    x ∈ stripSet D l hl ↔ d x ∈ range l := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.2,(stripParam_read D l hl q).symm⟩
  · rintro ⟨t,ht⟩
    refine ⟨((D.prodChart x).1,t),?_⟩
    change D.prodChart.symm ((D.prodChart x).1,l t) = x
    rw [ht]
    exact D.prodChart.left_inv hx

include hK hi in
def stripParamHomeo : (K × unitInterval) ≃ₜ stripSet D l hl := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ((stripParam D l hl).continuous.isClosedEmbedding (stripParam_injective D l hl hi)).isEmbedding.toHomeomorph

include hK hi in
def stripEdgeHomeo : K ≃ₜ stripEdge D l hl := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h₁ := (stripParam D l hl).continuous.comp
    (continuous_id.prodMk continuous_const : Continuous (fun x : K => (x,(0:unitInterval))))
  have h₂ : Injective (fun x : K => stripParam D l hl (x,0)) := fun _ _ h =>
    congrArg Prod.fst ((stripParam_injective D l hl hi) h)
  exact (h₁.isClosedEmbedding h₂).isEmbedding.toHomeomorph

include hK hi in
def stripChart : stripSet D l hl ≃ₜ stripEdge D l hl × unitInterval :=
  (stripParamHomeo D hK l hl hi).symm.trans
    ((stripEdgeHomeo D hK l hl hi).prodCongr (Homeomorph.refl unitInterval))

theorem stripChart_parameter (q : K × unitInterval) :
    (stripChart D hK l hl hi (stripParamHomeo D hK l hl hi q)).2 = q.2 := by
  simp only [stripChart,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

end Parameter
end Poincare4D.H2K
