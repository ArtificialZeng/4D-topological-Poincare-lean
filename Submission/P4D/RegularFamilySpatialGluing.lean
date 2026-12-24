import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Mathlib.Topology.ContinuousMap.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily)

namespace LashofSpatialPasting

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q]

/-- Actual open spatial restriction into a larger open domain. -/
def restrictOpen {U V : TopologicalSpace.Opens M}
    (f : RegularFamily P V Q) (hUV : U ≤ V) : RegularFamily P U Q where
  eval := ⟨fun z => f.eval (z.1, ⟨z.2.val, hUV z.2.property⟩),
    f.eval.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩
  regular := by
    have hi : IsOpenEmbedding (Set.inclusion hUV) :=
      IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal
        U.isOpen.isOpenEmbedding_subtypeVal
    exact f.regular.comp ((Homeomorph.refl P).isOpenEmbedding.prodMap hi).isLocalHomeomorph

section Cover
variable {ι : Type*} (U : ι → TopologicalSpace.Opens M)
  (f : ∀ i, RegularFamily P (U i) Q)
  (hcompat : ∀ i j (p : P) (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
    (f i).eval (p, ⟨x, hi⟩) = (f j).eval (p, ⟨x, hj⟩))
  (hcover : ∀ x : M, ∃ i, x ∈ U i)

private def productDomain (i : ι) : Set (P × M) := univ ×ˢ (U i : Set M)

private def onProductDomain (i : ι) : C(productDomain (P := P) U i, Q) :=
  ⟨fun z => (f i).eval (z.val.1, ⟨z.val.2, z.property.2⟩),
    (f i).eval.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩

include hcompat in
private theorem product_compat (i j : ι) (z : P × M)
    (hi : z ∈ productDomain (P := P) U i) (hj : z ∈ productDomain (P := P) U j) :
    onProductDomain U f i ⟨z, hi⟩ = onProductDomain U f j ⟨z, hj⟩ :=
  hcompat i j z.1 z.2 hi.2 hj.2

include hcover in
private theorem product_cover (z : P × M) :
    ∃ i, productDomain (P := P) U i ∈ 𝓝 z := by
  obtain ⟨i, hi⟩ := hcover z.2
  exact ⟨i, (isOpen_univ.prod (U i).isOpen).mem_nhds ⟨mem_univ _, hi⟩⟩

def glueEval : C(P × M, Q) :=
  ContinuousMap.liftCover (productDomain (P := P) U) (onProductDomain U f)
    (product_compat U f hcompat) (product_cover U hcover)

theorem glueEval_eq (i : ι) (p : P) (x : U i) :
    glueEval U f hcompat hcover (p, x.val) = (f i).eval (p, x) := by
  exact ContinuousMap.liftCover_coe (S := productDomain (P := P) U)
    (φ := onProductDomain U f) (hφ := product_compat U f hcompat)
    (hS := product_cover U hcover) ⟨(p,x.val),⟨mem_univ _,x.property⟩⟩

/-- Open spatial pasting preserves regularity of the TOTAL parameter map. -/
def glue : RegularFamily P M Q where
  eval := glueEval U f hcompat hcover
  regular := by
    intro z
    obtain ⟨i, hi⟩ := hcover z.2
    let j : P × U i → P × M := fun y => (y.1, y.2.val)
    have hj : IsLocalHomeomorph j :=
      ((Homeomorph.refl P).isOpenEmbedding.prodMap
        (U i).isOpen.isOpenEmbedding_subtypeVal).isLocalHomeomorph
    let g : P × M → P × Q := fun y => (y.1, glueEval U f hcompat hcover y)
    have hgj : g ∘ j = fun y : P × U i => (y.1,(f i).eval y) := by
      funext y
      exact Prod.ext rfl (glueEval_eq U f hcompat hcover i y.1 y.2)
    have hg : IsLocalHomeomorph (g ∘ j) := by rw [hgj]; exact (f i).regular
    exact (hg.isLocalHomeomorphOn.of_comp_right hj.isLocalHomeomorphOn) z
      ⟨(z.1,⟨z.2,hi⟩),mem_univ _,rfl⟩

@[simp] theorem glue_eval (i : ι) (p : P) (x : U i) :
    (glue U f hcompat hcover).eval (p,x.val) = (f i).eval (p,x) :=
  glueEval_eq U f hcompat hcover i p x

theorem glue_unique (g : RegularFamily P M Q)
    (hg : ∀ i (p : P) (x : U i), g.eval (p,x.val) = (f i).eval (p,x)) :
    g.eval = (glue U f hcompat hcover).eval := by
  ext z
  obtain ⟨i,hi⟩ := hcover z.2
  exact (hg i z.1 ⟨z.2,hi⟩).trans (glue_eval U f hcompat hcover i z.1 ⟨z.2,hi⟩).symm

end Cover
end LashofSpatialPasting
