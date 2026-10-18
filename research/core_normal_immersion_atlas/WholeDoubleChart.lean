import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A whole-image double-point chart from the actual differential of two
source branches and the closed-map consequence of properness. The inverse
function theorem straightens the two actual branches simultaneously; the
closed image of the remote source removes every hidden sheet. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart

abbrev Ambient := ℂ × ℂ
variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

def branchCoordinates (f : C(N,M)) (a : OpenPartialHomeomorph ℂ N)
    (c : OpenPartialHomeomorph Ambient M) (z : ℂ) : Ambient := c.symm (f (a z))

def sumCoordinates (F G : ℂ → Ambient) (p : Ambient) : Ambient := F p.1 + G p.2

theorem hasFDerivAt_sumCoordinates {F G : ℂ → Ambient}
    (hF : DifferentiableAt ℝ F 0) (hG : DifferentiableAt ℝ G 0) :
    HasFDerivAt (sumCoordinates F G)
      ((fderiv ℝ F 0).coprod (fderiv ℝ G 0)) 0 := by
  have ha := hF.hasFDerivAt.comp (0 : Ambient) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have hb := hG.hasFDerivAt.comp (0 : Ambient) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
  have heq : (fderiv ℝ F 0).coprod (fderiv ℝ G 0) =
      (fderiv ℝ F 0).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
        (fderiv ℝ G 0).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) := by
    apply ContinuousLinearMap.ext
    intro p
    rfl
  rw [heq]
  exact ha.add hb

/-- Every preimage of the central value is in one of the two displayed
source charts. Properness is used only through its actual closed-map
consequence. The conclusion identifies every source representative, not
merely the two displayed tangent planes. -/
theorem exists_whole_double_chart (f : C(N,M)) (hfclosed : IsClosedMap f)
    (a b : OpenPartialHomeomorph ℂ N) (c : OpenPartialHomeomorph Ambient M)
    (ha : (0:ℂ) ∈ a.source) (hb : (0:ℂ) ∈ b.source)
    (hc : (0:Ambient) ∈ c.source)
    (hfa : f (a 0) = c 0) (hfb : f (b 0) = c 0)
    (hfiber : ∀ x, f x = c 0 → x = a 0 ∨ x = b 0)
    (hF : ContDiffAt ℝ 1 (branchCoordinates f a c) 0)
    (hG : ContDiffAt ℝ 1 (branchCoordinates f b c) 0)
    (htrans : Function.Bijective
      (((fderiv ℝ (branchCoordinates f a c) 0).coprod
        (fderiv ℝ (branchCoordinates f b c) 0)) : Ambient → Ambient)) :
    ∃ d : OpenPartialHomeomorph Ambient M,
      (0:Ambient) ∈ d.source ∧ d 0 = c 0 ∧
      (∀ p ∈ d.source, ∀ x : N, d p = f x ↔
        (p.2 = 0 ∧ x = a p.1) ∨ (p.1 = 0 ∧ x = b p.2)) ∧
      ∀ p ∈ d.source, d p ∈ range f ↔ p.1 = 0 ∨ p.2 = 0 := by
  let F := branchCoordinates f a c
  let G := branchCoordinates f b c
  have hF0 : F 0 = 0 := by
    change c.symm (f (a 0)) = 0
    rw [hfa,c.left_inv hc]
  have hG0 : G 0 = 0 := by
    change c.symm (f (b 0)) = 0
    rw [hfb,c.left_inv hc]
  let L : Ambient ≃L[ℝ] Ambient :=
    (LinearEquiv.ofInjectiveEndo
      (((fderiv ℝ F 0).coprod (fderiv ℝ G 0)).toLinearMap) htrans.1).toContinuousLinearEquiv
  have hderiv : HasFDerivAt (sumCoordinates F G) (L : Ambient →L[ℝ] Ambient) 0 :=
    hasFDerivAt_sumCoordinates (hF.differentiableAt (by norm_num))
      (hG.differentiableAt (by norm_num))
  have hFa : ContDiffAt ℝ 1 (fun p : Ambient => F p.1) 0 :=
    ContDiffAt.comp (f := Prod.fst) (g := F) (0:Ambient) hF contDiffAt_fst
  have hGb : ContDiffAt ℝ 1 (fun p : Ambient => G p.2) 0 :=
    ContDiffAt.comp (f := Prod.snd) (g := G) (0:Ambient) hG contDiffAt_snd
  have hcont : ContDiffAt ℝ 1 (sumCoordinates F G) 0 := hFa.add hGb
  have hstrict := hcont.hasStrictFDerivAt' hderiv (by norm_num)
  let E := hstrict.toOpenPartialHomeomorph (sumCoordinates F G)
  have hE0 : (0:Ambient) ∈ E.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hsum0 : sumCoordinates F G 0 = 0 := by
    change F 0 + G 0 = 0
    rw [hF0,hG0,add_zero]
  let Sa : Set ℂ := a.source ∩ a ⁻¹' (f ⁻¹' c.target)
  let Sb : Set ℂ := b.source ∩ b ⁻¹' (f ⁻¹' c.target)
  have hSa : IsOpen Sa := a.isOpen_inter_preimage (c.open_target.preimage f.continuous)
  have hSb : IsOpen Sb := b.isOpen_inter_preimage (c.open_target.preimage f.continuous)
  have hSa0 : (0:ℂ) ∈ Sa := by
    refine ⟨ha,?_⟩
    change f (a 0) ∈ c.target
    rw [hfa]
    exact c.map_source hc
  have hSb0 : (0:ℂ) ∈ Sb := by
    refine ⟨hb,?_⟩
    change f (b 0) ∈ c.target
    rw [hfb]
    exact c.map_source hc
  let J := (E.trans c).restrOpen (Sa ×ˢ Sb) (hSa.prod hSb)
  have hJ0 : (0:Ambient) ∈ J.source := by
    exact ⟨⟨hE0,by change sumCoordinates F G 0 ∈ c.source; rwa [hsum0]⟩,hSa0,hSb0⟩
  have hJcenter : J 0 = c 0 := by
    change c (sumCoordinates F G 0) = c 0
    rw [hsum0]
  have hJsource (p : Ambient) (hp : p ∈ J.source) : p.1 ∈ Sa ∧ p.2 ∈ Sb := hp.2
  have haxisA (z : ℂ) (hz : (z,0) ∈ J.source) : J (z,0) = f (a z) := by
    change c (F z + G 0) = f (a z)
    rw [hG0,add_zero]
    exact c.right_inv (hJsource (z,0) hz).1.2
  have haxisB (z : ℂ) (hz : (0,z) ∈ J.source) : J (0,z) = f (b z) := by
    change c (F 0 + G z) = f (b z)
    rw [hF0,zero_add]
    exact c.right_inv (hJsource (0,z) hz).2.2
  let Pa : Set ℂ := {z | (z,0) ∈ J.source}
  let Pb : Set ℂ := {z | (0,z) ∈ J.source}
  have hPa : IsOpen Pa := J.open_source.preimage (continuous_id.prodMk continuous_const)
  have hPb : IsOpen Pb := J.open_source.preimage (continuous_const.prodMk continuous_id)
  have hPaSub : Pa ⊆ a.source := fun z hz => (hJsource (z,0) hz).1.1
  have hPbSub : Pb ⊆ b.source := fun z hz => (hJsource (0,z) hz).2.1
  let U : Set N := a '' Pa ∪ b '' Pb
  have hU : IsOpen U :=
    (a.isOpen_image_of_subset_source hPa hPaSub).union
      (b.isOpen_image_of_subset_source hPb hPbSub)
  let W : Set M := (f '' Uᶜ)ᶜ
  have hW : IsOpen W := (hfclosed _ hU.isClosed_compl).isOpen_compl
  have hW0 : c 0 ∈ W := by
    rintro ⟨x,hx,heq⟩
    rcases hfiber x heq with h | h
    · exact hx (Or.inl ⟨0,hJ0,h.symm⟩)
    · exact hx (Or.inr ⟨0,hJ0,h.symm⟩)
  let V : Set Ambient := J.source ∩ J ⁻¹' W
  have hV : IsOpen V := J.isOpen_inter_preimage hW
  let d := J.restrOpen V hV
  have hd0 : (0:Ambient) ∈ d.source := by
    refine ⟨hJ0,hJ0,?_⟩
    change J 0 ∈ W
    rw [hJcenter]
    exact hW0
  have hdfiber (p : Ambient) (hp : p ∈ d.source) (x : N) : d p = f x ↔
      (p.2 = 0 ∧ x = a p.1) ∨ (p.1 = 0 ∧ x = b p.2) := by
    constructor
    · intro heq
      have hfxW : f x ∈ W := heq ▸ hp.2.2
      have hxU : x ∈ U := by
        by_contra h
        exact hfxW ⟨x,h,rfl⟩
      rcases hxU with ⟨z,hz,hzx⟩ | ⟨z,hz,hzx⟩
      · have he : J p = J (z,0) := by
          rw [haxisA z hz,hzx]
          exact heq
        have hi := J.injOn hp.1 hz he
        left
        refine ⟨congrArg Prod.snd hi,?_⟩
        rw [congrArg Prod.fst hi]
        exact hzx.symm
      · have he : J p = J (0,z) := by
          rw [haxisB z hz,hzx]
          exact heq
        have hi := J.injOn hp.1 hz he
        right
        refine ⟨congrArg Prod.fst hi,?_⟩
        rw [congrArg Prod.snd hi]
        exact hzx.symm
    · rintro (⟨hp2,rfl⟩ | ⟨hp1,rfl⟩)
      · have he : p = (p.1,0) := Prod.ext rfl hp2
        change J p = f (a p.1)
        exact he ▸ haxisA p.1 (he ▸ hp.1)
      · have he : p = (0,p.2) := Prod.ext hp1 rfl
        change J p = f (b p.2)
        exact he ▸ haxisB p.2 (he ▸ hp.1)
  refine ⟨d,hd0,hJcenter,hdfiber,?_⟩
  intro p hp
  constructor
  · rintro ⟨x,hx⟩
    rcases (hdfiber p hp x).mp hx.symm with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  · rintro (h1 | h2)
    · exact ⟨b p.2,((hdfiber p hp _).mpr (Or.inr ⟨h1,rfl⟩)).symm⟩
    · exact ⟨a p.1,((hdfiber p hp _).mpr (Or.inl ⟨h2,rfl⟩)).symm⟩

end Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart
