import WholeDoubleChart
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! A regular whole-image chart derived from the actual injective differential.
No local-normal-form conclusion is an input. Closedness of the map isolates
its unique source preimage after the inverse-function construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.CoreNormalImmersionAtlas.WholeRegularChart
open WholeDoubleChart
variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- The elementary proper-map isolation step, usable independently of any
immersion or normal form. No compactness of the whole source is required. -/
theorem exists_open_target_of_fiber_subset (f : N → M) (hf : IsClosedMap f)
    (y : M) (U : Set N) (hU : IsOpen U) (hfiber : ∀ x, f x = y → x ∈ U) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ f ⁻¹' W ⊆ U := by
  let W : Set M := (f '' Uᶜ)ᶜ
  refine ⟨W,(hf _ hU.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (hfiber x he)
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

/-- An actual two-dimensional normal linear map is constructed from an
injective real differential into four-space. It is not a chosen normal-form
or derivative-sign field. -/
theorem exists_normal_complement (L : ℂ →L[ℝ] Ambient) (hL : Function.Injective L) :
    ∃ K : ℂ →L[ℝ] Ambient, Function.Bijective (L.coprod K) := by
  let h := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hL
  let P := h.complement
  have hcompl : IsCompl L.range P := h.isCompl_complement
  have hrange : Module.finrank ℝ L.range = 2 := by
    rw [LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL,
      Complex.finrank_real_complex]
  have hdim : Module.finrank ℝ P = 2 := by
    have hd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hrange,Module.finrank_prod,Complex.finrank_real_complex] at hd
    omega
  obtain ⟨Q⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (R := ℝ) (M := ℂ) (M' := P) (by rw [Complex.finrank_real_complex,hdim])
  let e := ((LinearEquiv.ofInjective L.toLinearMap hL).prodCongr Q).trans
    (Submodule.prodEquivOfIsCompl L.range P hcompl)
  let K : ℂ →L[ℝ] Ambient :=
    ⟨P.subtype.comp Q.toLinearMap,LinearMap.continuous_of_finiteDimensional _⟩
  refine ⟨K,?_⟩
  change Function.Bijective (e : Ambient → Ambient)
  exact e.bijective


/-- A true regular normal chart from an injective actual differential and a
single whole central preimage. Remote source sheets are eliminated by the
closed-map argument, rather than ruled out by a normal-form assumption. -/
theorem exists_whole_regular_chart (f : C(N,M)) (hfclosed : IsClosedMap f)
    (a : OpenPartialHomeomorph ℂ N) (c : OpenPartialHomeomorph Ambient M)
    (ha : (0:ℂ) ∈ a.source) (hc : (0:Ambient) ∈ c.source)
    (hfa : f (a 0) = c 0)
    (hfiber : ∀ x, f x = c 0 → x = a 0)
    (hF : ContDiffAt ℝ 1 (branchCoordinates f a c) 0)
    (hinj : Function.Injective (fderiv ℝ (branchCoordinates f a c) 0)) :
    ∃ d : OpenPartialHomeomorph Ambient M,
      (0:Ambient) ∈ d.source ∧ d 0 = c 0 ∧
      (∀ p ∈ d.source, ∀ x : N, d p = f x ↔ p.2 = 0 ∧ x = a p.1) ∧
      ∀ p ∈ d.source, d p ∈ range f ↔ p.2 = 0 := by
  let F := branchCoordinates f a c
  have hF0 : F 0 = 0 := by
    change c.symm (f (a 0)) = 0
    rw [hfa,c.left_inv hc]
  obtain ⟨K,hK⟩ := exists_normal_complement (fderiv ℝ F 0) hinj
  let L : Ambient ≃L[ℝ] Ambient :=
    (LinearEquiv.ofInjectiveEndo ((fderiv ℝ F 0).coprod K).toLinearMap hK.1).toContinuousLinearEquiv
  have hderiv : HasFDerivAt (sumCoordinates F K) (L : Ambient →L[ℝ] Ambient) 0 := by
    change HasFDerivAt (sumCoordinates F K) ((fderiv ℝ F 0).coprod K) 0
    have h := hasFDerivAt_sumCoordinates (hF.differentiableAt (by norm_num))
      (K.differentiableAt (x := (0:ℂ)))
    simpa only [ContinuousLinearMap.fderiv] using h
  have hFa : ContDiffAt ℝ 1 (fun p : Ambient => F p.1) 0 :=
    ContDiffAt.comp (f := Prod.fst) (g := F) (0:Ambient) hF contDiffAt_fst
  have hKb : ContDiffAt ℝ 1 (fun p : Ambient => K p.2) 0 :=
    ContDiffAt.comp (f := Prod.snd) (g := K) (0:Ambient) K.contDiff.contDiffAt contDiffAt_snd
  have hcont : ContDiffAt ℝ 1 (sumCoordinates F K) 0 := hFa.add hKb
  have hstrict := hcont.hasStrictFDerivAt' hderiv (by norm_num)
  let E := hstrict.toOpenPartialHomeomorph (sumCoordinates F K)
  have hE0 : (0:Ambient) ∈ E.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hsum0 : sumCoordinates F K 0 = 0 := by
    change F 0 + K 0 = 0
    rw [hF0,map_zero,add_zero]
  let Sa : Set ℂ := a.source ∩ a ⁻¹' (f ⁻¹' c.target)
  have hSa : IsOpen Sa := a.isOpen_inter_preimage (c.open_target.preimage f.continuous)
  have hSa0 : (0:ℂ) ∈ Sa := by
    refine ⟨ha,?_⟩
    change f (a 0) ∈ c.target
    rw [hfa]
    exact c.map_source hc
  let J := (E.trans c).restrOpen (Sa ×ˢ (univ : Set ℂ)) (hSa.prod isOpen_univ)
  have hJ0 : (0:Ambient) ∈ J.source := by
    exact ⟨⟨hE0,by change sumCoordinates F K 0 ∈ c.source; rwa [hsum0]⟩,hSa0,mem_univ _⟩
  have hJcenter : J 0 = c 0 := by
    change c (sumCoordinates F K 0) = c 0
    rw [hsum0]
  have haxis (z : ℂ) (hz : (z,0) ∈ J.source) : J (z,0) = f (a z) := by
    change c (F z + K 0) = f (a z)
    rw [map_zero,add_zero]
    exact c.right_inv hz.2.1.2
  let P : Set ℂ := {z | (z,0) ∈ J.source}
  have hP : IsOpen P := J.open_source.preimage (continuous_id.prodMk continuous_const)
  have hPsub : P ⊆ a.source := fun z hz => hz.2.1.1
  let U : Set N := a '' P
  have hU : IsOpen U := a.isOpen_image_of_subset_source hP hPsub
  obtain ⟨W,hW,hW0,hpre⟩ := exists_open_target_of_fiber_subset f hfclosed (c 0) U hU (by
    intro x hx
    exact ⟨0,hJ0,(hfiber x hx).symm⟩)
  let V : Set Ambient := J.source ∩ J ⁻¹' W
  have hV : IsOpen V := J.isOpen_inter_preimage hW
  let d := J.restrOpen V hV
  have hd0 : (0:Ambient) ∈ d.source := by
    refine ⟨hJ0,hJ0,?_⟩
    change J 0 ∈ W
    rw [hJcenter]
    exact hW0
  have hdfiber (p : Ambient) (hp : p ∈ d.source) (x : N) :
      d p = f x ↔ p.2 = 0 ∧ x = a p.1 := by
    constructor
    · intro heq
      have hfxW : f x ∈ W := heq ▸ hp.2.2
      obtain ⟨z,hz,hzx⟩ := hpre hfxW
      have he : J p = J (z,0) := by
        rw [haxis z hz,hzx]
        exact heq
      have hi := J.injOn hp.1 hz he
      refine ⟨congrArg Prod.snd hi,?_⟩
      rw [congrArg Prod.fst hi]
      exact hzx.symm
    · rintro ⟨hp2,rfl⟩
      have he : p = (p.1,0) := Prod.ext rfl hp2
      change J p = f (a p.1)
      exact he ▸ haxis p.1 (he ▸ hp.1)
  refine ⟨d,hd0,hJcenter,hdfiber,?_⟩
  intro p hp
  constructor
  · rintro ⟨x,hx⟩
    exact ((hdfiber p hp x).mp hx.symm).1
  · intro hp2
    exact ⟨a p.1,((hdfiber p hp _).mpr ⟨hp2,rfl⟩).symm⟩

end Poincare4D.CoreNormalImmersionAtlas.WholeRegularChart
