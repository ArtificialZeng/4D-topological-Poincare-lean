import WholeArcThickening

/-! Simultaneous local charts for the two genuine endpoint configurations.
At a transverse point the entire two sheets are coordinate axes. At a clean
shared boundary arc the two actual sheets are the two coordinate half-planes.
These maps are constructed by addition of the actual parametrizations; no
simultaneous-chart conclusion is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Filter
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def transversePair (δ f : Plane → FourSpace) (p q : Plane) (z : FourSpace) : FourSpace :=
  δ (p+z.1)+f (q+z.2)-δ p

theorem transversePair_surface (δ f : Plane → FourSpace) (p q : Plane)
    (h : f q=δ p) (z : Plane) : transversePair δ f p q (z,0)=δ (p+z) := by
  simp [transversePair,h]

theorem transversePair_other (δ f : Plane → FourSpace) (p q z : Plane) :
    transversePair δ f p q (0,z)=f (q+z) := by
  simp [transversePair,add_sub_cancel_left]

theorem contDiff_transversePair {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (p q : Plane) :
    ContDiff ℝ ∞ (transversePair δ f p q) :=
  ((hδ.comp (contDiff_const.add contDiff_fst)).add
    (hf.comp (contDiff_const.add contDiff_snd))).sub contDiff_const

theorem hasFDerivAt_transversePair {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (p q : Plane) :
    HasFDerivAt (transversePair δ f p q)
      ((fderiv ℝ δ p).coprod (fderiv ℝ f q)) (0 : FourSpace) := by
  have hfst := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x := (0 : FourSpace))
  have hsnd := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x := (0 : FourSpace))
  have hδp : HasFDerivAt δ (fderiv ℝ δ p) (p+(0 : FourSpace).1) := by
    simpa using (hδ.differentiable (by simp) p).hasFDerivAt
  have hfq : HasFDerivAt f (fderiv ℝ f q) (q+(0 : FourSpace).2) := by
    simpa using (hf.differentiable (by simp) q).hasFDerivAt
  convert ((hδp.comp (0 : FourSpace) (hfst.const_add p)).add
    (hfq.comp (0 : FourSpace) (hsnd.const_add q))).sub_const (δ p) using 1
  · rfl
  · ext z <;> simp

theorem coprod_injective_of_transverse (A B : Plane →L[ℝ] FourSpace)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (hAB : Disjoint (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap)) :
    Function.Injective (A.coprod B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change A z.1+B z.2=0 at hz
  have he : A z.1 = -B z.2 := eq_neg_of_add_eq_zero_left hz
  have hAz : A z.1=0 := Submodule.disjoint_def.mp hAB _ ⟨z.1,rfl⟩ ⟨-z.2,by simp [he]⟩
  have hBz : B z.2=0 := by simpa [hAz] using hz
  exact Prod.ext (hA (by simpa using hAz)) (hB (by simpa using hBz))

/-- The genuine two-sheet chart is obtained from transverse tangent spaces.
Both full sheet parametrizations are retained, rather than just their images. -/
theorem exists_transverse_pair_chart {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (p q : Plane)
    (hpq : f q=δ p) (hδp : Function.Injective (fderiv ℝ δ p))
    (hfq : Function.Injective (fderiv ℝ f q))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap)
      (LinearMap.range (fderiv ℝ f q).toLinearMap)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      (0 : FourSpace) ∈ D.source ∧ (D : FourSpace → FourSpace)=transversePair δ f p q ∧
      (∀ z : Plane,D (z,0)=δ (p+z)) ∧ (∀ z : Plane,D (0,z)=f (q+z)) := by
  let E := (LinearEquiv.ofInjectiveEndo ((fderiv ℝ δ p).coprod (fderiv ℝ f q)).toLinearMap
    (coprod_injective_of_transverse _ _ hδp hfq htrans)).toContinuousLinearEquiv
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (transversePair δ f p q) 0 :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      _ (contDiff_transversePair hδ hf p q).contMDiff.contMDiffOn isOpen_univ _ (mem_univ _) E
        (hasFDerivAt_transversePair hδ hf p q).hasMFDerivAt
  have hsingle : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (transversePair δ f p q) {0} := by
    rintro ⟨z,hz⟩
    have hz0 : z=0 := hz
    simpa only [hz0] using hloc
  obtain ⟨D,hD,hmap⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hsingle isCompact_singleton (singleton_nonempty _) (Set.injOn_singleton _ _)
  refine ⟨D,hD rfl,hmap,?_,?_⟩
  · intro z; rw [hmap,transversePair_surface _ _ _ _ hpq]
  · intro z; rw [hmap,transversePair_other]

/-- Realization of a clean shared boundary arc. Here `δ(i*u)=f(u)` is the
actual common parametrization, not an abstract matching chart. The first
coordinate in `δ` is transverse to the common edge. -/
def boundaryPair (δ f : Plane → FourSpace) (n : FourSpace) (p : FourSpace) : FourSpace :=
  δ p.1 + f (⟨p.1.im,p.2.re⟩ : Plane) - δ ((p.1.im : Plane)*Complex.I) + p.2.im • n

theorem boundaryPair_other (δ f : Plane → FourSpace) (n : FourSpace) (u v : ℝ) :
    boundaryPair δ f n (((u : Plane)*Complex.I),(v : Plane))=f (⟨u,v⟩ : Plane) := by
  simp [boundaryPair,add_sub_cancel_left]

theorem boundaryPair_surface (δ f : Plane → FourSpace) (n : FourSpace)
    (hshare : ∀ u : ℝ, f (u : Plane)=δ ((u : Plane)*Complex.I)) (z : Plane) :
    boundaryPair δ f n (z,0)=δ z := by
  have hh : (⟨z.im,0⟩ : Plane)=(z.im : Plane) := rfl
  simp only [boundaryPair,Complex.zero_re,Complex.zero_im,zero_smul,add_zero,hh]
  rw [hshare]
  exact add_sub_cancel_right _ _

private theorem complex_pack (u v : ℝ) :
    Complex.equivRealProdCLM.symm (u,v) = (⟨u,v⟩ : Plane) := by
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]

private def boundaryRead : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.imCLM.comp (.fst ℝ Plane Plane)).prod (Complex.reCLM.comp (.snd ℝ Plane Plane)))

private def imaginaryRead : FourSpace →L[ℝ] Plane :=
  (NormalSectionLocalIndices.complexMul Complex.I).comp
    (Complex.ofRealCLM.comp (Complex.imCLM.comp (.fst ℝ Plane Plane)))

def boundaryPairDerivative (A B : Plane →L[ℝ] FourSpace) (n : FourSpace) :
    FourSpace →L[ℝ] FourSpace :=
  A.comp (.fst ℝ Plane Plane)+B.comp boundaryRead-A.comp imaginaryRead+
    (Complex.imCLM.comp (.snd ℝ Plane Plane)).smulRight n

theorem contDiff_boundaryPair {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (n : FourSpace) :
    ContDiff ℝ ∞ (boundaryPair δ f n) :=
  by
  convert (((hδ.comp contDiff_fst).add (hf.comp boundaryRead.contDiff)).sub
    (hδ.comp imaginaryRead.contDiff)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul (contDiff_const (c := n))) using 1
  funext p
  apply Prod.ext <;> apply Complex.ext <;>
    simp [boundaryPair,boundaryRead,imaginaryRead,NormalSectionLocalIndices.complexMul,mul_comm,complex_pack]

theorem hasFDerivAt_boundaryPair {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f) (n : FourSpace) :
    HasFDerivAt (boundaryPair δ f n)
      (boundaryPairDerivative (fderiv ℝ δ 0) (fderiv ℝ f 0) n) 0 := by
  have hδ0 := (hδ.differentiable (by simp) 0).hasFDerivAt
  have hf0 := (hf.differentiable (by simp) 0).hasFDerivAt
  have hδp := hδ0.comp (0 : FourSpace) (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hfp := hf0.comp (0 : FourSpace) boundaryRead.hasFDerivAt
  have hδi0 : HasFDerivAt δ (fderiv ℝ δ 0) (imaginaryRead 0) := by
    simpa [imaginaryRead,NormalSectionLocalIndices.complexMul] using hδ0
  have hδi := hδi0.comp (0 : FourSpace) imaginaryRead.hasFDerivAt
  have hn := (Complex.imCLM.hasFDerivAt.comp (0 : FourSpace)
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt).smul_const n
  convert ((hδp.add hfp).sub hδi).add hn using 1
  · funext p
    apply Prod.ext <;> apply Complex.ext <;>
      simp [boundaryPair,boundaryRead,imaginaryRead,NormalSectionLocalIndices.complexMul,mul_comm,complex_pack]
  · rfl

theorem shared_boundary_derivative {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f)
    (hshare : ∀ᶠ u : ℝ in 𝓝 0, f (u : Plane)=δ ((u : Plane)*Complex.I)) :
    fderiv ℝ f 0 1 = fderiv ℝ δ 0 Complex.I := by
  have hr := Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))
  have hm : HasDerivAt (fun u : ℝ => (u : Plane)*Complex.I) Complex.I 0 := by
    simpa using hr.hasDerivAt.mul_const Complex.I
  have hδp : HasFDerivAt δ (fderiv ℝ δ 0) ((0 : Plane)*Complex.I) := by
    simpa using (hδ.differentiable (by simp) 0).hasFDerivAt
  have hd := hδp.comp_hasDerivAt 0 hm
  have hfp : HasFDerivAt f (fderiv ℝ f 0) (Complex.ofRealCLM 0) := by
    simpa using (hf.differentiable (by simp) 0).hasFDerivAt
  have hf' := hfp.comp_hasDerivAt 0 hr.hasDerivAt
  exact hf'.unique (hd.congr_of_eventuallyEq hshare)

theorem boundaryPairDerivative_injective (A B : Plane →L[ℝ] FourSpace)
    (hshare : B 1=A Complex.I)
    (hind : LinearIndependent ℝ (![A 1,A Complex.I,B Complex.I] : Fin 3 → FourSpace)) :
    Function.Injective (boundaryPairDerivative A B
      (volumeComplement ![A 1,A Complex.I,B Complex.I])) := by
  let u : Fin 3 → FourSpace := ![A 1,A Complex.I,B Complex.I]
  let n := volumeComplement u
  have hfour : LinearIndependent ℝ (![n,A 1,A Complex.I,B Complex.I] : Fin 4 → FourSpace) :=
    hind.finCons (volumeComplement_not_mem_span u hind)
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hformula : boundaryPairDerivative A B n p =
      p.1.re • A 1+p.1.im • A Complex.I+p.2.re • B Complex.I+p.2.im • n := by
    have hfirst : p.1=p.1.re • (1 : Plane)+p.1.im • Complex.I := by
      apply Complex.ext <;> simp
    have hread : (⟨p.1.im,p.2.re⟩ : Plane)=p.1.im • (1 : Plane)+p.2.re • Complex.I := by
      apply Complex.ext <;> simp
    have hraw : boundaryPairDerivative A B n p =
        A p.1+B (⟨p.1.im,p.2.re⟩ : Plane)-A ((p.1.im : Plane)*Complex.I)+p.2.im • n := by
      simp [boundaryPairDerivative,boundaryRead,imaginaryRead,NormalSectionLocalIndices.complexMul,mul_comm,complex_pack]
    rw [hraw]
    have hAeq : A p.1=p.1.re • A 1+p.1.im • A Complex.I := by
      conv_lhs => rw [hfirst,map_add,map_smul,map_smul]
    have hBeq : B (⟨p.1.im,p.2.re⟩ : Plane)=p.1.im • B 1+p.2.re • B Complex.I := by
      rw [hread,map_add,map_smul,map_smul]
    rw [hAeq,hBeq,hshare]
    have hi : (p.1.im : Plane)*Complex.I=p.1.im • Complex.I := by simp [Complex.real_smul]
    rw [hi,map_smul]
    module
  have hc := Fintype.linearIndependent_iff.mp hfour
    (![p.2.im,p.1.re,p.1.im,p.2.re] : Fin 4 → ℝ) (by
      simpa [Fin.sum_univ_succ,add_assoc,add_left_comm,add_comm,u,n] using hformula.symm.trans hp)
  exact Prod.ext (Complex.ext (hc 1) (hc 2)) (Complex.ext (hc 3) (hc 0))

/-- A genuine simultaneous chart at the boundary endpoint, with exact full
surface formulas. Only actual clean-intersection derivatives and the actual
common boundary parametrization are assumed. -/
theorem exists_boundary_pair_chart {δ f : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hf : ContDiff ℝ ∞ f)
    (hshare : ∀ u : ℝ, f (u : Plane)=δ ((u : Plane)*Complex.I))
    (hclean : LinearIndependent ℝ
      (![fderiv ℝ δ 0 1,fderiv ℝ δ 0 Complex.I,fderiv ℝ f 0 Complex.I] : Fin 3 → FourSpace)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      (0 : FourSpace) ∈ D.source ∧
      (∀ z : Plane,D (z,0)=δ z) ∧
      (∀ u v : ℝ,D (((u : Plane)*Complex.I),(v : Plane))=f (⟨u,v⟩ : Plane)) := by
  let n := volumeComplement ![fderiv ℝ δ 0 1,fderiv ℝ δ 0 Complex.I,fderiv ℝ f 0 Complex.I]
  let L := boundaryPairDerivative (fderiv ℝ δ 0) (fderiv ℝ f 0) n
  have hLi : Function.Injective L := boundaryPairDerivative_injective _ _
    (shared_boundary_derivative hδ hf (Filter.Eventually.of_forall hshare)) hclean
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hLi).toContinuousLinearEquiv
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (boundaryPair δ f n) 0 :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      _ (contDiff_boundaryPair hδ hf n).contMDiff.contMDiffOn isOpen_univ _ (mem_univ _) E
        (hasFDerivAt_boundaryPair hδ hf n).hasMFDerivAt
  have hsingle : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (boundaryPair δ f n) {0} := by
    rintro ⟨z,hz⟩
    have hz0 : z=0 := hz
    simpa only [hz0] using hloc
  obtain ⟨D,hD,hmap⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hsingle isCompact_singleton (singleton_nonempty _) (Set.injOn_singleton _ _)
  refine ⟨D,hD rfl,?_,?_⟩
  · intro z; rw [hmap,boundaryPair_surface _ _ _ hshare]
  · intro u v; rw [hmap,boundaryPair_other]

end Poincare4D.CleanArcRealization
