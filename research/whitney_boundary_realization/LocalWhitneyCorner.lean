import MovingBoundaryChart

/-! Construct the actual three-sheet corner map from the parametrizations
of the disk, moving surface, and stationary surface. Their true transverse
differentials construct its local inverse. In particular the corner normal
form is an output, and no framing over the disk interior is required. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

private def rePair : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (.fst ℝ Plane Plane)).prod (Complex.reCLM.comp (.snd ℝ Plane Plane)))
private def imPair : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.imCLM.comp (.fst ℝ Plane Plane)).prod (Complex.imCLM.comp (.snd ℝ Plane Plane)))
private def realBase : FourSpace →L[ℝ] Plane :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (.fst ℝ Plane Plane))
private def imagBase : FourSpace →L[ℝ] Plane :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp (.fst ℝ Plane Plane))
private theorem rePair_formula (p : FourSpace) : rePair p=(⟨p.1.re,p.2.re⟩ : Plane) := by
  apply Complex.ext <;> simp [rePair,Complex.equivRealProdCLM_symm_apply]
private theorem imPair_formula (p : FourSpace) : imPair p=(⟨p.1.im,p.2.im⟩ : Plane) := by
  apply Complex.ext <;> simp [imPair,Complex.equivRealProdCLM_symm_apply]

/-- Inclusion-exclusion retains each entire original surface on its
actual shared edge, not only its tangent plane. -/
def cornerMap (δ χ S : Plane → FourSpace) (p : FourSpace) : FourSpace :=
  δ p.1+χ (⟨p.1.re,p.2.re⟩ : Plane)-χ (p.1.re : Plane)+
    S (⟨p.1.im,p.2.im⟩ : Plane)-S (p.1.im : Plane)

@[simp] theorem cornerMap_zero (δ χ S : Plane → FourSpace) (z : Plane) :
    cornerMap δ χ S (z,0)=δ z := by
  have hr : (⟨z.re,0⟩ : Plane)=(z.re : Plane) := rfl
  have hi : (⟨z.im,0⟩ : Plane)=(z.im : Plane) := rfl
  simp [cornerMap,hr,hi]

theorem cornerMap_moving (δ χ S : Plane → FourSpace) (t u : ℝ)
    (hshare : χ (t : Plane)=δ (t : Plane)) :
    cornerMap δ χ S ((t : Plane),(u : Plane))=χ (⟨t,u⟩ : Plane) := by
  simp only [cornerMap,Complex.ofReal_re,Complex.ofReal_im]
  rw [hshare]
  module

theorem cornerMap_stationary (δ χ S : Plane → FourSpace) (z : Plane) (v : ℝ)
    (hshare : S (z.im : Plane)=δ z) :
    cornerMap δ χ S (z,(v : Plane)*Complex.I)=S (⟨z.im,v⟩ : Plane) := by
  have hr : (⟨z.re,0⟩ : Plane)=(z.re : Plane) := rfl
  simp only [cornerMap,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,mul_zero,sub_self,Complex.mul_im,mul_one,add_zero,hr]
  rw [← hshare]
  module

theorem contDiff_cornerMap {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (cornerMap δ χ S) := by
  have hh := ((((hδ.comp contDiff_fst).add (hχ.comp rePair.contDiff)).sub
    (hχ.comp realBase.contDiff)).add (hS.comp imPair.contDiff)).sub
      (hS.comp imagBase.contDiff)
  convert hh using 1
  apply funext
  intro p
  change cornerMap δ χ S p=δ p.1+χ (rePair p)-χ (realBase p)+S (imPair p)-S (imagBase p)
  rw [rePair_formula,imPair_formula]
  rfl

def cornerDerivative (A B C : Plane →L[ℝ] FourSpace) : FourSpace →L[ℝ] FourSpace :=
  A.comp (.fst ℝ Plane Plane)+B.comp rePair-B.comp realBase+C.comp imPair-C.comp imagBase

theorem cornerDerivative_formula (A B C : Plane →L[ℝ] FourSpace) (p : FourSpace) :
    cornerDerivative A B C p=A p.1+p.2.re • B Complex.I+p.2.im • C Complex.I := by
  have hR : (⟨p.1.re,p.2.re⟩ : Plane)=(p.1.re : Plane)+p.2.re • Complex.I := by
    apply Complex.ext <;> simp
  have hI : (⟨p.1.im,p.2.im⟩ : Plane)=(p.1.im : Plane)+p.2.im • Complex.I := by
    apply Complex.ext <;> simp
  change A p.1+B (rePair p)-B (realBase p)+C (imPair p)-C (imagBase p)=_
  rw [rePair_formula,imPair_formula]
  change A p.1+B (⟨p.1.re,p.2.re⟩ : Plane)-B (p.1.re : Plane)+
    C (⟨p.1.im,p.2.im⟩ : Plane)-C (p.1.im : Plane)=_
  rw [hR,hI,map_add,map_add,map_smul,map_smul]
  module

theorem hasFDerivAt_cornerMap {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S) (e : ℝ) :
    HasFDerivAt (cornerMap δ χ S)
      (cornerDerivative (fderiv ℝ δ (e : Plane)) (fderiv ℝ χ (e : Plane))
        (fderiv ℝ S 0)) (boundaryAxis e) := by
  have hδp := (hδ.differentiable (by simp) (e : Plane)).hasFDerivAt.comp
    (boundaryAxis e) (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hχp : HasFDerivAt χ (fderiv ℝ χ (e : Plane)) (rePair (boundaryAxis e)) := by
    change HasFDerivAt χ (fderiv ℝ χ (e : Plane)) (e : Plane)
    exact (hχ.differentiable (by simp) (e : Plane)).hasFDerivAt
  have hχr : HasFDerivAt χ (fderiv ℝ χ (e : Plane)) (realBase (boundaryAxis e)) := by
    change HasFDerivAt χ (fderiv ℝ χ (e : Plane)) (e : Plane)
    exact (hχ.differentiable (by simp) (e : Plane)).hasFDerivAt
  have hSp : HasFDerivAt S (fderiv ℝ S 0) (imPair (boundaryAxis e)) := by
    change HasFDerivAt S (fderiv ℝ S 0) (0 : Plane)
    exact (hS.differentiable (by simp) 0).hasFDerivAt
  have hSr : HasFDerivAt S (fderiv ℝ S 0) (imagBase (boundaryAxis e)) := by
    change HasFDerivAt S (fderiv ℝ S 0) (0 : Plane)
    exact (hS.differentiable (by simp) 0).hasFDerivAt
  convert ((((hδp.add (hχp.comp (boundaryAxis e) rePair.hasFDerivAt)).sub
    (hχr.comp (boundaryAxis e) realBase.hasFDerivAt)).add
      (hSp.comp (boundaryAxis e) imPair.hasFDerivAt)).sub
        (hSr.comp (boundaryAxis e) imagBase.hasFDerivAt)) using 1
  · apply funext
    intro p
    change cornerMap δ χ S p=δ p.1+χ (rePair p)-χ (realBase p)+S (imPair p)-S (imagBase p)
    rw [rePair_formula,imPair_formula]
    rfl
  · rfl

/-- Actual transverse moving and stationary tangent planes, with the two
actual shared edge tangent equalities, force the full corner derivative
invertible. No simultaneous chart is assumed. -/
theorem cornerDerivative_injective (A B C : Plane →L[ℝ] FourSpace)
    (hB : Function.Injective B) (hC : Function.Injective C)
    (hBC : Disjoint (LinearMap.range B.toLinearMap) (LinearMap.range C.toLinearMap))
    (hreal : B 1=A 1) (himag : C 1=A Complex.I) :
    Function.Injective (cornerDerivative A B C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  let u : Plane := ⟨p.1.re,p.2.re⟩
  let v : Plane := ⟨p.1.im,p.2.im⟩
  have hA : A p.1=p.1.re • B 1+p.1.im • C 1 := by
    have hh : p.1=p.1.re • (1 : Plane)+p.1.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hh,map_add,map_smul,map_smul,← hreal,← himag]
  have hBuv : B u+C v=cornerDerivative A B C p := by
    have hu : u=p.1.re • (1 : Plane)+p.2.re • Complex.I := by
      apply Complex.ext <;> simp [u]
    have hv : v=p.1.im • (1 : Plane)+p.2.im • Complex.I := by
      apply Complex.ext <;> simp [v]
    rw [hu,hv,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
      cornerDerivative_formula,hA]
    module
  have hpair : (u,v)=(0,0) := (coprod_injective_of_transverse B C hB hC hBC)
    (by change B u+C v=(B.coprod C) (0,0);simpa using hBuv.trans hp)
  have hu0 := congrArg (fun q : Plane × Plane => q.1) hpair
  have hv0 := congrArg (fun q : Plane × Plane => q.2) hpair
  have hr₁ : p.1.re=0 := by simpa [u] using congrArg Complex.re hu0
  have hi₁ : p.1.im=0 := by simpa [v] using congrArg Complex.re hv0
  have hr₂ : p.2.re=0 := by simpa [u] using congrArg Complex.im hu0
  have hi₂ : p.2.im=0 := by simpa [v] using congrArg Complex.im hv0
  exact Prod.ext (Complex.ext hr₁ hi₁) (Complex.ext hr₂ hi₂)

/-- A true ambient corner chart preserving all three actual sheets is
constructed from their parametrizations and transverse differentials. -/
theorem exists_corner_chart {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S) (e : ℝ)
    (hχreg : Function.Injective (fderiv ℝ χ (e : Plane)))
    (hSreg : Function.Injective (fderiv ℝ S 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ χ (e : Plane)).toLinearMap)
      (LinearMap.range (fderiv ℝ S 0).toLinearMap))
    (hreal : fderiv ℝ χ (e : Plane) 1=fderiv ℝ δ (e : Plane) 1)
    (himag : fderiv ℝ S 0 1=fderiv ℝ δ (e : Plane) Complex.I) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      boundaryAxis e∈D.source ∧ (D : FourSpace → FourSpace)=cornerMap δ χ S ∧
      (∀ z : Plane,D (z,0)=δ z) ∧
      (∀ t u : ℝ,χ (t : Plane)=δ (t : Plane) →
        D ((t : Plane),(u : Plane))=χ (⟨t,u⟩ : Plane)) ∧
      (∀ z : Plane,∀ v : ℝ,S (z.im : Plane)=δ z →
        D (z,(v : Plane)*Complex.I)=S (⟨z.im,v⟩ : Plane)) := by
  let A := cornerDerivative (fderiv ℝ δ (e : Plane)) (fderiv ℝ χ (e : Plane)) (fderiv ℝ S 0)
  have hAi : Function.Injective A := cornerDerivative_injective _ _ _ hχreg hSreg htrans hreal himag
  let E := (LinearEquiv.ofInjectiveEndo A.toLinearMap hAi).toContinuousLinearEquiv
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (cornerMap δ χ S) (boundaryAxis e) :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      (cornerMap δ χ S) (contDiff_cornerMap hδ hχ hS).contMDiff.contMDiffOn
      isOpen_univ (boundaryAxis e) (mem_univ _) E (hasFDerivAt_cornerMap hδ hχ hS e).hasMFDerivAt
  have hsingle : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (cornerMap δ χ S) {boundaryAxis e} := by
    rintro ⟨p,hp⟩
    have heq : p=boundaryAxis e := hp
    exact heq.symm ▸ hloc
  obtain ⟨D,hp,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hsingle isCompact_singleton (singleton_nonempty _) (Set.injOn_singleton _ _)
  refine ⟨D,hp rfl,hD,?_,?_,?_⟩
  · intro z;rw [hD];exact cornerMap_zero δ χ S z
  · intro t u ht;rw [hD];exact cornerMap_moving δ χ S t u ht
  · intro z v hz;rw [hD];exact cornerMap_stationary δ χ S z v hz

end Poincare4D.WhitneyBoundaryRealization
