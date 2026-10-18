import EndpointPairCharts

/-! A genuine full moving-boundary chart for a weak Whitney disk. The
fourth direction is constructed from the actual three clean tangent columns.
The chart preserves both the actual disk and the entire moving source sheet;
no chart, collar, or interior framing is supplied as input. The stationary
boundary side and the two corner compatibilities are separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def boundaryAxis (t : ℝ) : FourSpace := ((t : Plane),0)

private def sheetRead : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (.fst ℝ Plane Plane)).prod (Complex.reCLM.comp (.snd ℝ Plane Plane)))

private def baseRealRead : FourSpace →L[ℝ] Plane :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (.fst ℝ Plane Plane))

private theorem sheetRead_formula (p : FourSpace) : sheetRead p=(⟨p.1.re,p.2.re⟩ : Plane) := by
  apply Complex.ext <;> simp [sheetRead,Complex.equivRealProdCLM_symm_apply]

def boundaryColumns (δ χ : Plane → FourSpace) (t : ℝ) : Fin 3 → FourSpace :=
  ![fderiv ℝ δ (t : Plane) 1,fderiv ℝ δ (t : Plane) Complex.I,
    fderiv ℝ χ (t : Plane) Complex.I]

def fourthDirection (δ χ : Plane → FourSpace) (t : ℝ) : FourSpace :=
  volumeComplement (boundaryColumns δ χ t)

/-- Entire actual parametrizations enter the formula, rather than tangent
planes alone. In particular no affine replacement of the moving sheet occurs. -/
def movingBoundaryMap (δ χ : Plane → FourSpace) (p : FourSpace) : FourSpace :=
  δ p.1+χ (⟨p.1.re,p.2.re⟩ : Plane)-χ (p.1.re : Plane)+
    p.2.im • fourthDirection δ χ p.1.re

@[simp] theorem movingBoundaryMap_zero (δ χ : Plane → FourSpace) (z : Plane) :
    movingBoundaryMap δ χ (z,0)=δ z := by
  have hh : (⟨z.re,0⟩ : Plane)=(z.re : Plane) := rfl
  simp [movingBoundaryMap,hh]

theorem movingBoundaryMap_sheet (δ χ : Plane → FourSpace) (t u : ℝ)
    (hshared : χ (t : Plane)=δ (t : Plane)) :
    movingBoundaryMap δ χ ((t : Plane),(u : Plane))=χ (⟨t,u⟩ : Plane) := by
  simp only [movingBoundaryMap,Complex.ofReal_re,Complex.ofReal_im,zero_smul,add_zero]
  rw [hshared]
  exact add_sub_cancel_left _ _

theorem contDiff_fourthDirection {δ χ : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fourthDirection δ χ) := by
  apply contDiff_volumeComplement
  intro i
  fin_cases i
  · exact ((hδ.fderiv_right (by simp)).comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const
  · exact ((hδ.fderiv_right (by simp)).comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const
  · exact ((hχ.fderiv_right (by simp)).comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const

theorem contDiff_movingBoundaryMap {δ χ : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (movingBoundaryMap δ χ) := by
  have hh := (((hδ.comp contDiff_fst).add (hχ.comp sheetRead.contDiff)).sub
    (hχ.comp baseRealRead.contDiff)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul
        ((contDiff_fourthDirection hδ hχ).comp (Complex.reCLM.contDiff.comp contDiff_fst)))
  convert hh using 1
  apply funext
  intro p
  change movingBoundaryMap δ χ p=δ p.1+χ (sheetRead p)-χ (baseRealRead p)+
    p.2.im • fourthDirection δ χ p.1.re
  rw [sheetRead_formula]
  rfl

def movingBoundaryDerivative (A B : Plane →L[ℝ] FourSpace) (n : FourSpace) :
    FourSpace →L[ℝ] FourSpace :=
  A.comp (.fst ℝ Plane Plane)+B.comp sheetRead-B.comp baseRealRead+
    (Complex.imCLM.comp (.snd ℝ Plane Plane)).smulRight n

theorem movingBoundaryDerivative_formula (A B : Plane →L[ℝ] FourSpace)
    (n : FourSpace) (p : FourSpace) :
    movingBoundaryDerivative A B n p=
      p.1.re • A 1+p.1.im • A Complex.I+p.2.re • B Complex.I+p.2.im • n := by
  have hz : p.1=p.1.re • (1 : Plane)+p.1.im • Complex.I := by
    apply Complex.ext <;> simp
  have hread : (⟨p.1.re,p.2.re⟩ : Plane)=p.1.re • (1 : Plane)+p.2.re • Complex.I := by
    apply Complex.ext <;> simp
  have hreal : (p.1.re : Plane)=p.1.re • (1 : Plane) := by simp
  change A p.1+B (sheetRead p)-B (baseRealRead p)+p.2.im • n=_
  rw [sheetRead_formula]
  change A p.1+B (⟨p.1.re,p.2.re⟩ : Plane)-B (p.1.re : Plane)+p.2.im • n=_
  have hA : A p.1=p.1.re • A 1+p.1.im • A Complex.I := by
    conv_lhs => rw [hz,map_add,map_smul,map_smul]
  have hB : B (⟨p.1.re,p.2.re⟩ : Plane)=p.1.re • B 1+p.2.re • B Complex.I := by
    rw [hread,map_add,map_smul,map_smul]
  rw [hA,hB,hreal,map_smul]
  module

theorem hasFDerivAt_movingBoundaryMap {δ χ : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    HasFDerivAt (movingBoundaryMap δ χ)
      (movingBoundaryDerivative (fderiv ℝ δ (t : Plane)) (fderiv ℝ χ (t : Plane))
        (fourthDirection δ χ t)) (boundaryAxis t) := by
  have hfst := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x := boundaryAxis t)
  have hsnd := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x := boundaryAxis t)
  have hδp : HasFDerivAt δ (fderiv ℝ δ (t : Plane)) (boundaryAxis t).1 :=
    (hδ.differentiable (by simp) (t : Plane)).hasFDerivAt
  have hχp : HasFDerivAt χ (fderiv ℝ χ (t : Plane)) (sheetRead (boundaryAxis t)) := by
    change HasFDerivAt χ (fderiv ℝ χ (t : Plane)) (t : Plane)
    exact (hχ.differentiable (by simp) (t : Plane)).hasFDerivAt
  have hχr : HasFDerivAt χ (fderiv ℝ χ (t : Plane)) (baseRealRead (boundaryAxis t)) := by
    change HasFDerivAt χ (fderiv ℝ χ (t : Plane)) (t : Plane)
    exact (hχ.differentiable (by simp) (t : Plane)).hasFDerivAt
  have hn := ((contDiff_fourthDirection hδ hχ).differentiable (by simp) t).hasFDerivAt.comp
    (boundaryAxis t) (Complex.reCLM.hasFDerivAt.comp (boundaryAxis t) hfst)
  have him := Complex.imCLM.hasFDerivAt.comp (boundaryAxis t) hsnd
  convert (((hδp.comp (boundaryAxis t) hfst).add (hχp.comp (boundaryAxis t) sheetRead.hasFDerivAt)).sub
    (hχr.comp (boundaryAxis t) baseRealRead.hasFDerivAt)).add (him.smul hn) using 1
  · apply funext
    intro p
    change movingBoundaryMap δ χ p=δ p.1+χ (sheetRead p)-χ (baseRealRead p)+
      p.2.im • fourthDirection δ χ p.1.re
    rw [sheetRead_formula]
    rfl
  · ext p <;> simp [movingBoundaryDerivative,boundaryAxis]

theorem movingBoundaryDerivative_injective (A B : Plane →L[ℝ] FourSpace)
    (hind : LinearIndependent ℝ (![A 1,A Complex.I,B Complex.I] : Fin 3 → FourSpace)) :
    Function.Injective (movingBoundaryDerivative A B
      (volumeComplement ![A 1,A Complex.I,B Complex.I])) := by
  let u : Fin 3 → FourSpace := ![A 1,A Complex.I,B Complex.I]
  let n := volumeComplement u
  have hfour : LinearIndependent ℝ (![n,A 1,A Complex.I,B Complex.I] : Fin 4 → FourSpace) :=
    hind.finCons (volumeComplement_not_mem_span u hind)
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hf := movingBoundaryDerivative_formula A B n p
  have hc := Fintype.linearIndependent_iff.mp hfour
    (![p.2.im,p.1.re,p.1.im,p.2.re] : Fin 4 → ℝ) (by
      simpa [Fin.sum_univ_succ,add_assoc,add_left_comm,add_comm,u,n] using hf.symm.trans hp)
  exact Prod.ext (Complex.ext (hc 1) (hc 2)) (Complex.ext (hc 3) (hc 0))

/-- Actual clean boundary tangent data and embeddedness of the original
shared arc construct the whole compact-arc chart. The entire disk formula
and the moving sheet's original parameters are retained by its actual map. -/
theorem exists_moving_boundary_chart {δ χ : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ)
    (hinj : InjOn (fun t : ℝ => δ (t : Plane)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → FourSpace)=movingBoundaryMap δ χ ∧
      (∀ z : Plane,D (z,0)=δ z) ∧
      (∀ t u : ℝ,χ (t : Plane)=δ (t : Plane) →
        D ((t : Plane),(u : Plane))=χ (⟨t,u⟩ : Plane)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) := by
  let F := movingBoundaryMap δ χ
  have hF := contDiff_movingBoundaryMap hδ hχ
  have hloc (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) :
      IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (boundaryAxis t) := by
    let A := movingBoundaryDerivative (fderiv ℝ δ (t : Plane)) (fderiv ℝ χ (t : Plane))
      (fourthDirection δ χ t)
    have hAi : Function.Injective A := movingBoundaryDerivative_injective _ _ (hclean t ht)
    let E := (LinearEquiv.ofInjectiveEndo A.toLinearMap hAi).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      F hF.contMDiff.contMDiffOn isOpen_univ (boundaryAxis t) (mem_univ _) E
      (hasFDerivAt_movingBoundaryMap hδ hχ t).hasMFDerivAt
  let K : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hne : K.Nonempty := ⟨boundaryAxis 0,0,by norm_num,rfl⟩
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hloc t ht
  have hKi : InjOn F K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    have hh : δ (t : Plane)=δ (s : Plane) := by simpa [F,boundaryAxis] using he
    exact congrArg boundaryAxis (hinj ht hs hh)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal hK hne hKi
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,hD,?_,?_,?_⟩
  · intro z;rw [hD];exact movingBoundaryMap_zero δ χ z
  · intro t u hshare;rw [hD];exact movingBoundaryMap_sheet δ χ t u hshare
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (boundaryAxis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [boundaryAxis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw

end Poincare4D.WhitneyBoundaryRealization
