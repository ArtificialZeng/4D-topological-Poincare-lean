import LocalWhitneyCorner

/-! The two paired corner signs determine one coherent boundary normal gauge.
The real parameter of the stationary source is reversed at the left corner,
which is essential: opposite surface intersection signs give equal normal
quotient signs after this real-parameter reversal. No interior framing is
asserted or supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def intersectionDet (B C : Plane →L[ℝ] FourSpace) : ℝ :=
  fourBasis.det ![B 1,B Complex.I,C 1,C Complex.I]

theorem corner_volume_eq (A B C : Plane →L[ℝ] FourSpace) (e : ℝ)
    (hreal : A 1=B 1) (himag : A Complex.I=e • C 1) :
    volumeCovector ![A 1,A Complex.I,B Complex.I] (C Complex.I)=e*intersectionDet B C := by
  rw [volumeCovector_apply,hreal,himag]
  change fourBasis.det ![C Complex.I,B 1,e • C 1,B Complex.I]=e*intersectionDet B C
  let v : Fin 4 → FourSpace := ![C Complex.I,B 1,C 1,B Complex.I]
  have he : (![C Complex.I,B 1,e • C 1,B Complex.I] : Fin 4 → FourSpace)=
      fun i => (![1,1,e,1] : Fin 4 → ℝ) i • v i := by
    funext i
    fin_cases i <;> simp [v]
  rw [he,AlternatingMap.map_smul_univ]
  have hprod : (∏ i : Fin 4,(![1,1,e,1] : Fin 4 → ℝ) i)=e := by
    simp [Fin.prod_univ_succ]
  rw [hprod,smul_eq_mul]
  congr 1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 3
  have hσ : Equiv.Perm.sign σ=1 := by
    simp [σ,Equiv.Perm.sign_mul]
  have hperm := fourBasis.det.map_perm (![B 1,B Complex.I,C 1,C Complex.I] : Fin 4 → FourSpace) σ
  have hv : (![B 1,B Complex.I,C 1,C Complex.I] : Fin 4 → FourSpace) ∘ σ=v := by
    funext i
    fin_cases i <;> simp [σ,v,Equiv.swap_apply_def]
  rw [hv,hσ,one_smul] at hperm
  exact hperm

/-- Paired opposite intersection signs, and the actual reversal of the
stationary arc's real parameter at the left end, give one sign choice for
both normal columns. The same scalar is used at both corners. -/
theorem exists_common_corner_gauge
    (Am Bm Cm Ap Bp Cp : Plane →L[ℝ] FourSpace)
    (hrealm : Am 1=Bm 1) (himagm : Am Complex.I=(-1 : ℝ) • Cm 1)
    (hrealp : Ap 1=Bp 1) (himagp : Ap Complex.I=Cp 1)
    (hopposite : intersectionDet Bm Cm * intersectionDet Bp Cp < 0) :
    ∃ σ : ℝ,(σ=1 ∨ σ=-1) ∧
      0<volumeCovector ![Am 1,Am Complex.I,Bm Complex.I] (σ • Cm Complex.I) ∧
      0<volumeCovector ![Ap 1,Ap Complex.I,Bp Complex.I] (σ • Cp Complex.I) := by
  have hminus := corner_volume_eq Am Bm Cm (-1) hrealm himagm
  have hplus := corner_volume_eq Ap Bp Cp 1 hrealp (by simpa using himagp)
  by_cases hp : 0 < intersectionDet Bp Cp
  · have hm : intersectionDet Bm Cm < 0 := by nlinarith
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simpa [map_smul,hminus] using neg_pos.mpr hm
    · simpa [map_smul,hplus] using hp
  · have hp' : intersectionDet Bp Cp < 0 := by
      have hne : intersectionDet Bp Cp≠0 := by
        intro he
        rw [he,mul_zero] at hopposite
        exact (lt_irrefl 0) hopposite
      exact lt_of_le_of_ne (le_of_not_gt hp) hne
    have hm : 0 < intersectionDet Bm Cm := by nlinarith
    refine ⟨-1,Or.inr rfl,?_,?_⟩
    · simpa [map_smul,hminus] using hm
    · simpa [map_smul,hplus] using neg_pos.mpr hp'

/-- Convex interpolation in this actual determinant-positive half-space
cannot make the fourth boundary direction singular. This is the branch used
for a relative corner cutoff, not an averaging of arbitrary chart maps. -/
theorem positive_corner_interpolation (u : Fin 3 → FourSpace)
    (hu : LinearIndependent ℝ u) (v : FourSpace)
    (hv : 0<volumeCovector u v) (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) :
    0<volumeCovector u ((1-s) • volumeComplement u+s • v) := by
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hn := volumeCovector_complement_pos u hu
  by_cases he : s=1
  · simp [he,hv]
  · have hlt : s<1 := lt_of_le_of_ne hs.2 he
    have hn' : 0<1-s := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hn' hn) (mul_nonneg hs.1 hv.le)

/-- Any determinant-positive fourth column gives a genuine invertible
boundary derivative; this is the explicit linear mechanism for patching. -/
theorem movingDerivative_injective_of_positive
    (A B : Plane →L[ℝ] FourSpace) (n : FourSpace)
    (hind : LinearIndependent ℝ (![A 1,A Complex.I,B Complex.I] : Fin 3 → FourSpace))
    (hn : 0<volumeCovector ![A 1,A Complex.I,B Complex.I] n) :
    Function.Injective (movingBoundaryDerivative A B n) := by
  let u : Fin 3 → FourSpace := ![A 1,A Complex.I,B Complex.I]
  have hnot : n∉Submodule.span ℝ (range u) := by
    intro hm
    have hz : volumeCovector u n=0 := by
      apply Submodule.span_induction (p := fun v _ => volumeCovector u v=0) _ _ _ _ hm
      · rintro v ⟨i,rfl⟩;exact volumeCovector_column u i
      · simp
      · intro x y _ _ hx hy;simp [hx,hy]
      · intro c x _ hx;simp [hx]
    exact (ne_of_gt hn) hz
  have hfour : LinearIndependent ℝ (![n,A 1,A Complex.I,B Complex.I] : Fin 4 → FourSpace) :=
    hind.finCons hnot
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hf := movingBoundaryDerivative_formula A B n p
  have hc := Fintype.linearIndependent_iff.mp hfour
    (![p.2.im,p.1.re,p.1.im,p.2.re] : Fin 4 → ℝ) (by
      simpa [Fin.sum_univ_succ,add_assoc,add_left_comm,add_comm] using hf.symm.trans hp)
  exact Prod.ext (Complex.ext (hc 1) (hc 2)) (Complex.ext (hc 3) (hc 0))

/-- The actual moving-boundary and three-sheet corner derivatives can
be interpolated only after their common positive normal quotient is proved. -/
theorem convex_corner_derivatives_injective
    (A B C : Plane →L[ℝ] FourSpace)
    (hind : LinearIndependent ℝ (![A 1,A Complex.I,B Complex.I] : Fin 3 → FourSpace))
    (hp : 0<volumeCovector ![A 1,A Complex.I,B Complex.I] (C Complex.I))
    (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) :
    Function.Injective ((1-s) • movingBoundaryDerivative A B
      (volumeComplement ![A 1,A Complex.I,B Complex.I])+s • cornerDerivative A B C) := by
  have he : (1-s) • movingBoundaryDerivative A B
      (volumeComplement ![A 1,A Complex.I,B Complex.I])+s • cornerDerivative A B C=
      movingBoundaryDerivative A B
        ((1-s) • volumeComplement ![A 1,A Complex.I,B Complex.I]+s • C Complex.I) := by
    apply ContinuousLinearMap.ext
    intro p
    change (1-s) • movingBoundaryDerivative A B
        (volumeComplement ![A 1,A Complex.I,B Complex.I]) p+s • cornerDerivative A B C p=
      movingBoundaryDerivative A B
        ((1-s) • volumeComplement ![A 1,A Complex.I,B Complex.I]+s • C Complex.I) p
    rw [movingBoundaryDerivative_formula,cornerDerivative_formula,movingBoundaryDerivative_formula]
    have hA : A p.1=p.1.re • A 1+p.1.im • A Complex.I := by
      have hh : p.1=p.1.re • (1 : Plane)+p.1.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hh,map_add,map_smul,map_smul]
    rw [hA]
    module
  rw [he]
  exact movingDerivative_injective_of_positive A B _ hind (positive_corner_interpolation _ hind _ hp s hs)

end Poincare4D.WhitneyBoundaryRealization
