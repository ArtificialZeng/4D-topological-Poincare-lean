import StationaryBoundaryChart

/-! The stationary and moving bands use the same genuine corner orientation.
The quarter turn of the normal coordinates and the two rotations of the
rational circle coordinates are included in the determinant calculation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Opposite actual intersection signs select one stationary normal sign,
using the true left/right tangent directions of the upper semicircle. -/
theorem exists_circle_corner_gauge
    (Am Bm Cm Ap Bp Cp : Plane →L[ℝ] FourSpace)
    (hrealm : Am 1=Bm 1) (himagm : Am Complex.I=Cm 1)
    (hrealp : Ap 1=Bp 1) (himagp : Ap Complex.I=(-1 : ℝ) • Cp 1)
    (hopposite : intersectionDet Bm Cm * intersectionDet Bp Cp < 0) :
    ∃ σ : ℝ,(σ=1 ∨ σ=-1) ∧
      0 < volumeCovector ![Am 1,Am Complex.I,Bm Complex.I] (σ • Cm Complex.I) ∧
      0 < volumeCovector ![Ap 1,Ap Complex.I,Bp Complex.I] (σ • Cp Complex.I) := by
  have hm := corner_volume_eq Am Bm Cm 1 hrealm (by simpa using himagm)
  have hp := corner_volume_eq Ap Bp Cp (-1) hrealp himagp
  by_cases h : 0 < intersectionDet Bm Cm
  · have h' : intersectionDet Bp Cp<0 := by nlinarith
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simpa [map_smul,hm] using h
    · simpa [map_smul,hp] using neg_pos.mpr h'
  · have h' : intersectionDet Bm Cm<0 := by
      have hn : intersectionDet Bm Cm≠0 := by
        intro he;rw [he,zero_mul] at hopposite;exact (lt_irrefl 0) hopposite
      exact lt_of_le_of_ne (le_of_not_gt h) hn
    have h'' : 0 < intersectionDet Bp Cp := by nlinarith
    refine ⟨-1,Or.inr rfl,?_,?_⟩
    · simpa [map_smul,hm] using neg_pos.mpr h'
    · simpa [map_smul,hp] using h''

/-- The two actual circle-coordinate endpoint rotations have positive
real determinant. With the normal quarter turn, their missing stationary
column belongs to the negative half-space determined by the other three. -/
theorem rotated_corner_volume
    (A A' B C : Plane →L[ℝ] FourSpace) (e : ℝ) (he : e^2=1)
    (hreal : A' 1=e • A Complex.I) (himag : A' Complex.I=(-e) • A 1) :
    volumeCovector ![A' 1,A' Complex.I,C Complex.I] (B Complex.I)=
      -volumeCovector ![A 1,A Complex.I,B Complex.I] (C Complex.I) := by
  rw [volumeCovector_apply,volumeCovector_apply,hreal,himag]
  change fourBasis.det ![B Complex.I,e • A Complex.I,(-e) • A 1,C Complex.I]=
    -fourBasis.det ![C Complex.I,A 1,A Complex.I,B Complex.I]
  let v : Fin 4 → FourSpace := ![B Complex.I,A Complex.I,A 1,C Complex.I]
  have hv : (![B Complex.I,e • A Complex.I,(-e) • A 1,C Complex.I] : Fin 4 → FourSpace)=
      fun i => (![1,e,-e,1] : Fin 4 → ℝ) i • v i := by
    funext i;fin_cases i <;> simp [v]
  rw [hv,AlternatingMap.map_smul_univ]
  have hprod : (∏ i : Fin 4,(![1,e,-e,1] : Fin 4 → ℝ) i)=-1 := by
    simp [Fin.prod_univ_succ]
    nlinarith [he]
  rw [hprod,neg_one_smul]
  congr 1
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hπ : Equiv.Perm.sign π=1 := by simp [π,Equiv.Perm.sign_mul]
  have hperm := fourBasis.det.map_perm (![C Complex.I,A 1,A Complex.I,B Complex.I] : Fin 4 → FourSpace) π
  have hvπ : (![C Complex.I,A 1,A Complex.I,B Complex.I] : Fin 4 → FourSpace) ∘ π=v := by
    funext i;fin_cases i <;> simp [π,v,Equiv.swap_apply_def]
  rw [hvπ,hπ,one_smul] at hperm
  exact hperm

/-- Interpolation to the actual nonlinear corner remains regular on the
stationary band precisely in the branch selected by the genuine paired
orientation. The sign here is negative because of the normal quarter turn. -/
theorem convex_stationary_corner_derivatives_injective
    (A B C : Plane →L[ℝ] FourSpace)
    (hind : LinearIndependent ℝ (![A 1,A Complex.I,C Complex.I] : Fin 3 → FourSpace))
    (hneg : volumeCovector ![A 1,A Complex.I,C Complex.I] (B Complex.I)<0)
    (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) :
    Function.Injective ((1-s) •
      ((movingBoundaryDerivative A C (volumeComplement ![A 1,A Complex.I,C Complex.I])).comp swapBoundary)+
      s • cornerDerivative A B C) := by
  let u : Fin 3 → FourSpace := ![A 1,A Complex.I,C Complex.I]
  let n : FourSpace := (1-s) • volumeComplement u-s • B Complex.I
  have hn : 0 < volumeCovector u n := by
    have hh := positive_corner_interpolation u hind (-B Complex.I) (by simpa using neg_pos.mpr hneg) s hs
    simpa [n,sub_eq_add_neg,smul_neg] using hh
  have he : (1-s) • ((movingBoundaryDerivative A C (volumeComplement u)).comp swapBoundary)+
      s • cornerDerivative A B C=(movingBoundaryDerivative A C n).comp swapBoundary := by
    apply ContinuousLinearMap.ext
    intro p
    change (1-s) • movingBoundaryDerivative A C (volumeComplement u) (swapBoundary p)+
      s • cornerDerivative A B C p=movingBoundaryDerivative A C n (swapBoundary p)
    rw [movingBoundaryDerivative_formula,cornerDerivative_formula,movingBoundaryDerivative_formula]
    have hA : A p.1=p.1.re • A 1+p.1.im • A Complex.I := by
      have hp : p.1=p.1.re • (1 : Plane)+p.1.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hp,map_add,map_smul,map_smul]
    simp only [swapBoundary_apply,swapNormal_apply] at *
    rw [hA]
    dsimp [n]
    module
  change Function.Injective ((1-s) • ((movingBoundaryDerivative A C (volumeComplement u)).comp swapBoundary)+
    s • cornerDerivative A B C)
  rw [he]
  exact (movingDerivative_injective_of_positive A C n hind hn).comp swapBoundary_injective

end Poincare4D.WhitneyBoundaryRealization
