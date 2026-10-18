import UpperArcCoordinates

/-! The actual stationary semicircle band is constructed from the disk and
stationary-surface parametrizations. Its normal coordinates deliberately
rotate the normal coordinate, so the original stationary sheet is
exactly the imaginary-normal plane. No collar is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def swapNormal : Plane →L[ℝ] Plane :=
  Complex.imCLM.smulRight (1 : Plane)-Complex.reCLM.smulRight Complex.I

@[simp] theorem swapNormal_apply (z : Plane) : swapNormal z=(⟨z.im,-z.re⟩ : Plane) := by
  apply Complex.ext <;> simp [swapNormal]

@[simp] theorem swapNormal_twice (z : Plane) : swapNormal (swapNormal z)=-z := by
  apply Complex.ext <;> simp only [swapNormal_apply,Complex.neg_re,Complex.neg_im]

def swapBoundary : FourSpace →L[ℝ] FourSpace :=
  (ContinuousLinearMap.fst ℝ Plane Plane).prod
    (swapNormal.comp (ContinuousLinearMap.snd ℝ Plane Plane))

@[simp] theorem swapBoundary_apply (p : FourSpace) : swapBoundary p=(p.1,swapNormal p.2) := rfl

@[simp] theorem swapBoundary_axis (t : ℝ) : swapBoundary (boundaryAxis t)=boundaryAxis t := by
  simp only [swapBoundary_apply,boundaryAxis,map_zero]

theorem swapBoundary_injective : Function.Injective swapBoundary := by
  intro p q h
  have hh := congrArg swapBoundary h
  have h₁ := congrArg (fun r : FourSpace => r.1) h
  change p.1=q.1 at h₁
  have h₂ : -p.2=-q.2 := by
    simpa only [swapBoundary_apply,swapNormal_twice] using congrArg Prod.snd hh
  exact Prod.ext h₁ (neg_injective h₂)

/-- Literal stationary-band map in the genuine rational upper-circle
coordinates. It keeps the entire disk, and every original stationary normal
parameter. -/
def stationaryBoundaryMap (δ S : Plane → FourSpace) (p : FourSpace) : FourSpace :=
  movingBoundaryMap (δ ∘ UpperArc.radial) S (swapBoundary p)

@[simp] theorem stationaryBoundaryMap_zero (δ S : Plane → FourSpace) (z : Plane) :
    stationaryBoundaryMap δ S (z,0)=δ (UpperArc.radial z) := by
  change movingBoundaryMap (δ ∘ UpperArc.radial) S (z,swapNormal 0)=_
  rw [map_zero,movingBoundaryMap_zero]
  rfl

theorem stationaryBoundaryMap_sheet (δ S : Plane → FourSpace) (t v : ℝ)
    (hshared : S (t : Plane)=δ (UpperArc.circle t)) :
    stationaryBoundaryMap δ S ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane) := by
  have hswap : swapNormal ((v : Plane)*Complex.I)=(v : Plane) := by
    apply Complex.ext <;> simp
  change movingBoundaryMap (δ ∘ UpperArc.radial) S ((t : Plane),swapNormal ((v : Plane)*Complex.I))=_
  rw [hswap]
  apply movingBoundaryMap_sheet
  simpa only [Function.comp_apply,UpperArc.radial_real] using hshared

theorem contDiff_stationaryBoundaryMap {δ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (stationaryBoundaryMap δ S) :=
  (contDiff_movingBoundaryMap (hδ.comp UpperArc.contDiff_radial) hS).comp swapBoundary.contDiff

theorem hasFDerivAt_stationaryBoundaryMap {δ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hS : ContDiff ℝ ∞ S) (t : ℝ) :
    HasFDerivAt (stationaryBoundaryMap δ S)
      ((movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ S (t : Plane))
        (fourthDirection (δ ∘ UpperArc.radial) S t)).comp swapBoundary) (boundaryAxis t) := by
  have houter : HasFDerivAt (movingBoundaryMap (δ ∘ UpperArc.radial) S)
      (movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ S (t : Plane)) (fourthDirection (δ ∘ UpperArc.radial) S t))
      (swapBoundary (boundaryAxis t)) := by
    simpa only [swapBoundary_axis] using
      hasFDerivAt_movingBoundaryMap (hδ.comp UpperArc.contDiff_radial) hS t
  exact houter.comp (boundaryAxis t) swapBoundary.hasFDerivAt

/-- One chart on the entire actual stationary arc, including both corner
endpoints. The clean tangent-column condition is geometric; no open chart or
normal extension is supplied. -/
theorem exists_stationary_boundary_chart {δ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hS : ContDiff ℝ ∞ S)
    (hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → FourSpace)=stationaryBoundaryMap δ S ∧
      (∀ z : Plane,D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t v : ℝ,S (t : Plane)=δ (UpperArc.circle t) →
        D ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) := by
  let F := stationaryBoundaryMap δ S
  have hF := contDiff_stationaryBoundaryMap hδ hS
  have hlocal (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) :
      IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (boundaryAxis t) := by
    let L := (movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
      (fderiv ℝ S (t : Plane)) (fourthDirection (δ ∘ UpperArc.radial) S t)).comp swapBoundary
    have hL : Function.Injective L :=
      (movingBoundaryDerivative_injective _ _ (hclean t ht)).comp swapBoundary_injective
    let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      F hF.contMDiff.contMDiffOn isOpen_univ (boundaryAxis t) (mem_univ _) E
        (hasFDerivAt_stationaryBoundaryMap hδ hS t).hasMFDerivAt
  let K : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hne : K.Nonempty := ⟨boundaryAxis 0,0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hlocal t ht
  have hKi : InjOn F K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ he
    have hh : δ (UpperArc.circle t)=δ (UpperArc.circle u) := by
      simpa [F,boundaryAxis] using he
    exact congrArg boundaryAxis (hinj ht hu hh)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hK hne hKi
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,hD,?_,?_,?_⟩
  · intro z;rw [hD];exact stationaryBoundaryMap_zero δ S z
  · intro t v hs;rw [hD];exact stationaryBoundaryMap_sheet δ S t v hs
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (boundaryAxis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [boundaryAxis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw

end Poincare4D.WhitneyBoundaryRealization
