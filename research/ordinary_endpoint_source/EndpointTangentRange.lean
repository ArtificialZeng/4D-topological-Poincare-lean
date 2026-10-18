import BoundaryEndpointSource
import CleanDiskExitArc

/-! Actual endpoint tangent planes are independent of the source coordinate
choice. The global extension's derivative range is the original immersion's
actual tangent range, expressed in the fixed Euclidean target coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.OrdinaryEndpointSource
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

private theorem euclidean_range {F : Plane → FourSpace} (z : Plane) :
    Set.range (fderiv ℝ F z)=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)) ''
        Set.range (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) F z) := by
  rw [mfderiv_eq_fderiv]
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm ((fderiv ℝ F z) u),?_,by simp⟩
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u,?_⟩
    simp
  · rintro ⟨w,⟨u,rfl⟩,rfl⟩
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) z) u,?_⟩
    simp

/-- A genuine chart and the proved entire-source formula determine the
same actual target tangent plane. No tangent-range identity is assumed. -/
theorem parametrization_tangent_range
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (x : N) (hxa : x∈a.source) (hax : a x=0)
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (F : Plane → FourSpace) (hformula : ∀ y∈a.source,f y=F (a y)) :
    Set.range (fderiv ℝ F 0)=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) ''
        Set.range (mfderiv I 𝓘(ℝ,FourSpace) f x) := by
  have hat : (0 : Plane)∈a.target := hax ▸ a.map_source hxa
  have hai : a.symm (0 : Plane)=x := by
    have hh := a.left_inv hxa
    rw [hax] at hh
    exact hh
  let G : Plane → FourSpace := fun z => f (a.symm z)
  have hnear : F=ᶠ[𝓝 (0 : Plane)] G := by
    filter_upwards [a.open_target.mem_nhds hat] with z hz
    have hh := hformula (a.symm z) (a.map_target hz)
    exact (hh.trans (congrArg F (a.right_inv hz))).symm
  have hlocal := a.symm.isLocalDiffeomorphAt _ _ _ hat
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ,Plane) I a.symm (0 : Plane)) :=
    (hlocal.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hchain : Set.range (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) G 0)=
      Set.range (mfderiv I 𝓘(ℝ,FourSpace) f (a.symm 0)) := by
    have hh := mfderiv_comp (0 : Plane)
      (hf.mdifferentiable (by simp) (a.symm 0)) (hlocal.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) G 0=_ at hh
    rw [hh]
    exact hsurj.range_comp _
  calc
    Set.range (fderiv ℝ F 0)=Set.range (fderiv ℝ G 0) := by rw [show fderiv ℝ F 0=fderiv ℝ G 0 from hnear.fderiv_eq]
    _=(NormedSpace.fromTangentSpace (𝕜 := ℝ) (G 0)) ''
        Set.range (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) G 0) := euclidean_range 0
    _=_ := by
      rw [hchain]
      exact congrArg (fun y : N =>
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)) ''
          Set.range (mfderiv I 𝓘(ℝ,FourSpace) f y)) hai

/-- The literal shared boundary germ places the first source tangent in
the actual disk tangent plane. -/
theorem boundary_germ_first_vector_mem
    (F δ : Plane → FourSpace) (hF : ContDiff ℝ ∞ F)
    (hδ : ContDiff ℝ ∞ δ) (q : Plane)
    (hshared : (fun u : ℝ => F (u : Plane))=ᶠ[𝓝 0]
      (fun u : ℝ => δ (CleanDiskExitArc.boundaryCurve q u))) :
    fderiv ℝ F 0 (1 : Plane)∈LinearMap.range (fderiv ℝ δ q).toLinearMap := by
  have hleft := ((hF.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (by simp)).deriv
  change deriv (fun u : ℝ => F (u : Plane)) 0=fderiv ℝ F 0 1 at hleft
  have hb : HasDerivAt (CleanDiskExitArc.boundaryCurve q) (q*Complex.I) 0 := by
    simpa only [CleanDiskExitArc.deriv_boundaryCurve_zero] using
      ((CleanDiskExitArc.contDiff_boundaryCurve q).differentiable (by simp) 0).hasDerivAt
  have hright : HasDerivAt (fun u : ℝ => δ (CleanDiskExitArc.boundaryCurve q u))
      (fderiv ℝ δ q (q*Complex.I)) 0 := by
    exact (hδ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hb (CleanDiskExitArc.boundaryCurve_zero q).symm
  exact ⟨q*Complex.I,(hleft.symm.trans (hshared.deriv_eq.trans hright.deriv)).symm⟩

/-- Noncontainment of the actual two-plane tangent range forces the
second source tangent to be transverse to the disk, once the literal
shared boundary has fixed the first tangent. -/
theorem boundary_germ_transverse
    (F δ : Plane → FourSpace) (hF : ContDiff ℝ ∞ F)
    (hδ : ContDiff ℝ ∞ δ) (q : Plane)
    (hshared : (fun u : ℝ => F (u : Plane))=ᶠ[𝓝 0]
      (fun u : ℝ => δ (CleanDiskExitArc.boundaryCurve q u)))
    (hnon : ¬ Set.range (fderiv ℝ F 0)⊆Set.range (fderiv ℝ δ q)) :
    fderiv ℝ F 0 Complex.I∉LinearMap.range (fderiv ℝ δ q).toLinearMap := by
  intro hI
  have h1 := boundary_germ_first_vector_mem F δ hF hδ q hshared
  apply hnon
  rintro v ⟨z,rfl⟩
  have hz : z=z.re • (1 : Plane)+z.im • Complex.I := by
    apply Complex.ext <;> simp
  have hh : fderiv ℝ F 0 z∈LinearMap.range (fderiv ℝ δ q).toLinearMap := by
    rw [hz,map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hI)
  exact hh

end Poincare4D.CoreReembedding.OrdinaryEndpointSource
