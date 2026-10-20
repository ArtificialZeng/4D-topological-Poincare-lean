import OriginalSelectedCriticalSlabDynamics
import CanonicalComplementDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.OriginalSelectedCriticalComplementDiffeomorph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open ActualSelectedCriticalSlabFields ActualIsolatedCriticalValueGap
open ActualCriticalSmoothComplementTransport ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualSmoothMorseNormalProducts
open ActualCriticalSurgeryComplement

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Both physical endpoint levels of the SAME selected index-two chart have
true native/bottom/top regularity. No endpoint regularity is assumed. -/
theorem selected_indexTwo_endpoint_regularities
    (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q=2) :
    let Dq := indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq
    RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
      (f₁:=fun x:U=>g (top (U:Set P) x)) (g q.val-handleHeight Dq) ∧
    RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
      (f₁:=fun x:U=>g (top (U:Set P) x)) (g q.val+handleHeight Dq/2) := by
  let S := selectedSphereChart D₀ J q
  have hl := regularSphereChart_lower_regular S
  have hu := regularSphereChart_upper_regular S
  have hh : handleHeight (indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq)=
      handleHeight S.chart := indexTwoChart_handleHeight _ hq
  rw [←handleHeight_eq_radius_sq S.chart] at hu
  exact ⟨by simpa only [hh] using hl,by simpa only [hh] using hu⟩

/-- The six canonical endpoint premises are OUTPUTS on the explicit refined
family. Existing separation data supply the actual field/flow, and the true
selected endpoints supply the canonical smooth structures and diffeomorphism. -/
theorem exists_refined_selected_canonical_complement_diffeomorph
    (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
    (hinj : Set.InjOn g {x | IsCriticalPointAt nativeModel g x})
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q=2)
    (hphysical : (∀y:P,f₀ y=g q.val→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y) ∧
      (∀y:U,f₁ y=g q.val→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y))
    {ρ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq)) :
    let Dq := indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq
    let ell := g q.val-handleHeight Dq
    let upper := g q.val+handleHeight Dq/2
    ∃lo : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
        (f₁:=fun x:U=>g (top (U:Set P) x)) ell,
      ∃up : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
          (f₁:=fun x:U=>g (top (U:Set P) x)) upper,
        let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth ell
          (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
        let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth upper
          (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
        ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
          ∃Φ : ActualRadialExteriorFlow F,
            ∃E : (levelComplementOpen Dq hρ hρr ell) ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯
                (levelComplementOpen Dq hρ hρr upper),
              (∀x,(E x).val.val=Φ.flow x.val.val (upper-ell)) ∧
              (∀y,(E.symm y).val.val=Φ.flow y.val.val (-(upper-ell))) ∧
              (∀x,((E x).val.val∈range (bottom (U:Set P)) ↔ x.val.val∈range (bottom (U:Set P))) ∧
                ((E x).val.val∈range (top (U:Set P)) ↔ x.val.val∈range (top (U:Set P)))) ∧
              (∀y,((E.symm y).val.val∈range (bottom (U:Set P)) ↔ y.val.val∈range (bottom (U:Set P))) ∧
                ((E.symm y).val.val∈range (top (U:Set P)) ↔ y.val.val∈range (top (U:Set P)))) := by
  obtain ⟨lo,up⟩ := selected_indexTwo_endpoint_regularities D₀ J q hq
  obtain ⟨F,⟨Φ⟩⟩ := exists_refined_joint_safe_slab_field_and_flow D₀ J hinj q hq hphysical hρ hρr
  refine ⟨lo,up,F,Φ,canonicalComplementDiffeomorph hρ hρr Φ D₀
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2,?_,?_,?_,?_⟩
  · intro x
    rfl
  · intro y
    rfl
  · exact canonicalComplementDiffeomorph_ends hρ hρr Φ D₀ _ _ _ _ _ _
  · exact canonicalComplementDiffeomorph_symm_ends hρ hρr Φ D₀ _ _ _ _ _ _

end Poincare4D.OriginalSelectedCriticalComplementDiffeomorph
