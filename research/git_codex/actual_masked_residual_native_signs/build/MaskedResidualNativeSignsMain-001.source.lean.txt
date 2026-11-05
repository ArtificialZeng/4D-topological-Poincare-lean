import MaskedResidualNativeSignsCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedResidualNativeSigns
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet
open ActualNativeChartMixedCoefficient ActualTwoCapCompressionSphere
open ActualOriginalMixedHitApplication (protectedSource)

/-- Computed fixed-chart native units before ALL parameters, with genuine
spherical cap source germs and arbitrary outward-positive endpoint frames. -/
theorem actual_masked_residual_native_signs : maskedResidualNativeSignsTarget :=
  maskedResidualNativeSignsTarget_holds

/-- Complete visible old-data, chart/nu, determinant and spherical endpoint contract. -/
theorem actual_masked_residual_native_signs_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (cap g : ℂ → X) (C : Set ℂ) (_hC : IsCompact C)
  (P : IsolatedDoublePointPacket cap sourceDisk)
  (G : CompatiblePlumbingData cap sourceDisk P)
  (_Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
  (χ : ℂ → ℝ) (eta0 : ℝ) (heta0 : 0<eta0) (_hetarho : eta0<G.rho)
  (_hcap : ContMDiff IPlane JFour ∞ cap) (_hg : ContMDiff IPlane JFour ∞ g)
  (_hcapInt : ∀ z∈sourceDisk,JFour.IsInteriorPoint (cap z))
  (_hχ : ContDiff ℝ ∞ χ) (_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
  (_hsupport : tsupport χ⊆G.Omega)
  (_hχone : ∀ j : oldMixed cap g C,χ =ᶠ[𝓝 j.val.1] fun _=>1)
  (_hjoint : ContMDiffOn (IPlane.prod IPlane) JFour ∞
    (fun p : ℂ × ℂ=>maskedParallel G χ p.2 p.1)
    (univ ×ˢ ball (0:ℂ) eta0))
  (e : ∀ v : ball (0:ℂ) eta0,
    oldMixed cap g C ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk C)
  (_he0 : ∀ j : oldMixed cap g C,(e ⟨0,mem_ball_self heta0⟩ j).val=j.val)
  (_he : Continuous (fun p : ball (0:ℂ) eta0 × oldMixed cap g C=>(e p.1 p.2).val))
  (_htrans : ∀ v : ball (0:ℂ) eta0,
    PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ C)),
  ∃ (eta : ℝ) (_heta : 0<eta) (hetaeta0 : eta<eta0),
    let inc : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
      fun v=>⟨v.val,ball_subset_ball hetaeta0.le v.property⟩
    let eSmall := fun v : ball (0:ℂ) eta=>e (inc v)
    ∃ charts : oldMixed cap g C → PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞,
    ∃ nu : oldMixed cap g C → ℤ,
      (∀ j,nu j=1 ∨ nu j= -1) ∧
      (∀ j,cap j.val.1∈(charts j).source ∧ charts j (cap j.val.1)=0) ∧
      (∀ (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
        maskedParallel G χ v.val (eSmall v j).val.1∈(charts j).source ∧
        g (eSmall v j).val.2∈(charts j).source ∧
        (fun z : ℂ=>charts j (maskedParallel G χ v.val z)) =ᶠ[𝓝 (eSmall v j).val.1]
          (fun z : ℂ=>(z-j.val.1,v.val)) ∧
        fderiv ℝ (fun z : ℂ=>charts j (maskedParallel G χ v.val z))
          (eSmall v j).val.1=ContinuousLinearMap.inl ℝ ℂ ℂ ∧
        nativeChartPlaneCoefficient (charts j) (maskedParallel G χ v.val) g
          (eSmall v j).val.1 (eSmall v j).val.2 (eSmall v j).property.2.2=nu j) ∧
      (∀ (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
        nativeChartPlaneCoefficient (charts j) (maskedParallel G χ (-v.val)) g
          (eSmall (negParameter v) j).val.1 (eSmall (negParameter v) j).val.2
            (eSmall (negParameter v) j).property.2.2=nu j) ∧
      (∀ j : oldMixed cap g C,
        Continuous (fun v : ball (0:ℂ) eta=>
          (ActualIntersectionSign.jointMatrix stdFirstSheetMatrix
            (complexSheetMatrix (fderiv ℝ (fun y : ℂ=>charts j (g y))
              (eSmall v j).val.2))).det) ∧
        ∀ v : ball (0:ℂ) eta,
          (ActualIntersectionSign.jointMatrix stdFirstSheetMatrix
            (complexSheetMatrix (fderiv ℝ (fun y : ℂ=>charts j (g y))
              (eSmall v j).val.2))).det≠0) ∧
      (∀ (ao κ : ℝ) (_hao : 0<ao) (_hao1 : ao<1) (_hκ : 0<κ) (_hκao : κ<ao/2)
        (_hprotected : tsupport χ⊆G.Omega \ protectedSource ao)
        (_hmask : ∀ (v : ball (0:ℂ) eta0) (j : oldMixed cap g C),χ (e v j).val.1=1)
        (cSphere : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
        (β : Circle) (δ a b : ℝ) (_hprofiles : fixedProfileFacts κ δ a b)
        (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
        let qL := lowerSource eSmall v j
        let qU := upperSource eSmall v j
        let S := selectedSphere cSphere G χ κ β δ a b v.val
        ‖(eSmall v j).val.1‖<1-ao ∧
        ‖(eSmall (negParameter v) j).val.1‖<1-ao ∧
        CompressionSphere.capCoord qL=(eSmall v j).val.1 ∧
        CompressionSphere.capCoord qU=(eSmall (negParameter v) j).val.1 ∧
        CompressionSphere.sh qL < -(1/2:ℝ) ∧ (1/2:ℝ)<CompressionSphere.sh qU ∧
        S =ᶠ[𝓝 qL] (maskedParallel G χ v.val) ∘ CompressionSphere.capCoord ∧
        S =ᶠ[𝓝 qU] (maskedParallel G χ (-v.val)) ∘ CompressionSphere.capCoord ∧
        ∃ (hL : S qL=g (eSmall v j).val.2)
          (hU : S qU=g (eSmall (negParameter v) j).val.2),
          (∀ (u w : EuclideanSpace ℝ (Fin 2)),
            ActualCompressionCapSign.positiveFrame qL u w →
            nativeChartSphereFrameCoefficient (charts j) S g qL (eSmall v j).val.2 hL u w= -nu j) ∧
          (∀ (u w : EuclideanSpace ℝ (Fin 2)),
            ActualCompressionCapSign.positiveFrame qU u w →
            nativeChartSphereFrameCoefficient (charts j) S g qU
              (eSmall (negParameter v) j).val.2 hU u w=nu j)) := actual_masked_residual_native_signs

end Poincare4D.ActualMaskedResidualNativeSigns
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.actual_masked_residual_native_signs
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.actual_masked_residual_native_signs_literal
