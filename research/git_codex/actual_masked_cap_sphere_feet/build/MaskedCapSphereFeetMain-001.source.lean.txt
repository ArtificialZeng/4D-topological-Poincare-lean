import MaskedCapSphereFeetCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedCapSphereFeet
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedHitApplication (protectedSource)
open ActualTwoCapCompressionSphere
open ActualCompressionCapPairing (lowerCore upperCore)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem actual_masked_cap_sphere_feet : maskedCapSphereFeetTarget (X:=X) :=
  maskedCapSphereFeetTarget_holds

/-- Full frozen selected-family input arrow and every actual source/physical output. -/
theorem actual_masked_cap_sphere_feet_literal :
  ∀ (cap g : ℂ → X) (C : Set ℂ) (_hC : IsCompact C)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (_Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
    (χ : ℂ → ℝ) (ao ε η : ℝ)
    (_hao : 0<ao) (_hao1 : ao<1) (_hε : 0<ε) (_hεao : ε<ao/2) (_hη : 0<η)
    (_hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (e : ∀ v : ball (0:ℂ) η,
      oldMixed cap g C ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk C)
    (_hmask : ∀ (v : ball (0:ℂ) η) (j : oldMixed cap g C),χ (e v j).val.1=1)
    (_he : Continuous (fun p : ball (0:ℂ) η × oldMixed cap g C=>(e p.1 p.2).val))
    (_hphysical : ∀ (v w : ball (0:ℂ) η) (j k : oldMixed cap g C),
      maskedParallel G χ v.val (e v j).val.1=maskedParallel G χ w.val (e w k).val.1 →
      j=k ∧ v=w)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : Circle) (δ a b : ℝ) (_hprofiles : fixedProfileFacts ε δ a b),
    ∃ qLower qUpper : ball (0:ℂ) η → oldMixed cap g C → CellBoundary 3,
      (∀ v j,qLower v j=
        (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm
          ⟨(e v j).val.1,(e v j).property.1⟩).val) ∧
      (∀ v j,qUpper v j=
        (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm
          ⟨(e (negParameter v) j).val.1,(e (negParameter v) j).property.1⟩).val) ∧
      Continuous (fun p : ball (0:ℂ) η × oldMixed cap g C=>qLower p.1 p.2) ∧
      Continuous (fun p : ball (0:ℂ) η × oldMixed cap g C=>qUpper p.1 p.2) ∧
      (∀ (v : ball (0:ℂ) η) (j : oldMixed cap g C),
        ‖(e v j).val.1‖<1-ao ∧ ‖(e (negParameter v) j).val.1‖<1-ao ∧
        CompressionSphere.capCoord (qLower v j)=(e v j).val.1 ∧
        CompressionSphere.capCoord (qUpper v j)=(e (negParameter v) j).val.1 ∧
        CompressionSphere.sh (qLower v j) < -(1/2:ℝ) ∧
        (1/2:ℝ) < CompressionSphere.sh (qUpper v j) ∧
        qLower v j∈lowerCore ε ∧ qUpper v j∈upperCore ε ∧
        Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qLower v j)) ∧
        Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qUpper v j)) ∧
        selectedSphere c G χ ε β δ a b v.val (qLower v j)=
          maskedParallel G χ v.val (e v j).val.1 ∧
        selectedSphere c G χ ε β δ a b v.val (qUpper v j)=
          maskedParallel G χ (negParameter v).val (e (negParameter v) j).val.1 ∧
        selectedSphere c G χ ε β δ a b v.val (qLower v j)=g (e v j).val.2 ∧
        selectedSphere c G χ ε β δ a b v.val (qUpper v j)=
          g (e (negParameter v) j).val.2) ∧
      (∀ v : ball (0:ℂ) η,Injective (qLower v) ∧ Injective (qUpper v) ∧
        Injective (Sum.elim (qLower v) (qUpper v))) ∧
      (∀ v : ball (0:ℂ) η,v.val≠0 →
        Injective (fun j : Sum (oldMixed cap g C) (oldMixed cap g C)=>
          selectedSphere c G χ ε β δ a b v.val (Sum.elim (qLower v) (qUpper v) j))) :=
  actual_masked_cap_sphere_feet

end Poincare4D.ActualMaskedCapSphereFeet
#print axioms Poincare4D.ActualMaskedCapSphereFeet.actual_masked_cap_sphere_feet
#print axioms Poincare4D.ActualMaskedCapSphereFeet.actual_masked_cap_sphere_feet_literal
