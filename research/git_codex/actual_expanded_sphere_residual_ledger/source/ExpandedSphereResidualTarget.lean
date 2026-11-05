import MaskedCapSphereFeetMain
import MaskedTwoCapSphereMain
import SelectedTwoCapNoncapMain
import ReservedUnitAvoidanceMain
import ExpandedOpposingAnnulusMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualExpandedSphereResidualLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedHitApplication (protectedSource)
open ActualTwoCapCompressionSphere ActualRoundedCompressionProfiles
open ActualCompressionCapPairing (lowerCore upperCore)
open ActualPhaseLiftCompression (OriginalSingleTorusIncidence)

abbrev cutIndex {X : Type} (cap g : ℂ → X) (r : ℝ) :=
  ActualMaskedCapSphereFeet.oldMixed cap g (closedBall (0:ℂ) r)

/-- The ACTUAL entire spherical source paired with the ACTUAL expanded
opposing source. The subtype retains both original source parameters. -/
abbrev expandedSphereHits {X : Type} (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ) :=
  {p : CellBoundary 3 × closedBall (0:ℂ) R // S p.1=g (p.2:ℂ)}

/-- Genuine selected original data only. All spherical sources, complete
expanded-source exhaustion, and physical separation including the reserved
unit must be supplied internally from the already-proved real producers. -/
def expandedSphereResidualLedgerTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_hrank : ∀ z∈sourceDisk,Injective (mfderiv IPlane JFour cap z))
    (_hg : Continuous g)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (r R : ℝ) (_hr : 0<r) (_hrR : r<R)
    (_Q : FiniteMixedPlumbingFamily cap g sourceDisk (closedBall (0:ℂ) r))
    (_hfinite : (univ : Set (cutIndex cap g r)).Finite)
    (χ : ℂ → ℝ) (_hχ : ContDiff ℝ ∞ χ)
    (_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (ao eta0 : ℝ) (_hao : 0<ao) (_hao1 : ao<1)
    (_heta0 : 0<eta0) (_hetaG : eta0<G.rho)
    (_hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (e : ∀ v : ball (0:ℂ) eta0,
      cutIndex cap g r ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r))
    (_he : Continuous (fun p : ball (0:ℂ) eta0 × cutIndex cap g r=>(e p.1 p.2).val))
    (_hmask : ∀ (v : ball (0:ℂ) eta0) (j : cutIndex cap g r),χ (e v j).val.1=1)
    (_hphysical : ∀ (v w : ball (0:ℂ) eta0) (j k : cutIndex cap g r),
      maskedParallel G χ v.val (e v j).val.1=maskedParallel G χ w.val (e w k).val.1 →
      j=k ∧ v=w)
    (_hstrict : ∀ z∈sourceDisk,∀ y∈closedBall (0:ℂ) R,cap z=g y → ‖y‖<r)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (Rchart : ℝ) (_hRchart : 0<Rchart)
    (_hsrc : NativeImmersedCap.annulus Rchart⊆c.source)
    (u β : Circle) (y0 : closedBall (0:ℂ) R)
    (_hi : OriginalSingleTorusIncidence c u β (fun y : closedBall (0:ℂ) R=>g (y:ℂ)) y0)
    (_hcol : ∀ z : ℂ,|‖z‖-1|<ao/2 → cap z=c (z,(β:ℂ))),
    ∃ sigma : ℝ,0<sigma ∧
      ∀ (κ δ a b : ℝ) (_hκ : 0<κ) (_hκsigma : κ<sigma)
        (_hκR : κ<Rchart) (_hκao : κ<ao/2) (_hsmall : κ<1/4)
        (_hδ : 0<δ) (_hδπ : δ<Real.pi/4)
        (_hprofiles : fixedProfileFacts κ δ a b)
        (_hleft : phaseClock δ b (-a)<2*δ)
        (_hright : 2*Real.pi-2*δ<phaseClock δ b a),
        let S := fun v : ℂ => ActualMaskedCapSphereFeet.selectedSphere c G χ κ β δ a b v
        ∃ (eta : ℝ) (_heta : 0<eta) (heta0 : eta<eta0),
          let oldv : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
            fun v=>⟨v.val,ball_subset_ball heta0.le v.property⟩
          ∃ (qUnit : CellBoundary 3)
            (qLower qUpper : ball (0:ℂ) eta → cutIndex cap g r → CellBoundary 3)
            (E : ∀ v : ball (0:ℂ) eta,
              Option (Sum (cutIndex cap g r) (cutIndex cap g r)) ≃ expandedSphereHits (S v.val) g R),
            |CompressionSphere.sh qUnit|<a ∧ qUnit∉lowerCore κ∪upperCore κ ∧
            (∀ v : ball (0:ℂ) eta,(E v none).val=(qUnit,y0)) ∧
            (∀ (v : ball (0:ℂ) eta) (j : cutIndex cap g r),
              qLower v j=(ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm
                ⟨(e (oldv v) j).val.1,(e (oldv v) j).property.1⟩).val ∧
              qUpper v j=(ActualCapCoordHemisphereIdentification.upperHomeomorph.symm
                ⟨(e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).val.1,
                  (e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).property.1⟩).val ∧
              (E v (some (Sum.inl j))).val.1=qLower v j ∧
              ((E v (some (Sum.inl j))).val.2:ℂ)=(e (oldv v) j).val.2 ∧
              (E v (some (Sum.inr j))).val.1=qUpper v j ∧
              ((E v (some (Sum.inr j))).val.2:ℂ)=
                (e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).val.2 ∧
              qLower v j∈lowerCore κ ∧ qUpper v j∈upperCore κ ∧
              Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qLower v j)) ∧
              Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qUpper v j))) ∧
            Continuous (fun p : ball (0:ℂ) eta × cutIndex cap g r=>qLower p.1 p.2) ∧
            Continuous (fun p : ball (0:ℂ) eta × cutIndex cap g r=>qUpper p.1 p.2) ∧
            (∀ v : ball (0:ℂ) eta,(univ : Set (expandedSphereHits (S v.val) g R)).Finite) ∧
            ∀ v : ball (0:ℂ) eta,v.val≠0 →
              Injective (fun i : Option (Sum (cutIndex cap g r) (cutIndex cap g r))=>
                S v.val (E v i).val.1)

end Poincare4D.ActualExpandedSphereResidualLedger
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.expandedSphereResidualLedgerTarget
