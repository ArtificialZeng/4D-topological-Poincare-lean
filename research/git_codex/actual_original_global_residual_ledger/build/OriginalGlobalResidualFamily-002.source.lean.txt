import OriginalGlobalResidualFamilyTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalGlobalResidualLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedHitApplication (protectedSource)
open ActualMaskedCapSphereFeet ActualMaskedResidualNativeSigns
open ActualMaskedResidualGlobalSigns ActualNativeChartGlobalSignBridge
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualTwoCapCompressionSphere

/-- Reindex an actual oriented coefficient along equal source points,
carrying the physical equality and every positive frame along with it. -/
private theorem oriented_endpoint_reindex {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    {p p' : CellBoundary 3} {y y' : ℂ} (hp : p=p') (hy : y=y')
    (h : S p'=g y') (m : ℤ)
    (hsign : ∀ (u w : EuclideanSpace ℝ (Fin 2)),
      ActualCompressionCapSign.positiveFrame p' u w →
      orientedSpherePlaneCoefficient oX S g p' y' h u w=m) :
    ∃ hnew : S p=g y, ∀ (u w : EuclideanSpace ℝ (Fin 2)),
      ActualCompressionCapSign.positiveFrame p u w →
      orientedSpherePlaneCoefficient oX S g p y hnew u w=m := by
  subst p'
  subst y'
  exact ⟨h,hsign⟩

/-- Preserve the actual selected ledger while restricting the sign statement
to the common parameter ball. -/
theorem protectedGlobalResidualSphereFamily_of_expanded {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (hc : ContMDiff IPlane JFour ∞ cap) (hg : ContMDiff IPlane JFour ∞ g)
    (hcapInt : ∀ z∈sourceDisk,JFour.IsInteriorPoint (cap z))
    {r R : ℝ} {P : IsolatedDoublePointPacket cap sourceDisk}
    {G : CompatiblePlumbingData cap sourceDisk P}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {βMark : ℂ}
    (Q : FiniteMixedPlumbingFamily cap g sourceDisk (closedBall (0:ℂ) r))
    (hao : 0<ao) (hao1 : ao<1)
    (hOld : protectedExpandedSphereFamilyProperty cap g r R P G Q ao U y0 c βMark) :
    protectedGlobalResidualSphereFamilyProperty cap g r R P G Q ao U y0 c βMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    eta0,heta0,hetabound,hjoint,e,hold,hSphere,hExpanded⟩ := hOld caller hcaller
  have hkeep := hold
  rcases hkeep with ⟨he0,he,hnew,_hphysical,hv⟩
  have hsupp : tsupport χ⊆G.Omega \ protectedSource ao :=
    fun _ hz=>⟨(hsupport hz).1.2,(hsupport hz).2⟩
  have hsuppOmega : tsupport χ⊆G.Omega := fun _ hz=>(hsupp hz).1
  obtain ⟨etaS,hetaS,hS0,_charts,_nu,_hNative,_delta,mu,hUnits,_hGamma,_hGauge,hOriented⟩ :=
    actual_masked_residual_global_signs X oX cap g (closedBall (0:ℂ) r)
      (isCompact_closedBall (0:ℂ) r) P G Q χ eta0 heta0 (lt_min_iff.mp hetabound).2
      hc hg hcapInt hχ hrange hsuppOmega hone hjoint e he0 he
      (fun v=>(hv v).2.2.1)
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    eta0,heta0,hetabound,hjoint,e,mu,(fun j=>(hUnits j).2.1),hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨etaL,hetaL,hL0,qUnit,qL,qU,E,hunit,houtside,hnone,hfeet,hqL,hqU,hfinite,hinj⟩ :=
    hSelected
  let etaSign := min etaS etaL / 2
  have hmin : 0<min etaS etaL := lt_min hetaS hetaL
  have hSign : 0<etaSign := div_pos hmin (by norm_num)
  have hSignMin : etaSign<min etaS etaL := by
    dsimp [etaSign]
    linarith
  have hSignL : etaSign<etaL := hSignMin.trans_le (min_le_right _ _)
  have hSignS : etaSign<etaS := hSignMin.trans_le (min_le_left _ _)
  refine ⟨a,b,hFixed,etaL,hetaL,hL0,qUnit,qL,qU,E,hunit,houtside,hnone,
    hfeet,hqL,hqU,hfinite,hinj,etaSign,hSign,hSignL,?_⟩
  intro v j
  let viL : ball (0:ℂ) etaL := ⟨v.val,ball_subset_ball hSignL.le v.property⟩
  let viS : ball (0:ℂ) etaS := ⟨v.val,ball_subset_ball hSignS.le v.property⟩
  let oldL : ball (0:ℂ) etaL → ball (0:ℂ) eta0 :=
    fun w=>⟨w.val,ball_subset_ball hL0.le w.property⟩
  let oldS : ball (0:ℂ) etaS → ball (0:ℂ) eta0 :=
    fun w=>⟨w.val,ball_subset_ball hS0.le w.property⟩
  let eS := fun w : ball (0:ℂ) etaS=>e (oldS w)
  have hp : oldL viL=oldS viS := Subtype.ext rfl
  have hpNeg : negParameter (oldL viL)=oldS (negParameter viS) := Subtype.ext rfl
  have hLower : qL viL j=lowerSource eS viS j :=
    (hfeet viL j).1.trans (congrArg (fun w : ball (0:ℂ) eta0=>
      (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm
        ⟨(e w j).val.1,(e w j).property.1⟩).val) hp)
  have hUpper : qU viL j=upperSource eS viS j :=
    (hfeet viL j).2.1.trans (congrArg (fun w : ball (0:ℂ) eta0=>
      (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm
        ⟨(e w j).val.1,(e w j).property.1⟩).val) hpNeg)
  have hyL : (e (oldL viL) j).val.2=(eS viS j).val.2 :=
    congrArg (fun w : ball (0:ℂ) eta0=>(e w j).val.2) hp
  have hyU : (e (negParameter (oldL viL)) j).val.2=(eS (negParameter viS) j).val.2 :=
    congrArg (fun w : ball (0:ℂ) eta0=>(e w j).val.2) hpNeg
  let S := ActualMaskedCapSphereFeet.selectedSphere c G χ κ β δ a b v.val
  obtain ⟨hLG,hUG,hGlobalL,hGlobalU⟩ :=
    hOriented ao κ hao hao1 hκ (lt_min_iff.mp hκbounds).1 hsupp
      (fun w k=>(hnew w k).1) c β δ a b hFixed.1 viS j
  obtain ⟨hL,hSignL'⟩ := oriented_endpoint_reindex oX S g hLower hyL hLG (-mu j)
    (fun u w hp=> (hGlobalL u w hp).2)
  obtain ⟨hU,hSignU'⟩ := oriented_endpoint_reindex oX S g hUpper hyU hUG (mu j)
    (fun u w hp=> (hGlobalU u w hp).2)
  exact ⟨hL,hU,hSignL',hSignU'⟩

/-- Recover the same expanded source-pair equivalence and its entire ledger. -/
theorem selectedGlobalResidual_forget {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap sourceDisk}
    {G : CompatiblePlumbingData cap sourceDisk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (h : selectedGlobalResidualProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedExpandedResidualProperty cap g P G χ c r R κ β δ a b etaOld e y0 := by
  obtain ⟨eta,heta,hlt,qUnit,qL,qU,E,hunit,houtside,hnone,hfeet,hqL,hqU,hfinite,hinj,_hsign⟩ := h
  exact ⟨eta,heta,hlt,qUnit,qL,qU,E,hunit,houtside,hnone,hfeet,hqL,hqU,hfinite,hinj⟩

/-- Recover the entire old protected family with its original choices. -/
theorem protectedGlobalResidualSphereFamily_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R : ℝ} {P : IsolatedDoublePointPacket cap sourceDisk}
    {G : CompatiblePlumbingData cap sourceDisk P}
    {Q : FiniteMixedPlumbingFamily cap g sourceDisk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {βMark : ℂ}
    {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    (h : protectedGlobalResidualSphereFamilyProperty cap g r R P G Q ao U y0 c βMark oX) :
    protectedExpandedSphereFamilyProperty cap g r R P G Q ao U y0 c βMark := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,_mu,_hUnits,hold,hSphere,hExpanded⟩ := h caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedGlobalResidual_forget cap g hSelected⟩

end Poincare4D.ActualOriginalGlobalResidualLedger
#print axioms Poincare4D.ActualOriginalGlobalResidualLedger.protectedGlobalResidualSphereFamily_of_expanded
#print axioms Poincare4D.ActualOriginalGlobalResidualLedger.selectedGlobalResidual_forget
#print axioms Poincare4D.ActualOriginalGlobalResidualLedger.protectedGlobalResidualSphereFamily_forget
