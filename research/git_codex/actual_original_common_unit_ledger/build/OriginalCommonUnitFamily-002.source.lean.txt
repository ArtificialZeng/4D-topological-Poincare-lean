import OriginalCommonUnitFamilyTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalCommonUnitLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualMaskedCapSphereFeet (selectedSphere)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualIncomingJointCollar (compression_sh_smooth phase)
open ActualRoundedCompressionProfiles (phaseClock)
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualOriginalGlobalResidualLedger (selectedGlobalResidualProperty protectedGlobalResidualSphereFamilyProperty)
open ActualNativeSpherePositiveFrame (actual_native_sphere_plane_coefficient_common_unit)
open ActualNativeSphereCoefficientGerm (actual_native_sphere_coefficient_germ)

private theorem selectedCommonUnit_of_global {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {β : Circle} {βMark : ℂ} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (hg : MDifferentiableAt IPlane JFour g (y0:ℂ))
    (hCenter : unitAtMiddleProperty g (y0:ℂ) c βMark) (hβ : (β:ℂ)=βMark)
    (hFixed : fixedSelectedSphereProperty cap P G χ c κ β δ etaOld a b)
    (hOld : selectedGlobalResidualProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedCommonUnitProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual⟩ := hOld
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,?_⟩
  let S := fun z : ℂ => selectedSphere c G χ κ β δ a b z
  let inc : ball (0:ℂ) etaSign → ball (0:ℂ) eta :=
    fun v => ⟨v.val,ball_subset_ball hSign.le v.property⟩
  have hHit (v : ball (0:ℂ) etaSign) : S v.val qUnit=g (y0:ℂ) := by
    have h := (E (inc v) none).property
    change S v.val (E (inc v) none).val.1=g ((E (inc v) none).val.2:ℂ) at h
    simpa only [hNone (inc v)] using h
  have hAt (v : ball (0:ℂ) etaSign) :
      MDifferentiableAt SphereModel JFour (S v.val) qUnit ∧
      Injective (mfderiv SphereModel JFour (S v.val) qUnit) ∧
      ∀ q : CellBoundary 3, |CompressionSphere.sh q|≤a →
        S v.val q=c ((CompressionSphere.cylDir q:ℂ),
          (β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q))) := by
    have hvOld := ball_subset_ball (hSign.trans hLt).le v.property
    obtain ⟨hSmooth,hRank,_hLower,_hUpper,hMid,_hH⟩ :=
      hFixed.2.2.2.2.2 v.val hvOld
    exact ⟨hSmooth.mdifferentiableAt (by simp),hRank qUnit,hMid⟩
  have hNative (v : ball (0:ℂ) etaSign) :
      NativeMixedSurjectiveOn g (S v.val) {((y0:ℂ),qUnit)} :=
    hCenter β hβ (S v.val) (phaseClock δ b) a qUnit
      (hAt v).1 (hAt v).2.1 (hAt v).2.2 hUnit (hHit v)
  let v0 : ball (0:ℂ) etaSign := ⟨0,mem_ball_self hEtaSign⟩
  obtain ⟨sigmaUnit,hSigma,hFrame⟩ := actual_native_sphere_plane_coefficient_common_unit
    X oX (S v0.val) g qUnit (y0:ℂ) (hHit v0) (hAt v0).1 hg (hNative v0)
  refine ⟨sigmaUnit,hSigma,?_⟩
  intro v
  refine ⟨hHit v,hNative v,?_⟩
  have hOpen : IsOpen {q : CellBoundary 3 | |CompressionSphere.sh q|<a} :=
    isOpen_lt compression_sh_smooth.continuous.abs continuous_const
  have hGerm : S v.val =ᶠ[𝓝 qUnit] S v0.val := by
    filter_upwards [hOpen.mem_nhds hUnit] with q hq
    exact ((hAt v).2.2 q hq.le).trans ((hAt v0).2.2 q hq.le).symm
  intro u w huw
  exact (actual_native_sphere_coefficient_germ X oX (S v.val) (S v0.val) g qUnit
    (y0:ℂ) (hHit v) (hHit v0) hGerm u w).trans (hFrame u w huw)

/-- Keep all retained choices and append the common sign on the same parameter ball. -/
theorem protectedCommonUnitSphereFamily_of_global {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {βMark : ℂ}
    (hg : MDifferentiableAt IPlane JFour g (y0:ℂ))
    (hCenter : unitAtMiddleProperty g (y0:ℂ) c βMark)
    (hFamily : protectedGlobalResidualSphereFamilyProperty cap g r R P G Q ao U y0 c βMark oX) :
    protectedCommonUnitSphereFamilyProperty cap g r R P G Q ao U y0 c βMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := hFamily caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedCommonUnit_of_global cap g hg hCenter hβ hFixed hSelected⟩

/-- Forget the unit sign at the same selected ledger and the same residual sign radius. -/
theorem selectedCommonUnit_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (h : selectedCommonUnitProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedGlobalResidualProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,_hCommon⟩ := h
  exact ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual⟩

/-- Recover the full old family, carrying its witnesses unchanged through the projection. -/
theorem protectedCommonUnitSphereFamily_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {βMark : ℂ}
    {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    (h : protectedCommonUnitSphereFamilyProperty cap g r R P G Q ao U y0 c βMark oX) :
    protectedGlobalResidualSphereFamilyProperty cap g r R P G Q ao U y0 c βMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := h caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedCommonUnit_forget cap g hSelected⟩

#print axioms protectedCommonUnitSphereFamily_of_global
#print axioms selectedCommonUnit_forget
#print axioms protectedCommonUnitSphereFamily_forget
end Poincare4D.ActualOriginalCommonUnitLedger
