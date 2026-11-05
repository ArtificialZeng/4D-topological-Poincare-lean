import SmallNativeBeltShellGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmallNativeBeltBandShell

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualModelZeroCocoreAxis NormalTubeParallelTransversality FramedSphereTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
  {Rband : RegularBand U g lo hi}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem shellCurve_start_value (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (z : CoreSphere) : g (shellCurve A p h₂ (0,z))=c+A.b/4 := by
  rw [shellCurve_value A p h₂ (0,z),shellRadius_zero A p h₂,Real.sq_sqrt (show 0≤2*(A.qI p).ε by
    have he := (A.qI p).ε_pos;positivity),(A.ratiosI p).1]
  ring

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem shellLevel_mem (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (s : unitInterval) : c+(shellRadius A p h₂ s)^2/2∈Icc lo hi := by
  have hr := shellRadius_mem A p h₂ s
  have hp := small_radius_bounds A p h₂
  have hsqlo := (sq_le_sq₀ hp.1.le (shellRadius_pos A p h₂ s).le).2 hr.1
  have hsqhi := (sq_le_sq₀ (shellRadius_pos A p h₂ s).le (hp.1.trans hp.2).le).2 hr.2
  have hs := Real.sq_sqrt (show 0≤2*(A.qI p).ε by have he := (A.qI p).ε_pos;positivity)
  have he := (A.ratiosI p).1
  have hc := p.property
  constructor <;> nlinarith [hα.1,hOld.2]

def smallBeltMap (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    C(CoreSphere,FullLevel U g (c+A.b/4)) :=
  ⟨fun z=>⟨shellCurve A p h₂ (0,z),shellCurve_start_value A p h₂ z⟩,
    ((shellCurve A p h₂).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def oldBeltMap (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    C(CoreSphere,FullLevel U g
      (g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2)) :=
  ⟨fun z=>beltSphereAt (indexTwoChart (F.interior.D p.val) h₂) (cellBoundary3Sphere.symm z),
    (isClosedEmbedding_beltSphereAt _).continuous.comp cellBoundary3Sphere.symm.continuous⟩

/-- The actual SAME arbitrary B transports each changing original shell point
for its own true decreasing-level time, including zero and negative times. -/
def shellTransport (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ)
    (sz : unitInterval×CoreSphere) : CappedCylinder (U:Set P) :=
  B.dynamics.flow (shellCurve A p h₂ sz) (g (shellCurve A p h₂ sz)-t)

omit [T2Space P] in
theorem shellTransport_continuous (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) :
    Continuous (shellTransport A p h₂ B t) :=
  B.dynamics.smooth.continuous.comp
    (((hg.continuous.comp (shellCurve A p h₂).continuous).sub continuous_const).prodMk
      (shellCurve A p h₂).continuous)

omit [T2Space P] in
theorem shellTransport_value (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (sz : unitInterval×CoreSphere) : g (shellTransport A p h₂ B t sz)=t := by
  unfold shellTransport
  rw [B.dynamics.value]
  · ring
  · rw [shellCurve_value A p h₂ sz]
    exact shellLevel_mem A p h₂ hα hOld sz.1
  · convert ht using 1
    ring

def transportedSmallBelt (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) :
    C(CoreSphere,FullLevel U g t) := by
  let _ := bandLevelChartedSpace Rband hg (c+A.b/4) hα
  let _ := bandLevelChartedSpace Rband hg t ht
  exact ⟨fun z=>B.maps _ hα t ht (smallBeltMap A p h₂ z),
    (B.maps _ hα t ht).continuous.comp (smallBeltMap A p h₂).continuous⟩

def countedZeroBelt (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) :
    C(CoreSphere,FullLevel U g t) :=
  originalParallelBeltFamily (indexTwoChart (F.interior.D p.val) h₂) hOld B t ht
    ⟨0,by simpa using beltNormalRadius_pos (indexTwoChart (F.interior.D p.val) h₂)⟩

omit [T2Space P] in
theorem shellTransport_start (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (z : CoreSphere) :
    shellTransport A p h₂ B t (0,z)=(transportedSmallBelt A p h₂ hα B t ht z).val := by
  change shellTransport A p h₂ B t (0,z)=(B.maps _ hα t ht (smallBeltMap A p h₂ z)).val
  rw [B.apply_flow]
  change B.dynamics.flow (shellCurve A p h₂ (0,z)) (g (shellCurve A p h₂ (0,z))-t)=_
  rw [shellCurve_start_value A p h₂ z]
  rfl

omit [T2Space P] in
theorem shellTransport_old (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (z : CoreSphere) : shellTransport A p h₂ B t (1,z)=(countedZeroBelt p h₂ hOld B t ht z).val := by
  change shellTransport A p h₂ B t (1,z)=(originalParallelBeltFamily _ hOld B t ht _ z).val
  rw [original_belt_family_at_zero]
  change shellTransport A p h₂ B t (1,z)=
    (B.maps _ hOld t ht (beltSphereAt _ (cellBoundary3Sphere.symm z))).val
  rw [B.apply_flow]
  unfold shellTransport
  rw [shellCurve_old]
  rw [(beltSphereAt (indexTwoChart (F.interior.D p.val) h₂) (cellBoundary3Sphere.symm z)).property]

omit [T2Space P] in
theorem shellTransport_maps (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (sz : unitInterval×CoreSphere) :
    shellTransport A p h₂ B t sz=
      (B.maps (c+(shellRadius A p h₂ sz.1)^2/2) (shellLevel_mem A p h₂ hα hOld sz.1) t ht
        ⟨shellCurve A p h₂ sz,shellCurve_value A p h₂ sz⟩).val := by
  rw [B.apply_flow]
  exact congrArg (fun q : ℝ=>B.dynamics.flow (shellCurve A p h₂ sz) (q-t))
    (shellCurve_value A p h₂ sz)

/-- A genuine Homotopy in the actual literal target full level. -/
def actualShellHomotopy (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) :
    (transportedSmallBelt A p h₂ hα B t ht).Homotopy (countedZeroBelt p h₂ hOld B t ht) where
  toFun sz := ⟨shellTransport A p h₂ B t sz,shellTransport_value A p h₂ hα hOld B t ht sz⟩
  continuous_toFun := (shellTransport_continuous A p h₂ B t).subtype_mk _
  map_zero_left z := Subtype.ext (shellTransport_start A p h₂ hα B t ht z)
  map_one_left z := Subtype.ext (shellTransport_old A p h₂ hOld B t ht z)

theorem smallNativeBeltBandShellProperty_holds
    (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) :
    smallNativeBeltBandShellProperty F A hg p h₂ lo hi Rband hα hOld B t ht := by
  refine ⟨shellCurve A p h₂,small_radius_bounds A p h₂,shellRadius_mem A p h₂,
    (fun _=>rfl),shellCurve_interior A p h₂,shellCurve_value A p h₂,
    shellLevel_mem A p h₂ hα hOld,smallBeltMap A p h₂,oldBeltMap p h₂,?_,
    (fun _=>rfl),(fun _=>rfl),shellCurve_old A p h₂,
    transportedSmallBelt A p h₂ hα B t ht,countedZeroBelt p h₂ hOld B t ht,
    (fun _=>rfl),?_,(fun _=>rfl),actualShellHomotopy A p h₂ hα hOld B t ht,
    (fun _=>rfl),(fun sz=>(actualShellHomotopy A p h₂ hα hOld B t ht sz).property),?_,?_⟩
  · intro z
    change (F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
      (shellRadius A p h₂ 0 • positiveDirection F p h₂ z))=_
    rw [shellRadius_zero]
  · intro z
    exact original_belt_family_at_zero (indexTwoChart (F.interior.D p.val) h₂) hOld B t ht z
  · intro sz
    exact shellTransport_maps A p h₂ hα hOld B t ht sz
  · intro sz
    exact B.dynamics.ends (shellCurve A p h₂ sz) (g (shellCurve A p h₂ sz)-t)

theorem smallNativeBeltBandShellTarget_holds : smallNativeBeltBandShellTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg p h₂ lo hi Rband hα hOld B t ht
  exact smallNativeBeltBandShellProperty_holds A p h₂ hα hOld B t ht

end Poincare4D.ActualSmallNativeBeltBandShell
