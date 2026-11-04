import NativeAttachingGapFlowTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeAttachingGapFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Handle
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open RegularLevelSmoothTransport FramedSphereTransport
open ActualOriginalHandleBoundary ActualOriginalSphereIdentification
open ActualSphereHomologyOutwardComparison ActualWhitneyMeetingEndpointSignComparison CleanSphereArcs
open ActualEndpointIntersectionCoefficients ActualTransverseSphereCornerChart
open CanonicalSphereArcNormal ActualSphereCoorientationIndex
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b c₃ : ℝ}
  {R : RegularBand U g a b}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The two old attaching parameterizations use the identical actual source
vector and the actual old closed handle, pointwise, without a rotation. -/
theorem oldAttaching_same_angle
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (z : CoreSphere) :
    (actualAttaching D₃ z).val=
      (attachingSphereAt D₃ (cellBoundary3Sphere.symm z)).val := by
  change closedHandle D₃ (attachingInclusion 3 (5-3)
    (cellSphereDiffeomorph.symm z,⟨0,by simp⟩))=
    closedHandle D₃ (attachingSphereInclusion 3 (5-3) (cellBoundary3Sphere.symm z))
  have hu : cellSphereDiffeomorph.symm z=cellBoundary3Sphere.symm z := by
    let u := cellSphereDiffeomorph.symm z
    have hv : sourceSphere u=z := cellSphereDiffeomorph.apply_symm_apply z
    change u=cellBoundary3Sphere.symm z
    rw [←hv,original_source_sphere_eq,cellBoundary3Sphere.symm_apply_apply]
  rw [hu]
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem oldAttaching_level
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (z : CoreSphere) :
    g (actualAttaching D₃ z).val=c₃-handleHeight D₃ := by
  rw [oldAttaching_same_angle]
  exact (attachingSphereAt D₃ (cellBoundary3Sphere.symm z)).property

theorem gapLevel_mem (oldLevel t : ℝ) (ho : oldLevel∈Icc a b)
    (ht : t∈Icc a b) (s : unitInterval) : gapLevel oldLevel t s∈Icc a b := by
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  constructor
  · dsimp [gapLevel]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr ho.1),
      mul_nonneg hs₀ (sub_nonneg.mpr ht.1)]
  · dsimp [gapLevel]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr ho.2),
      mul_nonneg hs₀ (sub_nonneg.mpr ht.2)]

theorem gapLevel_le (oldLevel t L : ℝ) (ho : oldLevel≤L) (ht : t≤L)
    (s : unitInterval) : gapLevel oldLevel t s≤L := by
  dsimp [gapLevel]
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr ho),
    mul_nonneg s.property.1 (sub_nonneg.mpr ht)]

theorem old_sub_gapTime (oldLevel t : ℝ) (s : unitInterval) :
    oldLevel-gapTime oldLevel t s=gapLevel oldLevel t s := by
  dsimp [gapTime,gapLevel]
  ring

/-- The actual SAME complete native flow, with its genuine time sign. -/
def gapPhysical (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) :
    unitInterval×CoreSphere → CappedCylinder (U:Set P) :=
  fun q => B.dynamics.flow (actualAttaching D₃ q.2).val
    (gapTime (c₃-handleHeight D₃) t q.1)

theorem gapPhysical_continuous (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) :
    Continuous (gapPhysical D₃ B t) := by
  have htime : Continuous (fun q : unitInterval×CoreSphere =>
      gapTime (c₃-handleHeight D₃) t q.1) := by
    unfold gapTime
    fun_prop
  have hsource : Continuous (fun q : unitInterval×CoreSphere =>
      (actualAttaching D₃ q.2).val) :=
    (continuous_subtype_val.comp (actualAttaching D₃).continuous).comp continuous_snd
  exact B.dynamics.smooth.continuous.comp (htime.prodMk hsource)

theorem gapPhysical_level (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (s : unitInterval) (z : CoreSphere) :
    g (gapPhysical D₃ B t (s,z))=gapLevel (c₃-handleHeight D₃) t s := by
  unfold gapPhysical
  rw [B.dynamics.value]
  · rw [oldAttaching_level D₃ z,old_sub_gapTime]
  · simpa only [oldAttaching_level D₃ z] using h₃
  · rw [oldAttaching_level D₃ z,old_sub_gapTime]
    exact gapLevel_mem _ _ h₃ ht s

/-- The trajectory is also literally the SAME family of regular-level maps
at every intermediate level, not merely the same setwise sphere image. -/
theorem gapPhysical_maps (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (s : unitInterval) (z : CoreSphere) :
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg (gapLevel (c₃-handleHeight D₃) t s)
      (gapLevel_mem _ _ h₃ ht s)
    gapPhysical D₃ B t (s,z)=
      (B.maps (c₃-handleHeight D₃) h₃ (gapLevel (c₃-handleHeight D₃) t s)
        (gapLevel_mem _ _ h₃ ht s) (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))).val := by
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg (gapLevel (c₃-handleHeight D₃) t s)
    (gapLevel_mem _ _ h₃ ht s)
  rw [B.apply_flow]
  unfold gapPhysical
  rw [oldAttaching_same_angle]
  congr 1
  dsimp [gapTime,gapLevel]
  ring

theorem nativeAttaching_flow (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (z : CoreSphere) :
    (originalAttachingFamily D₃ h₃ B t ht z).val=
      B.dynamics.flow (actualAttaching D₃ z).val ((c₃-handleHeight D₃)-t) := by
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  change (B.maps _ h₃ t ht (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))).val=_
  rw [B.apply_flow,oldAttaching_same_angle]

/-- SAME old attaching sphere, now only codomain-restricted to the requested
literal sublevel. No auxiliary endpoint map is assumed. -/
def oldGapMap (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (L : ℝ) (hL : c₃-handleHeight D₃≤L) :
    C(CoreSphere,({x : CappedCylinder (U:Set P) | g x≤L}:Set _)) := by
  have hmem : ∀z : CoreSphere,g (actualAttaching D₃ z).val≤L :=
    fun z => (oldAttaching_level D₃ z).le.trans hL
  exact ⟨fun z=>⟨(actualAttaching D₃ z).val,hmem z⟩,
    (continuous_subtype_val.comp (actualAttaching D₃).continuous).subtype_mk hmem⟩

/-- SAME native counted sphere, with unchanged angle and B, codomain-restricted. -/
def nativeGapMap (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (L : ℝ) (hL : t≤L) :
    C(CoreSphere,({x : CappedCylinder (U:Set P) | g x≤L}:Set _)) where
  toFun z := ⟨(originalAttachingFamily D₃ h₃ B t ht z).val,
    (originalAttachingFamily D₃ h₃ B t ht z).property.le.trans hL⟩
  continuous_toFun := (continuous_subtype_val.comp
    (originalAttachingFamily D₃ h₃ B t ht).continuous).subtype_mk _

/-- The full continuous SAME-flow homotopy lives in the literal requested
sublevel for every time, by the exact interpolated g-value. -/
def actualGapHomotopy (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (L : ℝ) (hLo : c₃-handleHeight D₃≤L) (hLt : t≤L) :
    (oldGapMap D₃ L hLo).Homotopy (nativeGapMap D₃ h₃ B t ht L hLt) := by
  have hmem : ∀q : unitInterval×CoreSphere,
      gapPhysical D₃ B t q∈({x : CappedCylinder (U:Set P) | g x≤L}:Set _) := by
    intro q
    change g (gapPhysical D₃ B t (q.1,q.2))≤L
    rw [gapPhysical_level D₃ h₃ B t ht]
    exact gapLevel_le _ _ _ hLo hLt q.1
  let H : C(unitInterval×CoreSphere,
      ({x : CappedCylinder (U:Set P) | g x≤L}:Set _)) :=
    ⟨fun q=>⟨gapPhysical D₃ B t q,hmem q⟩,
      (gapPhysical_continuous D₃ B t).subtype_mk hmem⟩
  refine {toContinuousMap := H,map_zero_left := ?_,map_one_left := ?_}
  · intro z
    apply Subtype.ext
    change B.dynamics.flow _ (gapTime _ t 0)=_
    simp only [gapTime,Set.Icc.coe_zero,zero_mul,B.dynamics.zero]
    rfl
  · intro z
    apply Subtype.ext
    change B.dynamics.flow _ (gapTime _ t 1)=(originalAttachingFamily D₃ h₃ B t ht z).val
    rw [nativeAttaching_flow]
    simp only [gapTime,Set.Icc.coe_one,one_mul]

/-- Complete frozen property, including the actual canonical integral class
identity induced by the constructed continuous homotopy. -/
theorem nativeAttachingGapFlowProperty_holds
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
    (L : ℝ) (hLo : c₃-handleHeight D₃≤L) (hLt : t≤L) :
    nativeAttachingGapFlowProperty D₃ h₃ B t ht L := by
  refine ⟨gapLevel_mem _ _ h₃ ht,oldGapMap D₃ L hLo,nativeGapMap D₃ h₃ B t ht L hLt,
    (fun _=>rfl),oldAttaching_same_angle D₃,(fun _=>rfl),oldAttaching_level D₃,
    (fun z=>(originalAttachingFamily D₃ h₃ B t ht z).property),
    actualGapHomotopy D₃ h₃ B t ht L hLo hLt,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (actualGapHomotopy D₃ h₃ B t ht L hLo hLt).map_zero_left
  · exact (actualGapHomotopy D₃ h₃ B t ht L hLo hLt).map_one_left
  · intro s z
    rfl
  · exact gapPhysical_maps D₃ h₃ B t ht
  · exact gapPhysical_level D₃ h₃ B t ht
  · intro s z
    exact B.dynamics.ends (actualAttaching D₃ z).val (gapTime (c₃-handleHeight D₃) t s)
  · exact congrArg (fun f=>f integralCanonicalSphereClass)
      (integralSingularHomologyMap_homotopic 2
        ⟨actualGapHomotopy D₃ h₃ B t ht L hLo hLt⟩)

#print axioms oldAttaching_same_angle
#print axioms gapPhysical_level
#print axioms gapPhysical_maps
#print axioms nativeAttaching_flow
#print axioms actualGapHomotopy
#print axioms nativeAttachingGapFlowProperty_holds
end Poincare4D.ActualNativeAttachingGapFlow
