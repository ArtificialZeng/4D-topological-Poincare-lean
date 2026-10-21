import PrescribedEndSlabTarget
import LocalSpatialNormalization
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PrescribedEndNeighborhood
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets PrescribedEndSlabTargets CancelledEndRegularity
open CancelledSlabData LocalSpatialFieldNormalization
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Retain the actual root producer's open neighborhood, without redoing cancellation. -/
theorem exists_relative_cancelled_height (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b) :
    ∃ h, RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h := by
  obtain ⟨h,hm,hs,hno,O,hO,hE,heq⟩ := NativeOpenEndPair.nativeOpenEndPairTarget_holds
    a b data (original_smooth_five D₀)
  have hsm := smooth_native_of_five hs.smooth
  refine ⟨h,hm,hs,hno,hsm,compact_sublevels_modified D₀ hm hsm.continuous,?_,?_,
    closed_native_noncritical hs hno,O,hO,hE,heq⟩
  · intro x
    exact (heq (hE (Or.inl ⟨x,rfl⟩))).trans (original_bottom D₀ x)
  · intro x
    exact (heq (hE (Or.inr ⟨x,rfl⟩))).trans (original_top D₀ x)

def nativeRate (h : CappedCylinder (U:Set P)→ℝ)
    (V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (x : CappedCylinder (U:Set P)) : ℝ :=
  NormedSpace.fromTangentSpace (h x) (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (V x))

theorem nativeRate_smooth {h : CappedCylinder (U:Set P)→ℝ}
    (hh : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h)
    (V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _))) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (nativeRate h V) := by
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n:=∞)).comp
    ((hh.contMDiff_tangentMap (m:=∞) (by simp)).comp hV)

/-- Differential congruence uses the genuine OPEN root neighborhood. The
old unit-region clearance is used only at actual physical-end band points. -/
theorem old_rate_on_end_band (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h)
    {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (hband : h x∈Icc a b) : nativeRate h (toNativeField data.D.V) x = -1 := by
  obtain ⟨O,hO,hE,heq⟩ := hd.2.2.2.2.2.2.2.2
  have he : h =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds (hE hx)] with y hy
    exact heq hy
  have hgband : g x∈Icc a b := by rwa [heq (hE hx)] at hband
  have hr := data.D.dfV_eq_neg_one_of_mem_unitRegion
    (NativeCancelPhysicalEnds.physical_end_mem_unitRegion data.D hx hgband)
  have hfield : toFiveField (toNativeField data.D.V)=data.D.V :=
    funext (toFiveField_toNativeField data.D.V)
  have ht := toFiveField_rate g D₀.smooth (toNativeField data.D.V) x
  rw [hfield] at ht
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (toNativeField data.D.V x) : ℝ) = -1
  rw [he.mfderiv_eq]
  exact ht.symm.trans hr

/-- Only the end intersection with the compact closed band is compact.
Neither noncompact physical end is assumed compact. -/
theorem compact_end_band {a b : ℝ} {h : CappedCylinder (U:Set P)→ℝ}
    (hh : Continuous h) (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c}) :
    IsCompact ((range (bottom (U:Set P))∪range (top (U:Set P))) ∩ h ⁻¹' Icc a b) := by
  have hband : IsCompact (h ⁻¹' Icc a b) :=
    (hsub b).of_isClosed_subset (isClosed_Icc.preimage hh)
    (fun _ hx=>hx.2)
  have hE : IsClosed (range (bottom (U:Set P))∪range (top (U:Set P))) := by
    rw [←CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact nativeModel.isClosed_boundary (by simp : (∞:ℕ∞ω)≠0)
  exact hband.inter_left hE

def normalizedOld {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    (h : CappedCylinder (U:Set P)→ℝ) (x : CappedCylinder (U:Set P)) :
    TangentSpace nativeModel x :=
  -(nativeRate h (toNativeField data.D.V) x)⁻¹ • toNativeField data.D.V x

/-- Removing the FINITE CLOSED chart balls gives a genuine open part of W
containing both literal ends. On its intersection with the CLOSED h-band,
open derivative congruence and the OLD unit region give dh(DV)=-1 exactly. -/
theorem old_unit_open_neighborhood (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h) :
    ∃ M : Set (CappedCylinder (U:Set P)), IsOpen M ∧
      range (bottom (U:Set P))∪range (top (U:Set P))⊆M ∧ EqOn h g M ∧
      (∀ x∈M, h x∈Icc a b → nativeRate h (toNativeField data.D.V) x = -1) := by
  obtain ⟨O,hO,hE,heq⟩ := hd.2.2.2.2.2.2.2.2
  have hC : IsCompact data.D.closedSmallBalls :=
    isCompact_iUnion (fun r=>data.D.isCompact_closedSmallBall r.1 r.2)
  let M := O ∩ data.D.closedSmallBallsᶜ
  have hM : IsOpen M := hO.inter hC.isClosed.isOpen_compl
  have hEM : range (bottom (U:Set P))∪range (top (U:Set P))⊆M := by
    intro x hx
    refine ⟨hE hx,?_⟩
    apply data.D.notMem_closedSmallBalls_iff.mpr
    intro r hr hm
    have hi := NormalChartInterior.morseNormalChart_ball_interior (data.D.chart r hr)
      (data.D.closedSmallBall_subset_image_ball r hr hm)
    have hb : nativeModel.IsBoundaryPoint x := by
      change x∈nativeModel.boundary (CappedCylinder (U:Set P))
      simpa only [nativeModel,CappedBoundary.boundary_eq_ends] using hx
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hb
  refine ⟨M,hM,hEM,heq.mono inter_subset_left,?_⟩
  intro x hx hband
  have he : h =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds hx.1] with y hy
    exact heq hy
  have hgband : g x∈Icc a b := by rwa [heq hx.1] at hband
  have hu : x∈data.D.unitRegion := ⟨hgband,fun r hr hm=>
    data.D.notMem_closedSmallBalls_iff.mp hx.2 r hr (data.D.smallBall_subset_closedSmallBall r hr hm)⟩
  have hr := data.D.dfV_eq_neg_one_of_mem_unitRegion hu
  have ht := toFiveField_rate g D₀.smooth (toNativeField data.D.V) x
  have hfield : toFiveField (toNativeField data.D.V)=data.D.V :=
    funext (toFiveField_toNativeField data.D.V)
  rw [hfield] at ht
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (toNativeField data.D.V x) : ℝ) = -1
  rw [he.mfderiv_eq]
  exact ht.symm.trans hr

/-- The open nonzero-rate locus is CONSTRUCTED. Normalization supplies exact
unit rate on it and equals the unscaled original DV on the end-band. -/
theorem normalized_old_neighborhood (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h) :
    ∃ N : Set (CappedCylinder (U:Set P)), IsOpen N ∧
      ((range (bottom (U:Set P))∪range (top (U:Set P))) ∩ h ⁻¹' Icc a b)⊆N ∧
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,normalizedOld data h x⟩ : TangentBundle nativeModel _)) N ∧
      (∀ x∈N, nativeRate h (normalizedOld data h) x = -1) ∧
      (∀ x, x∈range (bottom (U:Set P))∪range (top (U:Set P)) → h x∈Icc a b →
        normalizedOld data h x=toNativeField data.D.V x) := by
  let A := toNativeField data.D.V
  have hA := toNativeField_smooth data.D.V data.D.smooth
  have hr := nativeRate_smooth hd.2.2.2.1 A hA
  let N := (nativeRate h A) ⁻¹' ({0}ᶜ : Set ℝ)
  have hN : IsOpen N := isClosed_singleton.isOpen_compl.preimage hr.continuous
  refine ⟨N,hN,?_,?_,?_,?_⟩
  · intro x hx
    change nativeRate h A x≠0
    rw [old_rate_on_end_band D₀ data hd hx.1 hx.2]
    norm_num
  · have ha := ((hr.contMDiffOn (s:=N)).inv₀ (fun x hx=>hx)).neg
    change ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,-(nativeRate h A x)⁻¹ • A x⟩ : TangentBundle nativeModel _)) N
    exact ContMDiffOn.smul_section (I:=nativeModel) (M:=CappedCylinder (U:Set P))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x)
      (s:=A) (f:=fun x=>-(nativeRate h A x)⁻¹) ha (hA.contMDiffOn (s:=N))
  · intro x hx
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (-(nativeRate h A x)⁻¹ • A x) : ℝ) = -1
    rw [map_smul]
    change -(nativeRate h A x)⁻¹ * nativeRate h A x = -1
    rw [neg_mul,inv_mul_cancel₀ hx]
  · intro x hx hxb
    dsimp [normalizedOld]
    rw [old_rate_on_end_band D₀ data hd hx hxb]
    simp

end Poincare4D.NativeRelativeCriticalSwap.PrescribedEndNeighborhood
