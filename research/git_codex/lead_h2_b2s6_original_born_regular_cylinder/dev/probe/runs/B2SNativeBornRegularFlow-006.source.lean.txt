import B2SNativeBornCylinderCore
import NativeGradientFlowModel
import NativeSmoothRegularFlow

noncomputable section
set_option autoImplicit false
open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S

-- Finite bump-covering argument from DifferentialGeometry.Topology.Manifold.BoundaryVectorField.
private theorem exists_contMDiff_cutoff_near_compact
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    {T W : Set M} (hT : IsCompact T) (hW : IsOpen W) (hTW : T ⊆ W) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ W ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      ∃ Q, IsOpen Q ∧ T ⊆ Q ∧ Set.EqOn η (fun _ => 1) Q := by
  classical
  have hbumps (p : T) : ∃ f : SmoothBumpFunction I (p : M), tsupport f ⊆ W := by
    obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (p : M)).mem_iff.mp
      (hW.mem_nhds (hTW p.property))
    exact ⟨f, hf⟩
  choose f hf using hbumps
  let Q : T → Set M := fun p => interior {y | f p y = 1}
  have hpQ (p : T) : (p : M) ∈ Q p := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (f p).eventuallyEq_one
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover Q (fun _ => isOpen_interior)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpQ ⟨p, hp⟩⟩)
  let ι := {p : T // p ∈ s}
  let U : Set M := ⋃ i : ι, Q i.val
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_interior
  have hTU : T ⊆ U := by
    intro p hp
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact Set.mem_iUnion.mpr ⟨⟨q, hqs⟩, hpq⟩
  let fs : SmoothBumpCovering ι I M U :=
    { c := fun i => i.val.val
      toFun := fun i => f i.val
      c_mem' := fun i => Set.mem_iUnion.mpr ⟨i, hpQ i.val⟩
      locallyFinite' := locallyFinite_of_finite _
      eventuallyEq_one' := by
        intro y hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        refine ⟨i, ?_⟩
        filter_upwards [isOpen_interior.mem_nhds hi] with z hz
        exact (interior_subset (s := {y | f i.val y = 1}) hz) }
  let ρ := fs.toSmoothPartitionOfUnity
  let η : M → ℝ := fun y => ∑ i : ι, ρ i y
  have hη : ContMDiff I 𝓘(ℝ) ∞ η :=
    ContMDiff.sum fun i _ => (ρ i).contMDiff
  let K : Set M := ⋃ i : ι, tsupport (ρ i)
  have hρc (i : ι) : HasCompactSupport (ρ i) :=
    (f i.val).hasCompactSupport.mono (fs.support_toSmoothPartitionOfUnity_subset i)
  have hK : IsCompact K := isCompact_iUnion fun i => (hρc i).isCompact
  have hηK : tsupport η ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hn
    have hz (i : ι) : ρ i y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩))
    exact hy (by simp only [η, hz, Finset.sum_const_zero])
  have hKW : K ⊆ W := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact hf i.val ((closure_mono (fs.support_toSmoothPartitionOfUnity_subset i)) hi)
  refine ⟨η, hη, hK.of_isClosed_subset (isClosed_tsupport η) hηK,
    hηK.trans hKW, ?_, U, hU, hTU, ?_⟩
  · intro y
    constructor
    · simpa only [η, finsum_eq_sum_of_fintype] using ρ.sum_nonneg y
    · simpa only [η, finsum_eq_sum_of_fintype] using ρ.sum_le_one y
  · intro y hy
    simpa only [η, finsum_eq_sum_of_fintype] using ρ.sum_eq_one hy

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open DifferentialGeometry.Analysis.ODE

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

local notation "p" => e (axis B.localBirth.r)

def bornRegularRegion (F : NativeBirthField B O) : Set (W U) :=
  nativeModel.interior (W U) ∩
    ((interior Z.carrier \ closure D.N) ∩ {x | dfV fiveModel B.f F.V x < 0})

omit [T2Space P] in
theorem bornRate_smooth (F : NativeBirthField B O) :
    ContMDiff fiveModel IR ∞ (dfV fiveModel B.f F.V) := by
  have hB : ContMDiff fiveModel IR ∞ B.f :=
    B.smooth.comp (modelChange U).symm.contMDiff
  have hV : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,F.V x⟩ : TangentBundle fiveModel (W U))) := F.smooth
  have hD : ContMDiff fiveModel.tangent (𝓘(ℝ,ℝ)).tangent ∞ (tangentMap fiveModel IR B.f) :=
    hB.contMDiff_tangentMap (by simp)
  have hT := (tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).contMDiff
  let : ChartedSpace (ModelProd ℝ ℝ) (ModelProd ℝ ℝ) := chartedSpaceSelf _
  have hproj : ContMDiff (ModelWithCorners.prod IR IR) IR ∞
      (fun v : ModelProd ℝ ℝ => v.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_snd : ContDiff ℝ ∞ (fun v : ℝ × ℝ => v.2)).contMDiff
  exact hproj.comp (hT.comp (hD.comp hV))

omit [T2Space P] in
theorem isOpen_bornRegularRegion (F : NativeBirthField B O) : IsOpen (bornRegularRegion F) :=
  (nativeModel.isOpen_interior (n := ∞) (by simp)).inter
    ((isOpen_interior.sdiff isClosed_closure).inter
      (isOpen_lt (bornRate_smooth F).continuous continuous_const))

/-- A compactly supported realization of the normalized born field near a prescribed tube. -/
structure NativeBornTubeFlow (F : NativeBirthField B O) (T : Set (W U)) where
  region : Set (W U)
  open_region : IsOpen region
  tube_in : T ⊆ region
  region_in : region ⊆ bornRegularRegion F
  field : (x : W U) → TangentSpace fiveModel x
  smooth_field : ContMDiff fiveModel fiveModel.tangent ∞
    (fun x => (⟨x,field x⟩ : TangentBundle fiveModel (W U)))
  field_eq : ∀ x ∈ region, field x = bornUnitField F x
  compact_support : IsCompact (tsupport field)
  support_in : tsupport field ⊆ bornRegularRegion F
  flow : (W U) → ℝ → W U
  zero : ∀ x, flow x 0 = x
  integral : ∀ x, IsMIntegralCurve (flow x) field
  native_integral : ∀ x, IsMIntegralCurve (flow x) (toNativeField field)
  add : ∀ x s t, flow x (t+s) = flow (flow x s) t
  smooth : ContMDiff (ModelWithCorners.prod IR nativeModel) nativeModel ∞
    (fun q : ℝ × W U => flow q.2 q.1)
  stationary : ∀ x ∉ tsupport field, ∀ t, flow x t = x

theorem exists_nativeBornTubeFlow_in (F : NativeBirthField B O) {T Ω : Set (W U)}
    (hT : IsCompact T) (hΩ : IsOpen Ω) (hTΩ : T ⊆ Ω) (hΩR : Ω ⊆ bornRegularRegion F) :
    ∃ G : NativeBornTubeFlow F T, tsupport G.field ⊆ Ω := by
  let R := bornRegularRegion F
  obtain ⟨χ,hχ,hχc,hχΩ,_,Q,hQ,hTQ,hχ1⟩ :=
    exists_contMDiff_cutoff_near_compact (I := fiveModel) hT hΩ hTΩ
  have hχR := hχΩ.trans hΩR
  let α : W U → ℝ := fun x => χ x * (-dfV fiveModel B.f F.V x)⁻¹
  have hα : ContMDiff fiveModel IR ∞ α := by
    intro x
    by_cases hx : x ∈ R
    · have hn : -dfV fiveModel B.f F.V x ≠ 0 := (neg_pos.mpr hx.2.2).ne'
      exact (hχ x).mul ((bornRate_smooth F x).neg.inv₀ hn)
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds
        (show x ∉ tsupport χ from fun h => hx (hχR h))] with y hy
      simp [α, image_eq_zero_of_notMem_tsupport hy]
  let X : (x : W U) → TangentSpace fiveModel x := fun x => α x • F.V x
  have hX : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle fiveModel (W U))) := hα.smul_section F.smooth
  have hXs : tsupport X ⊆ tsupport χ := by
    apply closure_mono
    intro x hx hχ0
    exact hx (by simp only [X, α, hχ0, zero_mul, zero_smul]; rfl)
  have hXR := hXs.trans hχR
  have hXc : IsCompact (tsupport X) := hχc.isCompact.of_isClosed_subset isClosed_closure hXs
  have hQX (x : W U) (hx : x ∈ Q) : X x = bornUnitField F x := by
    simp [X, α, bornUnitField, hχ1 hx]
  have hQR : Q ⊆ R := by
    intro x hx
    apply hχR
    apply subset_closure
    change χ x ≠ 0
    rw [show χ x = 1 from hχ1 hx]
    exact one_ne_zero
  have htan : TangentToEnds U (toNativeField X) := by
    intro x hx
    have hb : nativeModel.IsBoundaryPoint x := by
      change x ∈ nativeModel.boundary (W U)
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4)]
      exact hx
    have hnot : x ∉ tsupport X := fun hs =>
      ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hXR hs).1) hb
    have hz : X x = 0 := by
      by_contra hn
      exact hnot (subset_closure hn)
    have h0 : toNativeField X x = 0 := by
      unfold toNativeField
      rw [hz]
      exact (mfderiv fiveModel nativeModel (modelChange U).symm x).map_zero
    rw [h0]
    change (mfderiv nativeModel IR (BoundaryCompatibleSeed.height U) x) 0 = 0
    exact (mfderiv nativeModel IR (BoundaryCompatibleSeed.height U) x).map_zero
  have hc := toNativeField_compact X hXc
  have hf := exists_capped_complete_solution_family U (toNativeField X)
    (toNativeField_smooth X hX) htan hc
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,_,hfix⟩ :=
    exists_smooth_native_complete_family U (toNativeField X) hc hf
  refine ⟨⟨Q,hQ,hTQ,hQR,X,hX,hQX,hXc,hXR,Φ,hzero,?_,hcurve,hadd,hsm,?_⟩,hXs.trans hχΩ⟩
  · exact fun x => integralCurve_five_of_native X (Φ x) (hcurve x)
  · intro x hx t
    apply hfix x _ t
    apply fun h => hx (closure_mono (fun y hy => ?_) h)
    intro hz
    apply hy
    unfold toNativeField
    rw [hz]
    exact (mfderiv fiveModel nativeModel (modelChange U).symm y).map_zero

theorem exists_nativeBornTubeFlow (F : NativeBirthField B O) {T : Set (W U)}
    (hT : IsCompact T) (hTR : T ⊆ bornRegularRegion F) :
    Nonempty (NativeBornTubeFlow F T) := by
  obtain ⟨G,_⟩ := exists_nativeBornTubeFlow_in F hT (isOpen_bornRegularRegion F) hTR
    (Subset.rfl)
  exact ⟨G⟩

variable {F : NativeBirthField B O} {T : Set (W U)}

omit [T2Space P] in
theorem NativeBornTubeFlow.level_of_stays (G : NativeBornTubeFlow F T)
    {x : W U} {t : ℝ} (ht : 0 ≤ t)
    (hstays : ∀ s ∈ Icc 0 t, G.flow x s ∈ G.region) :
    B.f (G.flow x t) = B.f x - t := by
  have hfive : ContMDiff fiveModel IR ∞ B.f := B.smooth.comp (modelChange U).symm.contMDiff
  have hr (y : W U) (hy : y ∈ G.region) : dfV fiveModel B.f G.field y = -1 := by
    unfold dfV
    rw [G.field_eq y hy]
    exact bornUnitField_rate F (G.region_in hy).2.2
  simpa only [G.zero] using
    f_eq_sub_of_integralCurve_on_set B.f hfive G.field G.region hr (G.integral x) ht hstays

theorem NativeBornTubeFlow.eq_core (G : NativeBornTubeFlow F T) {ε δ : ℝ}
    (hδ : 0 < δ) (wh : ∀ t ∈ Ioo (-δ) δ, 0 < ε+t ∧ √(2*(ε+t)) < F.low.r₀)
    (hT : ∀ t ∈ Ioo (-δ) δ, ∀ z : Circle, bornCylinder F ε (t,z) ∈ T) (z : Circle) :
    EqOn (fun t => G.flow (bornAttachingCircle F ε z) t)
      (fun t => bornCylinder F ε (t,z)) (Ioo (-δ) δ) := by
  have hC : IsMIntegralCurveOn (fun t => bornCylinder F ε (t,z)) G.field (Ioo (-δ) δ) := by
    intro t ht
    have h := bornCylinder_integral F ε t z (wh t ht).1 (wh t ht).2
    rw [G.field_eq _ (G.tube_in (hT t ht z))]
    exact h.hasMFDerivWithinAt
  have hint (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      fiveModel.IsInteriorPoint (bornCylinder F ε (t,z)) := by
    have hn := (G.region_in (G.tube_in (hT t ht z))).1
    exact (((modelChange U).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).mp hn
  have h0 : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff h0 hint
    (G.smooth_field.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hC
    ((G.integral (bornAttachingCircle F ε z)).isMIntegralCurveOn _)
    (by rw [G.zero]; exact bornCylinder_zero F ε z)
  exact h.symm

end Poincare4D.B2S
