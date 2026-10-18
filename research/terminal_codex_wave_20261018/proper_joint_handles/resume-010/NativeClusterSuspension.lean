import NativeClusterFields
import NativeSuspensionFields

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open NativeComparisonTransport ProperJointHandles
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism BoundaryCompatibleSeed NativeCriticalAttachment ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
theorem ClusterScales.parameter_derivative
    {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} (T : ClusterScales U F c)
    (x : CappedCylinder (U:Set P)) (s : ℝ) :
    HasDerivAt (fun t=>T.family t x) (g x-T.rounded x-T.b/4) s := by
  have he : (fun t=>T.family t x)=
      (fun t=>T.rounded x-c+t*(g x-T.rounded x-T.b/4)) := by
    funext t
    dsimp [ClusterScales.family]
    ring
  rw [he]
  have hh := (hasDerivAt_const s (T.rounded x-c)).add
    ((hasDerivAt_id s).mul_const (g x-T.rounded x-T.b/4))
  convert hh using 1
  · funext t
    dsimp only [Pi.add_apply,id_eq]
  · ring

/-- Constructed input to native suspension integration on W x R. Both the
actual normalized family and all three cutoffs are retained. This asserts
no integral curve, transport, or upper-sublevel homeomorphism. -/
structure ClusterSuspension
    {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} (T : ClusterScales U F c) where
  family_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
    (fun z : CappedCylinder (U:Set P)×ℝ=>T.family z.2 z.1)
  normalized : SpatialFamilyField U
    (fun z=>T.family z.2 z.1)
    {z | |T.family z.2 z.1|≤2*(T.b/200) ∧ z.2∈Icc 0 1}
  χ : CappedCylinder (U:Set P)×ℝ→ℝ
  ρ : CappedCylinder (U:Set P)×ℝ→ℝ
  χ_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ χ
  ρ_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ ρ
  χ_bounds : ∀z,χ z∈Icc 0 1
  ρ_bounds : ∀z,ρ z∈Icc 0 1
  χ_compact : IsCompact (tsupport χ)
  ρ_compact : IsCompact (tsupport ρ)
  χ_one : ∀z,|T.family z.2 z.1|≤2*(T.b/200) → z.2∈Icc 0 1 → χ z=1
  active : Set (CappedCylinder (U:Set P))
  active_eq : active=Prod.fst '' tsupport χ
  active_compact : IsCompact active
  ρ_one : ∀z,z.1∈active→z.2∈Icc (-1:ℝ) 2→ρ z=1
  Z : (z:CappedCylinder (U:Set P)×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z
  point_formula : ∀z,Z z=(χ z • ((g z.1-T.rounded z.1-(T.b/4)) •
    normalized.V z),ρ z*temporalCutoff z.2)
  smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
    (fun z=>(⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _))
  compact_support : IsCompact (tsupport Z)
  tangent_ends : ∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 (Z z).1 : ℝ)=0
  level_rate_zero : ∀z,|T.family z.2 z.1|≤2*(T.b/200) → z.2∈Icc 0 1 →
    (mfderiv (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ)
      (fun y=>T.family y.2 y.1) z (Z z) : ℝ)=0
  time_bounds : ∀z,(Z z).2∈Icc (0:ℝ) 1
  time_unit_active : ∀z,z.1∈active→z.2∈Icc 0 1→(Z z).2=1
  spatial_zero_outside : ∀z,z.1∉active→(Z z).1=0
  spatial_zero_deep : ∀z,g z.1≤c-(T.b/4)-((Real.sqrt T.b/2)^2+(T.b/20))/2 → z.2∈Icc (-1:ℝ) 2→(Z z).1=0

/-- The actual compact native suspension for the unchanged comparison.
The normalized family is proved above; the spatial, temporal and active-set
cutoffs are constructed here. The terminal missing step is its native flow. -/
theorem exists_native_cluster_suspension
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (exhaustion : CompactExhaustion (CappedCylinder (U:Set P)))
    {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} (T : ClusterScales U F c)
    (p : LevelCluster U g u v c) (hpg : IsProperMap g)
    (hg₀ : g∘bottom (U:Set P)=f₀) (hg₁ : g∘top (U:Set P)=f₁)
    (hforms : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT) :
    Nonempty (ClusterSuspension U T) := by
  obtain ⟨V⟩ := exists_native_cluster_family_field U g f₀ f₁ hg hf₀ hf₁ exhaustion T p hpg hg₀ hg₁ hforms
  let W := CappedCylinder (U:Set P)
  let F : W×ℝ→ℝ := fun z=>T.family z.2 z.1
  let K : Set (W×ℝ) := {z | |F z|≤2*(T.b/200) ∧ z.2∈Icc 0 1}
  let Deep : Set W := {x | g x≤c-(T.b/4)-((Real.sqrt T.b/2)^2+(T.b/20))/2}
  let D01 := Deep ×ˢ Icc (-1:ℝ) 2
  let : SigmaCompactSpace W := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨exhaustion,exhaustion.isCompact,exhaustion.iUnion_eq⟩
  have hD : IsClosed Deep := isClosed_le hg.continuous continuous_const
  have hKD : K⊆D01ᶜ := by
    intro z hz hdeep
    exact (not_le_of_gt ((T.deep p hdeep.1).1 z.2 hz.2)) hz.1
  obtain ⟨χ,hχsm,hχbounds,hχone,hχcompact,hχsub⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) K D01ᶜ (T.compact_strip p hg hpg) (hD.prod isClosed_Icc).isOpen_compl hKD
  let A : Set W := Prod.fst '' tsupport χ
  have hAc : IsCompact A := hχcompact.image continuous_fst
  obtain ⟨ρ,hρsm,hρbounds,hρone,hρcompact,_hρsub⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) (A ×ˢ Icc (-1:ℝ) 2) univ
    (hAc.prod isCompact_Icc) isOpen_univ (subset_univ _)
  let dt : W×ℝ→ℝ := fun z=>g z.1-T.rounded z.1-(T.b/4)
  have hdt : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ dt :=
    ((hg.comp (contMDiff_fst (N:=ℝ))).sub
      ((T.smooth_rounded hg).comp (contMDiff_fst (N:=ℝ)))).sub contMDiff_const
  let Z : (z:W×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z :=
    fun z=>(χ z • (dt z • V.V z),ρ z*temporalCutoff z.2)
  have hZsm : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z=>(⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) := by
    simpa only [mul_smul] using suspension_field_smooth nativeModel V.V V.lift_smooth
      (fun z=>χ z*dt z) (fun z=>ρ z*temporalCutoff z.2) (hχsm.mul hdt)
      (hρsm.mul (temporalCutoff_smooth.comp (contMDiff_snd (M:=W))))
  have hχout : ∀z:W×ℝ,z.1∉A→χ z=0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hz ⟨z,h,rfl⟩
  have hKA : ∀z∈K,z.1∈A := by
    intro z hz
    refine ⟨z,subset_closure ?_,rfl⟩
    change χ z≠0
    rw [hχone z hz]
    exact one_ne_zero
  have hρunit : ∀z:W×ℝ,z.1∈A→z.2∈Icc 0 1→ρ z*temporalCutoff z.2=1 := by
    intro z hz hs
    rw [hρone z ⟨hz,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩,temporalCutoff_one hs,one_mul]
  refine ⟨{
    family_smooth := T.smooth_family hg
    normalized := V
    χ := χ
    ρ := ρ
    χ_smooth := hχsm
    ρ_smooth := hρsm
    χ_bounds := hχbounds
    ρ_bounds := hρbounds
    χ_compact := hχcompact
    ρ_compact := hρcompact
    χ_one := fun z hz hs=>hχone z ⟨hz,hs⟩
    active := A
    active_eq := rfl
    active_compact := hAc
    ρ_one := fun z hz hs=>hρone z ⟨hz,hs⟩
    Z := Z
    point_formula := fun _=>rfl
    smooth := hZsm
    compact_support := suspension_support_compact V.V dt χ ρ hχcompact hρcompact
    tangent_ends := ?_
    level_rate_zero := ?_
    time_bounds := ?_
    time_unit_active := hρunit
    spatial_zero_outside := ?_
    spatial_zero_deep := ?_ }⟩
  · intro z hz
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 (χ z • (dt z • V.V z)) : ℝ)=0
    rw [map_smul,map_smul,V.tangent_ends z hz,smul_zero,smul_zero]
  · intro z hz hs
    have hkz : z∈K := ⟨hz,hs⟩
    have hr : NormedSpace.fromTangentSpace (F z)
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (dt z • V.V z)) = -dt z := by
      rw [map_smul,map_smul]
      have hn : NormedSpace.fromTangentSpace (F z)
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (V.V z))=-1 := V.rate z hkz
      rw [hn,smul_eq_mul,mul_neg_one]
    change (mfderiv (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z
      (χ z • (dt z • V.V z),ρ z*temporalCutoff z.2) : ℝ)=0
    rw [hχone z hkz,one_smul,hρunit z (hKA z hkz) hs]
    exact (joint_rate nativeModel F (T.smooth_family hg) z (dt z)
      (T.parameter_derivative U z.1 z.2) (dt z • V.V z) 1).trans
        (by rw [hr,one_mul,neg_add_cancel]; rfl)
  · intro z
    exact ⟨mul_nonneg (hρbounds z).1 (temporalCutoff_bounds z.2).1,
      (mul_le_of_le_one_left (temporalCutoff_bounds z.2).1 (hρbounds z).2).trans
        (temporalCutoff_bounds z.2).2⟩
  · intro z hz
    change χ z • (dt z • V.V z)=0
    rw [hχout z hz,zero_smul]
  · intro z hz hs
    have hχzero : χ z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hχsub h ⟨hz,hs⟩)
    change χ z • (dt z • V.V z)=0
    rw [hχzero,zero_smul]
end Poincare4D.NativeFiniteCluster
