import ActualNativeOriginalCrossings
import ClusterOriginalUpper

/-! Actual finite critical-value cluster comparison on the original all-witness W.
The finite lower/handle quotient is an explicit remaining obligation. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.NativeFiniteClusterFlow
open NativeFiniteCluster NativeSuspensionFlow
open Set Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperEndExhaustion ProperStrongEndControl ActualProductConsumer
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperMorseSlabCrossing ProperJointHandles
open NativeRegularSlabProduct NativeCriticalAttachment NativeComparisonTransport
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open GlobalProperMorse BoundaryCompatibleSeed CappedGlobalMorse RegularSlabFields NativeFlow NativeBoundaryFlow
open scoped Manifold ContDiff ContinuousMap
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
section ClusterProperty
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
variable (U : TopologicalSpace.Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Constructed finite-fiber rounding, normalized suspension and whole upper
comparison. The original end restrictions must be regular at the selected
value. No interior uniqueness assumption and no crossing input occurs. -/
def HasJointFiniteClusterComparisons (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (ℓ : ℕ→ℝ) : Prop :=
  ∀(N : Set (CappedCylinder (U:Set P))) (j : ℕ)
    (F : JointFamily U g f₀ f₁ (ℓ j) (ℓ (j+1)) N)
    (c : ℝ), ℓ j<c → c<ℓ (j+1) →
    ∀_p : LevelCluster U g (ℓ j) (ℓ (j+1)) c,
    (∀x,f₀ x=c → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) →
    (∀x,f₁ x=c → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) →
    ∃T : ClusterScales U F c, ∃C : ClusterSuspension U T, ∃G : ClusterDynamics U C,
      ∃H : SublevelSpace T.rounded c ≃ₜ SublevelSpace g (c+T.b/4),
        H=G.roundedToOriginalUpper ∧
        Nonempty (SublevelSpace T.rounded c) ∧ Nonempty (SublevelSpace g (c+T.b/4)) ∧
        (∀x,(H x).val=(G.flow (x.val,0) 1).1) ∧
        (∀x,(H.symm x).val=(G.flow (x.val,1) (-1)).1) ∧
        (∀x,((H x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((H x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀x,((H.symm x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((H.symm x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀x,g x.val≤c-T.b/4-((Real.sqrt T.b/2)^2+T.b/20)/2 → (H x).val=x.val) ∧
        (∀x,g x.val≤c-T.b/4-((Real.sqrt T.b/2)^2+T.b/20)/2 → (H.symm x).val=x.val)
end ClusterProperty

theorem exists_actual_joint_handles_and_finite_cluster_comparisons
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M))
    (hc : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M),
      (U : Set ({p}ᶜ : Set M)).Nonempty ∧ Nonempty (U ≃ₜ Euclidean4) ∧
      (∃ d : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding d ∧
        d '' diskInterior 4 = (U : Set ({p}ᶜ : Set M)) ∧
        ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
          φ.source = (U : Set ({p}ᶜ : Set M)) ∧ φ.target = UnitCap Euclidean4) ∧
      ContractibleSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      ∃ (a : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (b : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((bottom (U : Set ({p}ᶜ : Set M))).comp a) (range (bottom (U : Set ({p}ᶜ : Set M)))))
        (S : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((top (U : Set ({p}ᶜ : Set M))).comp b) (range (top (U : Set ({p}ᶜ : Set M)))))
        (K : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M)))),
        a.comp (bottom (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id ({p}ᶜ : Set M) ∧
        b.comp (top (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id U ∧
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧ IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap a ∧ IsProperMap b ∧ IsProperMap R ∧ IsProperMap S ∧
        (∀ n, StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (K n) (K (n+1))) ∧
        letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
        letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
        letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
          (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace U;
        ∃ (g : CappedCylinder (U : Set ({p}ᶜ : Set M)) → ℝ)
          (f₀ : ({p}ᶜ : Set M) → ℝ) (f₁ : U → ℝ),
          ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g ∧
          IsProperMap g ∧ (∀ z,-3 < g z) ∧
          (∀ a : ℝ,IsCompact {z | g z≤a}) ∧
          (∀ z,IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z →
            IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
          (∀ K' : Set (CappedCylinder (U : Set ({p}ᶜ : Set M))),IsCompact K' →
            {z | z∈K' ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z}.Finite) ∧
          ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀ ∧ IsProperMap f₀ ∧
          (∀ x,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x →
            IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) ∧
          ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁ ∧ IsProperMap f₁ ∧
          (∀ x,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x →
            IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) ∧
          g ∘ bottom (U : Set ({p}ᶜ : Set M)) = f₀ ∧
          g ∘ top (U : Set ({p}ᶜ : Set M)) = f₁ ∧
          (∃ O : Set (CappedCylinder (U : Set ({p}ᶜ : Set M))),IsOpen O ∧
            ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary _ ⊆ O ∧
            ∀ z∈O,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
          (∃ NB NT : Set (CappedCylinder (U : Set ({p}ᶜ : Set M))),
            IsOpen NB ∧ IsOpen NT ∧
            range (bottom (U : Set ({p}ᶜ : Set M))) ⊆ NB ∧
            range (top (U : Set ({p}ᶜ : Set M))) ⊆ NT ∧
            EqOn g (bottomForm U f₀) NB ∧
            (∀ z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT) ∧
          ∃ (ℓ : ℕ → ℝ) (D : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M)))),
            StrictMono ℓ ∧ (∀ n : ℕ,(n:ℝ)<ℓ n) ∧
            (∀ n,D n={z | g z≤ℓ n}) ∧ (∀ n,K n⊆interior (D n)) ∧
            (∀ n,StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
              R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (D n) (D (n+1))) ∧
            (∀ n,
              (∀ z,g z=ℓ n → ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
              (∀ x,f₀ x=ℓ n → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) ∧
              (∀ x,f₁ x=ℓ n → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x)) ∧ HasSeparatedHandleCharts U g ∧ HasSlabHandles U g ℓ ∧
              (∀j,BottomMorseHalves U g f₀ (ℓ j) (ℓ (j+1)) ∧
                TopMorseHalves U g f₁ (ℓ j) (ℓ (j+1))) ∧ HasJointSlabHandles U g f₀ f₁ ℓ ∧
                (letI : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc;
                  HasAllNativeRegularSlabFields U g f₀ f₁ ∧
                    HasAllNativeRegularSlabDynamics U g f₀ f₁ ∧
                    HasAllNativeRegularSlabCompleteDynamics U g f₀ f₁ ∧
                    HasAllNativeRegularSlabProducts U g f₀ f₁ ∧
                    HasJointRoundedAttachments U g f₀ f₁ ℓ ∧
                    HasJointComparisonSuspensions U g f₀ f₁ ℓ ∧
                    HasJointOriginalUpperAttachments U g f₀ f₁ ℓ ∧
                    HasJointFiniteClusterComparisons U g f₀ f₁ ℓ) := by
  obtain ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,hab,hbt,hi,hj,ha,hb,hR,hS,hK,hd⟩ :=
    NativeSuspensionFlow.exists_actual_joint_handles_and_original_upper_attachments h p c hc
  refine ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,hab,hbt,hi,hj,ha,hb,hR,hS,hK,?_⟩
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  let : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U)
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
  let : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace U
  let : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
    (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.isManifold_capped U
  obtain ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular,hcharts,hslabs,hends,hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings,hsusp,hcross⟩ := hd
  have hcluster : HasJointFiniteClusterComparisons U g f₀ f₁ ℓ := by
    intro N j F t hut htv z hr₀ hr₁
    obtain ⟨T⟩ := exists_actual_cluster_scales U F t hut htv z hr₀ hr₁
    obtain ⟨C⟩ := exists_native_cluster_suspension U g f₀ f₁ hg hf₀ hf₁ D T z hpg hg₀ hg₁ hforms
    obtain ⟨G⟩ := exists_cluster_dynamics U C
    exact ⟨T,C,G,G.roundedToOriginalUpper,rfl,G.rounded_nonempty z,cluster_originalUpper_nonempty T z,
      G.roundedToOriginalUpper_point,G.roundedToOriginalUpper_inverse_point,
      G.roundedToOriginalUpper_ends,G.roundedToOriginalUpper_inverse_ends,
      G.roundedToOriginalUpper_deep,G.roundedToOriginalUpper_inverse_deep⟩
  exact ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular,hcharts,hslabs,hends,hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings,hsusp,hcross,hcluster⟩
end Poincare4D.NativeFiniteClusterFlow
