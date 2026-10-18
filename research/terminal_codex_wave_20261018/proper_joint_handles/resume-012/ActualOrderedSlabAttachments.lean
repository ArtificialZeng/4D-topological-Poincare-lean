import OrderedSlabAttachment

noncomputable section
set_option autoImplicit false
namespace Poincare4D.OrderedInteriorSlabs
open NativeFiniteCluster NativeFiniteClusterFlow NativeSuspensionFlow
open Set Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperEndExhaustion ProperStrongEndControl ActualProductConsumer
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperMorseSlabCrossing ProperJointHandles
open NativeRegularSlabProduct NativeCriticalAttachment NativeComparisonTransport
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open GlobalProperMorse BoundaryCompatibleSeed CappedGlobalMorse RegularSlabFields NativeFlow NativeBoundaryFlow
open scoped Manifold ContDiff ContinuousMap
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
section OrderedProperty
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
variable (U : TopologicalSpace.Opens P)

/-- Arbitrary original regular endpoint slabs, with the genuine original end
regularity kept INSIDE the bounded property. The actual JointFamily, ordered
bands and recursive quotient are outputs, never caller certificates. -/
def HasOrderedInteriorSlabAttachments (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) : Prop :=
  ∃N : Set (CappedCylinder (U:Set P)),IsOpen N ∧
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary _⊆N ∧
    (∀x∈N,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) ∧
    ∀u v : ℝ,u<v →
    (∀x,g x=u→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) →
    (∀x,g x=v→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) →
    (∀x,f₀ x∈Icc u v→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) →
    (∀x,f₁ x∈Icc u v→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) →
    ∃F : JointFamily U g f₀ f₁ u v N,
    ∃D : OrderedSlabData U g f₀ f₁ u v N F,
    ∃hg : Continuous g,∃hsub : ∀t : ℝ,IsCompact {x | g x≤t},
    ∃H : D.model hg hsub ≃ₜ SublevelSpace g v,
      H=D.homeomorph hg hsub ∧
      (Nonempty (D.model hg hsub) ↔ Nonempty (SublevelSpace g v)) ∧
      (∀z,((H z).val∈range (bottom (U:Set P)) ↔
        ∃x : SublevelSpace g u,x.val∈range (bottom (U:Set P)) ∧ z=D.originalLower hg hsub x) ∧
        ((H z).val∈range (top (U:Set P)) ↔
        ∃x : SublevelSpace g u,x.val∈range (top (U:Set P)) ∧ z=D.originalLower hg hsub x)) ∧
      ∃d : ℝ,d<u ∧
        (∀x : SublevelSpace g u,g x.val≤d→(H (D.originalLower hg hsub x)).val=x.val) ∧
        (∀z : SublevelSpace g v,g z.val≤d→
          ∃hx : g z.val≤u,H.symm z=D.originalLower hg hsub ⟨z.val,hx⟩)
end OrderedProperty

theorem exists_actual_joint_handles_and_ordered_slab_attachments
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
                    HasJointFiniteClusterComparisons U g f₀ f₁ ℓ ∧
                    HasJointFiniteClusterAttachments U g f₀ f₁ ℓ ∧
                    HasOrderedInteriorSlabAttachments U g f₀ f₁) := by
  obtain ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,hab,hbt,hi,hj,ha,hb,hR,hS,hK,hd⟩ :=
    exists_actual_joint_handles_and_finite_cluster_attachments h p c hc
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
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular,hcharts,hslabs,hends,hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings,hsusp,hcross,hcluster,hattach⟩ := hd
  have hordered : HasOrderedInteriorSlabAttachments U g f₀ f₁ := by
    obtain ⟨N,hN,hbN,hNC⟩ := hbd
    refine ⟨N,hN,hbN,hNC,?_⟩
    intro u v huv hu hv he₀ he₁
    obtain ⟨NB,NT,hNB,hNT,hBN,hTN,hBform,hTmem,hTform⟩ := hforms
    obtain ⟨F⟩ := exists_joint_family U g hg hgm hsub hfinite
      f₀ hf₀ hp₀ hm₀ f₁ hf₁ hp₁ hm₁ N hN hbN hNC
      NB NT hNB hNT hBN hTN hBform hTform u v hu hv
      (fun x hx=>he₀ x (hx.symm ▸ ⟨le_rfl,huv.le⟩))
      (fun x hx=>he₀ x (hx.symm ▸ ⟨huv.le,le_rfl⟩))
      (fun x hx=>he₁ x (hx.symm ▸ ⟨le_rfl,huv.le⟩))
      (fun x hx=>he₁ x (hx.symm ▸ ⟨huv.le,le_rfl⟩))
    obtain ⟨E⟩ := exists_ordered_slab_data U g f₀ f₁ hg hf₀ hf₁ D hpg hg₀ hg₁
      ⟨NB,NT,hNB,hNT,hBN,hTN,hBform,hTmem,hTform⟩ hproducts F huv ⟨hu,hv⟩ he₀ he₁
    exact ⟨F,E,hg.continuous,hsub,E.homeomorph hg.continuous hsub,rfl,
      E.model_nonempty_iff hg.continuous hsub,E.homeomorph_ends hg.continuous hsub,
      (E.terminal hg.continuous hsub).depth,(E.terminal hg.continuous hsub).depth_lt,
      E.deep_fixed hg.continuous hsub,E.inverse_deep hg.continuous hsub⟩
  exact ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular,hcharts,hslabs,hends,hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings,hsusp,hcross,hcluster,hattach,hordered⟩
end Poincare4D.OrderedInteriorSlabs
