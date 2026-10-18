import OriginalHandleCrossing

/-! The unchanged original supplier now contains ACTUAL homeomorphisms from
its lower/handle attaching quotients onto the original upper sublevels,
under the same conditional isolated-band and original-end regularity. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.NativeSuspensionFlow
open Set Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperEndExhaustion ProperStrongEndControl ActualProductConsumer
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperMorseSlabCrossing ProperJointHandles
open NativeRegularSlabProduct NativeCriticalAttachment NativeComparisonTransport
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open GlobalProperMorse BoundaryCompatibleSeed CappedGlobalMorse RegularSlabFields NativeFlow NativeBoundaryFlow
open scoped Manifold ContDiff ContinuousMap
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
section ComparisonProperty
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
variable (U : TopologicalSpace.Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Output for every original joint chart and its already constructed rounded
attachment. Original isolated-band hypotheses remain antecedents, so shared
critical values are not silently ruled out by the original supplier. -/
def HasJointOriginalUpperAttachments (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (ℓ : ℕ→ℝ) : Prop :=
  ∀(N : Set (CappedCylinder (U:Set P))) (j : ℕ)
    (F : JointFamily U g f₀ f₁ (ℓ j) (ℓ (j+1)) N)
    (z : {x | g x∈Icc (ℓ j) (ℓ (j+1)) ∧ IsCriticalPointAt nativeModel g x})
    (a : ℝ) (T : InteriorRounding U g f₀ f₁ (F.interior.D z) (protectedEnds U F) a),
    (∀x,g x∈Icc (g z.val-a) (g z.val+a) → x=(F.interior.D z).p ∨ ¬IsCriticalPointAt nativeModel g x) →
    (∀x,f₀ x∈Icc (g z.val-a) (g z.val+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) →
    (∀x,f₁ x∈Icc (g z.val-a) (g z.val+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) →
    ∃ C:ComparisonSuspension U T, ∃ G:SuspensionDynamics U C,
      ∃ A:Handle.AdjunctionSpace (F.interior.k z) (5-F.interior.k z)
          (roundingAttaching (roundingChart (F.interior.D z)) T.q) ≃ₜ
          SublevelSpace g (g z.val+T.q.ε),
        A=T.attachment.trans G.roundedToOriginalUpper ∧
        (∀w,(A w).val∈range (bottom (U:Set P)) ↔
          ∃x:SublevelSpace g (g z.val-T.q.ε),x.val∈range (bottom (U:Set P)) ∧
            w=Handle.lower (roundingAttaching (roundingChart (F.interior.D z)) T.q) x) ∧
        (∀w,(A w).val∈range (top (U:Set P)) ↔
          ∃x:SublevelSpace g (g z.val-T.q.ε),x.val∈range (top (U:Set P)) ∧
            w=Handle.lower (roundingAttaching (roundingChart (F.interior.D z)) T.q) x)
end ComparisonProperty

theorem exists_actual_joint_handles_and_original_upper_attachments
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
                    HasJointOriginalUpperAttachments U g f₀ f₁ ℓ) := by
  obtain ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,hab,hbt,hi,hj,ha,hb,hR,hS,hK,hd⟩ :=
    NativeComparisonTransport.exists_actual_joint_handles_and_native_comparison_suspensions h p c hc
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
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular,hcharts,hslabs,hends,hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings,hsusp⟩ := hd
  have hcross : HasJointOriginalUpperAttachments U g f₀ f₁ ℓ := by
    intro N j F z a T hreg hr₀ hr₁
    obtain ⟨C⟩ := hsusp N j F z a T hreg hr₀ hr₁
    obtain ⟨G⟩ := exists_comparison_suspension_dynamics U C
    refine ⟨C,G,G.originalHandleAttachment,rfl,?_,?_⟩
    · intro w
      exact G.originalHandleAttachment_bottom (fun x hx=>Or.inl (Or.inl hx)) w
    · intro w
      exact G.originalHandleAttachment_top (fun x hx=>Or.inl (Or.inr hx)) w
  exact ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular,hcharts,hslabs,hends,hjoint,hfields,hdynamics,hcomplete,hproducts,hroundings,hsusp,hcross⟩
end Poincare4D.NativeSuspensionFlow
