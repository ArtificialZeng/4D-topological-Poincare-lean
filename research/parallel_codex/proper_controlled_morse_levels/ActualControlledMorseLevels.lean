import ControlledMorseLevels

/-! Actual global proper Morse data on ONE original capped cobordism.
The compatible puncture smoothing is explicit; its existence is not supplied
by this construction. Both strong deformations and their exhaustion survive. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ControlledMorseLevels
open Set Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperEndExhaustion ProperStrongEndControl ActualProductConsumer
open GlobalProperMorse BoundaryCompatibleSeed CappedGlobalMorse
open scoped Manifold ContDiff ContinuousMap
universe u

/-- From the original homotopy sphere and an explicitly compatible puncture
smoothing, construct one common-regular controlled sublevel exhaustion of the SAME
actual Morse function and capped W. No regular-value sequence is assumed. -/
theorem exists_actual_controlled_morse_sublevels
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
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
            ∀ n,
              (∀ z,g z=ℓ n → ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
              (∀ x,f₀ x=ℓ n → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) ∧
              (∀ x,f₁ x=ℓ n → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) := by
  obtain ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,hab,hbt,hi,hj,ha,hb,hR,hS,hK,hd⟩ :=
    CappedGlobalMorse.exists_actual_global_morse_cobordism h p c hc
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
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  obtain ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,hg₀,hg₁,hbd,hforms⟩ := hd
  obtain ⟨ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular⟩ :=
    exists_capped_common_regular_controlled_levels U
      R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap K hK
      hg hpg hsub hfinite hf₀ hp₀ hm₀ hf₁ hp₁ hm₁
  exact ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,
    hg₀,hg₁,hbd,hforms,ℓ,D,hℓ,hcofinal,hD,hKD,hcontrol,hregular⟩

end Poincare4D.ControlledMorseLevels
