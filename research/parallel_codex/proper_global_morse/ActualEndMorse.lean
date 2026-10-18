import GlobalProperMorse
import ActualStrongEndControl
import ActualWPackage
import CappedBoundary

/-! Two genuine global Morse approximations on BOTH complete ends of ONE
actual capped W. The compatible puncture atlas is explicit. The actual cap,
strong deformations, and their controlling exhaustion are retained, while W
itself always has its genuine manifold-with-boundary structure. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.GlobalProperMorse
open Set Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperEndExhaustion ProperStrongEndControl ActualProductConsumer
open scoped Manifold ContDiff ContinuousMap
universe u

/-- Original h,p and an explicitly compatible puncture smoothing construct
one actual U,W, a global smooth proper seed on W and two full end Morse
functions, each uniformly within one of that SAME seed's end restriction.
No Morse, seed, properness or geometric end data are supplied as inputs. -/
theorem exists_actual_both_end_morse_approximations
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
        ∃ (f : CappedCylinder (U : Set ({p}ᶜ : Set M)) → ℝ)
          (f₀ : ({p}ᶜ : Set M) → ℝ) (f₁ : U → ℝ),
          ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f ∧
          (∀ x,0≤f x) ∧ IsProperMap f ∧
          ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀ ∧ IsProperMap f₀ ∧
          (∀ x,dist (f₀ x) (f (bottom (U : Set ({p}ᶜ : Set M)) x))<1) ∧
          (∀ x,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x →
            IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) ∧
          ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁ ∧ IsProperMap f₁ ∧
          (∀ x,dist (f₁ x) (f (top (U : Set ({p}ᶜ : Set M)) x))<1) ∧
          (∀ x,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x →
            IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) := by
  obtain ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,hab,hbt,hi,hj,ha,hb,hR,hS,hK⟩ :=
    exists_actual_strong_controlled_ends h p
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
  let : LocallyCompactSpace ({p}ᶜ : Set M) := ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : LocallyCompactSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) := (isOpen_capped U.isOpen).locallyCompactSpace
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  obtain ⟨f,hf,hn,hp,_⟩ := ProperSmoothExhaustion.exists_nonnegative_smooth_proper I
    (M := CappedCylinder (U : Set ({p}ᶜ : Set M)))
  have hbottom : ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (bottom (U : Set ({p}ᶜ : Set M))) := by
    apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
    exact contMDiff_id.prodMk contMDiff_const
  have htop : ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (top (U : Set ({p}ᶜ : Set M))) := by
    apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
    exact contMDiff_subtype_val.prodMk contMDiff_const
  obtain ⟨f₀,hf₀,hp₀,hclose₀,hm₀⟩ := exists_global_proper_morse_near (hf.comp hbottom) (hp.comp hi)
  obtain ⟨f₁,hf₁,hp₁,hclose₁,hm₁⟩ := exists_global_proper_morse_near (hf.comp htop) (hp.comp hj)
  exact ⟨f,f₀,f₁,hf,hn,hp,hf₀,hp₀,hclose₀,hm₀,hf₁,hp₁,hclose₁,hm₁⟩

end Poincare4D.GlobalProperMorse
