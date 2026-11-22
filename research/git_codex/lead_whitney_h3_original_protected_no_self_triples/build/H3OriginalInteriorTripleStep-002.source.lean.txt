import H3OriginalNoTriplesRaw
import FiniteTripleExclusionFinal
import RelativeReplacementComposition

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion
open Poincare4D.ActualImmersionSelfPairs
open Poincare4D.ActualFiniteTripleExclusion
open Poincare4D.ActualNativeWhitneyInteriorSelfTrans (native_selfTransverse_open_inclusion_iff)

namespace Poincare4D.H3.OriginalImmersedLens

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Apply the actual triple solver inside the open ambient interior and
compose there with the incoming homotopy. Both compact perturbation
supports stay inside the same allowed source region. -/
theorem finite_triple_exclusion_after_interior_replacement
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {δ β : ℂ → X} (hδ : Continuous δ) (hd : ContMDiff IPlane JFour ∞ β)
    (hint : ∀ z, JFour.IsInteriorPoint (β z)) {S U : Set ℂ}
    (hS : IsCompact S) (hU : IsOpen U)
    (hRank : ∀ z ∈ S, Injective (mfderiv IPlane JFour β z))
    (hTrans : NativeSelfTransverse β S) (hProtected : InjOn β (S \ U))
    (hIncoming : InteriorReplacement δ β U) :
    ∃ γ : ℂ → X, ContMDiff IPlane JFour ∞ γ ∧
      (∀ z, JFour.IsInteriorPoint (γ z)) ∧
      (∀ z ∈ S, Injective (mfderiv IPlane JFour γ z)) ∧
      NativeSelfTransverse γ S ∧ selfTriples γ S = ∅ ∧
      (selfPairs γ S).Finite ∧ ActualPairInvolution γ S ∧ (doublePointImages γ S).Finite ∧
      InteriorReplacement δ γ U := by
  obtain ⟨J,hJ,hJU,hGerm,L,hEnds,hInterior,hFix⟩ := hIncoming
  let Ω : Opens X := ⟨{x | JFour.IsInteriorPoint x}, JFour.isOpen_interior (n:=∞) (by simp)⟩
  let inc : Ω → X := Subtype.val
  let f : ℂ → Ω := fun z => ⟨β z,hint z⟩
  have hδI (z : ℂ) : JFour.IsInteriorPoint (δ z) :=
    (hEnds z).1 ▸ hInterior (0,z)
  let f₀ : ℂ → Ω := fun z => ⟨δ z,hδI z⟩
  have hInc : ContMDiff JFour JFour ∞ inc := contMDiff_subtype_val (U := Ω)
  have hLocal : IsLocalDiffeomorph JFour JFour ∞ inc :=
    DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  have hf : ContMDiff IPlane JFour ∞ f := by
    intro z
    exact (ContMDiffAt.subtypeVal_comp_iff Ω f z).mp hd.contMDiffAt
  have hfRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour f z) := by
    have hr := hRank z hz
    change Injective (mfderiv IPlane JFour (inc ∘ f) z) at hr
    rw [mfderiv_comp z (hInc.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hr
    intro v w he
    exact hr (congrArg (mfderiv JFour JFour inc (f z)) he)
  have hfInterior (z : ℂ) : JFour.IsInteriorPoint (f z) :=
    JFour.isInteriorPoint_iff_isInteriorPoint_val.mpr (f z).property
  have hfTrans := (native_selfTransverse_open_inclusion_iff Ω f hf S).mp hTrans
  have hfProtect : InjOn f (S \ U) :=
    fun _ hx _ hy he => hProtected hx hy (congrArg inc he)
  obtain ⟨g,hg,hgRank,_,hgTrans,hgRep,hNone,hPairs,hSwap,_⟩ :=
    finiteTripleExclusionTarget_holds Ω f hf S U hS hU hfRank
      (fun z _ => hfInterior z) hfTrans hfProtect
  let L₀ : C(unitInterval × ℂ,Ω) :=
    ⟨fun p => ⟨L p,hInterior p⟩, L.continuous.subtype_mk _⟩
  have hf₀ : Continuous f₀ := hδ.subtype_mk _
  have hFirst : RelativeReplacement f₀ f U := by
    refine ⟨hf.continuous,J,hJ,hJU,?_,L₀,?_,?_⟩
    · intro z hz
      filter_upwards [hGerm z hz] with w hw
      exact Subtype.ext hw
    · intro z
      exact ⟨Subtype.ext (hEnds z).1,Subtype.ext (hEnds z).2⟩
    · intro t z hz
      exact Subtype.ext (hFix t z hz)
  have hJoined := relativeReplacement_trans hf₀ hFirst hgRep
  rw [union_self] at hJoined
  obtain ⟨_,A,hA,hAU,hAGerm,G,hGEnds,hGFix⟩ := hJoined
  let γ := inc ∘ g
  have hγRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour γ z) := by
    rw [mfderiv_comp z (hInc.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact (hLocal.isInvertible_mfderiv (by simp) (g z)).injective.comp (hgRank z hz)
  have hPairEq : selfPairs γ S = selfPairs g S := by
    ext p
    change (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ inc (g p.1) = inc (g p.2)) ↔ _
    exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right
      (fun _ => ⟨Subtype.ext,congrArg inc⟩)))
  have hTripleEq : selfTriples γ S = selfTriples g S := by
    ext p
    simp [selfTriples, γ, inc, Function.comp_def]
  have hγPairs : (selfPairs γ S).Finite := hPairEq.symm ▸ hPairs
  have hγSwap : ActualPairInvolution γ S := by
    unfold ActualPairInvolution at *
    rwa [hPairEq]
  let G₁ : C(unitInterval × ℂ,X) := (⟨inc,continuous_subtype_val⟩ : C(Ω,X)).comp G
  refine ⟨γ,hInc.comp hg,(fun z => (g z).property),hγRank,
    (native_selfTransverse_open_inclusion_iff Ω g hg S).mpr hgTrans,hTripleEq.trans hNone,
    hγPairs,hγSwap,(hγPairs.image Prod.fst).image γ,A,hA,hAU,?_,G₁,?_,?_,?_⟩
  · intro z hz
    filter_upwards [hAGerm z hz] with w hw
    exact congrArg inc hw
  · intro z
    exact ⟨congrArg inc (hGEnds z).1,congrArg inc (hGEnds z).2⟩
  · intro p
    exact (G p).property
  · intro t z hz
    exact congrArg inc (hGFix t z hz)

end Poincare4D.H3.OriginalImmersedLens
