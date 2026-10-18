import SmoothProperExhaustion
import ActualBothStrongDeformations
import ActualWPackage
import CappedBoundary

/-! A global smooth proper function on the SAME actual capped W.
The original homotopy-sphere hypotheses construct U and the proper end maps.
Only a compatible smooth structure on the original puncture is supplied.
No boundaryless structure on W, proper-function oracle, regularity of levels,
Morse data, or product structure is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperSmoothExhaustion
open Set Topology DifferentialGeometry.Topology ProperCobordism ActualProductConsumer
open scoped Manifold ContDiff ContinuousMap
universe u

/-- From the original h,p and an explicitly compatible smooth puncture atlas,
construct one actual U,W and a nonnegative smooth proper function on W.
Both COMPLETE end restrictions are smooth and proper, including the cap's
approach to its deleted rim. All real sublevels, and their two end preimages,
are compact in their respective actual spaces. -/
theorem exists_actual_capped_smooth_exhaustion
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M))
    (hc : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M),
      (U : Set ({p}ᶜ : Set M)).Nonempty ∧ Nonempty (U ≃ₜ Euclidean4) ∧
      (∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧
        b '' diskInterior 4 = (U : Set ({p}ᶜ : Set M))) ∧
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
      letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
        (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace U;
      ∃ f : CappedCylinder (U : Set ({p}ᶜ : Set M)) → ℝ,
        ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f ∧
        (∀ z, 0 ≤ f z) ∧ IsProperMap f ∧
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞
          (fun x => f (bottom (U : Set ({p}ᶜ : Set M)) x)) ∧
        IsProperMap (fun x => f (bottom (U : Set ({p}ᶜ : Set M)) x)) ∧
        ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞
          (fun x => f (top (U : Set ({p}ᶜ : Set M)) x)) ∧
        IsProperMap (fun x => f (top (U : Set ({p}ᶜ : Set M)) x)) ∧
        ∀ a : ℝ, IsCompact {z | f z ≤ a} ∧
          IsCompact {x | f (bottom (U : Set ({p}ᶜ : Set M)) x) ≤ a} ∧
          IsCompact {x | f (top (U : Set ({p}ᶜ : Set M)) x) ≤ a} := by
  obtain ⟨U,hU,hUn,⟨b,hb,hbU,φ,hφs,hφt⟩,
    ⟨r,R,hrb,hi,hr,hR⟩,⟨s,S,hst,hj,hs,hS⟩⟩ := exists_actual_both_strong_deformations h p
  let Uo : TopologicalSpace.Opens ({p}ᶜ : Set M) := ⟨U,hU⟩
  refine ⟨Uo,hUn,⟨capHomeomorph U φ hφs hφt⟩,⟨b,hb,hbU⟩,?_⟩
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  let : ChartedSpace Euclidean4 Uo := TopologicalSpace.Opens.instChartedSpace (s := Uo)
  let : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (CappedCylinder U) := CappedBoundary.cappedChartedSpace Uo
  let : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    CappedBoundary.isManifold_capped Uo
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hU).locallyCompactSpace
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  obtain ⟨f,hf,hn,hp,hsub⟩ := exists_nonnegative_smooth_proper I (M := CappedCylinder U)
  have hbottom : ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (bottom U) := by
    apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen Uo) (bottom U)).mp
    change ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (fun x => (x,(0 : unitInterval)))
    exact contMDiff_id.prodMk contMDiff_const
  have htop : ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (top U) := by
    apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen Uo) (top U)).mp
    change ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (fun x : Uo => (x.val,(1 : unitInterval)))
    exact contMDiff_subtype_val.prodMk contMDiff_const
  refine ⟨f,hf,hn,hp,hi,hj,hf.comp hbottom,hp.comp hi,hf.comp htop,hp.comp hj,?_⟩
  intro a
  exact ⟨hsub a,hi.isCompact_preimage (hsub a),hj.isCompact_preimage (hsub a)⟩

end Poincare4D.ProperSmoothExhaustion
