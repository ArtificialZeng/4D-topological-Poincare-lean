import H3OriginalNoTriplesRaw

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

  {C : BPairCertificate B first second χd χa ud vd ua va}

/-- Attach the ambient-interior replacements to the caller's original
interior filling on the same closed lens, fixing the marked frontier. -/
theorem no_triples_homotopy_from_interior_filling {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V K : Set Plane} {γ : ℂ → T.N i 7}
    (h : ImmersedLensRead C D' H W d V)
    (hγ : letI := (T.Nsmooth i 7).charts; ContMDiff IPlane JFour ∞ γ)
    (hRep : letI := (T.Nsmooth i 7).charts
      InteriorReplacement (d ∘ planeCoordinates) γ (lensMovable K)) :
    letI := (T.Nsmooth i 7).charts
    ∃ L : C(unitInterval × Lens,T.N i 7),
      (∀ z : Lens, L (0,z) = D' z ∧ L (1,z) = γ (planeCoordinates.symm z.val)) ∧
      (∀ p, JFour.IsInteriorPoint (L p)) ∧
      ∀ t (z : Lens), z.val ∈ frontier lens → L (t,z) = D' z := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨L,hLend,hLint,hLfix⟩ := h.relative
  obtain ⟨_,_,_,_,G,hGend,hGint,hGfix⟩ := hRep
  let π : C(unitInterval × Lens,unitInterval × ℂ) :=
    ⟨fun p => (p.1,planeCoordinates.symm p.2.val),
      continuous_fst.prodMk
        (planeCoordinates.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
  let dL : C(Lens,T.N i 7) :=
    ⟨d ∘ Subtype.val,h.smooth.continuous.comp continuous_subtype_val⟩
  let γL : C(Lens,T.N i 7) :=
    ⟨γ ∘ planeCoordinates.symm ∘ Subtype.val,
      hγ.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let L₀ : D'.Homotopy dL :=
    ⟨L,fun z => (hLend z).1,fun z => (hLend z).2⟩
  let L₁ : dL.Homotopy γL :=
    ⟨G.comp π,fun z => by
      change G (0,planeCoordinates.symm z.val) = d z.val
      simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
        (hGend (planeCoordinates.symm z.val)).1,
      fun z => (hGend (planeCoordinates.symm z.val)).2⟩
  let joined := L₀.trans L₁
  refine ⟨joined.toContinuousMap,fun z => ⟨joined.map_zero_left z,joined.map_one_left z⟩,?_,?_⟩
  · rintro ⟨t,z⟩
    change JFour.IsInteriorPoint ((L₀.trans L₁) (t,z))
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hLint _
    · exact hGint _
  · intro t z hz
    have hn : planeCoordinates.symm z.val ∉ lensMovable K := by
      intro hm
      apply hz.2
      have hi : planeCoordinates (planeCoordinates.symm z.val) ∈ interior lens := hm.1
      rwa [planeCoordinates.apply_symm_apply] at hi
    change (L₀.trans L₁) (t,z) = D' z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hLfix _ z hz
    · exact (by
        change G (_,planeCoordinates.symm z.val) = D' z
        rw [hGfix _ _ hn]
        simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using h.filling_read hz)

end Poincare4D.H3.OriginalImmersedLens
