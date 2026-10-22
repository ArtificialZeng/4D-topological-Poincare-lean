import RelativePairCover

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativePairCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual compact off-diagonal pair region; no chosen self-pair set
or compactness certificate is assumed. -/
def separatedPairRegion (S : Set ℂ) (ε : ℝ) : Set (ℂ × ℂ) :=
  {p | p∈S ×ˢ S ∧ ε≤dist p.1 p.2}

theorem smooth_immersion_cover_consumer
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (hprotected : InjOn d (S \ U)) :
    ∃ ε : ℝ, 0<ε ∧ IsCompact (separatedPairRegion S ε) ∧
      selfPairs d S=coincidences d (separatedPairRegion S ε) ∧
      ∃ (t : Finset (coincidences d (separatedPairRegion S ε)))
        (data : ∀ p : coincidences d (separatedPairRegion S ε), PairCoverData d U p),
        selfPairs d S ⊆ ⋃ i∈t, interior (data i).pairCore := by
  obtain ⟨ε,hε,hsep⟩ := uniform_separation d hd S hS himm hinterior
  have hK : IsCompact (separatedPairRegion S ε) := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hKS : separatedPairRegion S ε⊆S ×ˢ S := fun _ h => h.1
  have hneq : ∀ p∈separatedPairRegion S ε, p.1≠p.2 := by
    intro p hp heq
    have h := hp.2
    rw [heq,dist_self] at h
    exact (not_le_of_gt hε) h
  have heq : selfPairs d S=coincidences d (separatedPairRegion S ε) := by
    ext p
    constructor
    · rintro ⟨hx,hy,hxy,himage⟩
      exact ⟨⟨⟨hx,hy⟩,le_of_not_gt (fun h => hxy (hsep p.1 hx p.2 hy h himage))⟩,himage⟩
    · rintro ⟨hp,himage⟩
      exact ⟨hp.1.1,hp.1.2,hneq p hp,himage⟩
  obtain ⟨t,data,hcover⟩ := finite_relative_pair_cover d hd S U hU hinterior hprotected
    (separatedPairRegion S ε) hK hKS hneq
  refine ⟨ε,hε,hK,heq,t,data,?_⟩
  intro p hp
  apply hcover
  rwa [←heq]

/-- Actual raw continuous-map inputs of the original preceding consumer,
with the honest protected injectivity hypothesis added explicitly. This
produces the SAME rank-two replacement and its finite relative cover;
it does not assert that replacement is already self-transverse. -/
theorem original_raw_cover_consumer
    (δ : ℂ → X) (hδ : Continuous δ) (S N U : Set ℂ)
    (hS : IsCompact S) (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U) (hUS : U⊆S)
    (hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z))
    (hprotected : InjOn δ (S \ U)) :
    ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U ∧
      ∃ ε : ℝ, 0<ε ∧ IsCompact (separatedPairRegion S ε) ∧
        selfPairs d S=coincidences d (separatedPairRegion S ε) ∧
        ∃ (t : Finset (coincidences d (separatedPairRegion S ε)))
          (data : ∀ p : coincidences d (separatedPairRegion S ε), PairCoverData d U p),
          selfPairs d S ⊆ ⋃ i∈t, interior (data i).pairCore := by
  obtain ⟨d,hd,hrank,hint,hrep,_hsep,_hcompact,_hfinite⟩ :=
    originalRawConsumerTarget_holds X δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior
  have hfix : ∀ z, z∉U → d z=δ z := by
    obtain ⟨_hd,C,_hC,hCU,hgerm,_H,_Hends,_Hfix⟩ := hrep
    intro z hz
    exact (hgerm z (fun h => hz (hCU h))).eq_of_nhds
  have hprotected' : InjOn d (S \ U) := by
    intro x hx y hy heq
    apply hprotected hx hy
    rw [←hfix x hx.2,←hfix y hy.2]
    exact heq
  exact ⟨d,hd,hrank,hint,hrep,smooth_immersion_cover_consumer d hd S U hS hU hrank hint hprotected'⟩

#print axioms smooth_immersion_cover_consumer
#print axioms original_raw_cover_consumer
end Poincare4D.ActualRelativePairCover
