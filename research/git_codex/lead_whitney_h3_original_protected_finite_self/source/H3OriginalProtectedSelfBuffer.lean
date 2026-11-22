import H3OriginalProtectedFiniteSelf

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates)
open Poincare4D.ActualImmersionSelfPairs (selfPairs)
open Poincare4D.WholeWhitneyCollar (Plane Lens lens)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}

/-- The compact support gives one open neighborhood of the entire retained
compact collar for the final map. The relative homotopy fixes the open
neighborhood `interior K` of the whole frontier at every time. -/
theorem original_protected_collar_open_buffer {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V K : Set Plane} (h : ImmersedLensRead C D' H W d V)
    (hKV : K ⊆ V) (hFront : frontier lens ⊆ interior K)
    {β : ℂ → T.N i 7} {J : Set ℂ} {L : C(unitInterval × ℂ,T.N i 7)}
    (hJ : IsCompact J) (hSupport : J ⊆ (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K))
    (hGerm : ∀ z, z ∉ J → β =ᶠ[𝓝 z] d ∘ planeCoordinates)
    (hFix : ∀ t z, z ∉ (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) →
      L (t,z) = d (planeCoordinates z)) :
    let O := V ∩ planeCoordinates.symm ⁻¹' Jᶜ
    IsOpen O ∧ K ⊆ O ∧ O ⊆ V ∧
    EqOn (β ∘ planeCoordinates.symm) H O ∧
    IsEmbedding (fun z : O => β (planeCoordinates.symm z.val)) ∧
    (∀ z ∈ O, LensSheetRead (range (B.d k)) (range (B.a j)) (β (planeCoordinates.symm z)) z) ∧
    (∀ z ∈ O ∩ lens, β (planeCoordinates.symm z) ∈ range (B.d k) ∪ range (B.a j) ↔
      z ∈ frontier lens) ∧
    IsOpen (interior K) ∧ frontier lens ⊆ interior K ∧
    ∀ t, EqOn (fun z => L (t,planeCoordinates.symm z)) H (interior K) := by
  let O := V ∩ planeCoordinates.symm ⁻¹' Jᶜ
  have hO : IsOpen O := h.open_room.inter (hJ.isClosed.isOpen_compl.preimage planeCoordinates.symm.continuous)
  have hKO : K ⊆ O := by
    intro z hz
    refine ⟨hKV hz,?_⟩
    intro hJz
    exact (hSupport hJz).2 (by simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply])
  have hOV : O ⊆ V := inter_subset_left
  have hEq (z : Plane) (hz : z ∈ O) : β (planeCoordinates.symm z) = d z := by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using
      (hGerm (planeCoordinates.symm z) hz.2).self_of_nhds
  refine ⟨hO,hKO,hOV,(fun z hz => (hEq z hz).trans (h.retained (hOV hz))),?_,?_,?_,
    isOpen_interior,hFront,?_⟩
  · have he : (fun z : O => β (planeCoordinates.symm z.val)) = fun z : O => d z.val :=
      funext fun z => hEq z.val z.property
    rw [he]
    exact h.embedded_collar.comp (IsEmbedding.inclusion hOV)
  · intro z hz
    rw [hEq z hz]
    exact h.contact z (hOV hz)
  · intro z hz
    rw [hEq z hz.1]
    exact h.lens_contact z ⟨hOV hz.1,hz.2⟩
  · intro t z hz
    have hn : planeCoordinates.symm z ∉
        (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) := by
      intro he
      exact he.2 (by simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
        using interior_subset hz)
    have ht := hFix t (planeCoordinates.symm z) hn
    rw [planeCoordinates.apply_symm_apply] at ht
    exact ht.trans (h.retained (hKV (interior_subset hz)))

section Pairs

variable {X : Type}

/-- Every actual off-diagonal pair has a parameter in the permitted
interior region. This uses injectivity on the compact protected collar
only to exclude pairs with both parameters protected. -/
theorem lens_self_pair_has_movable_endpoint {β : ℂ → X} {K : Set Plane}
    (hFront : frontier lens ⊆ interior K)
    (hProtected : Injective (fun z : K => β (planeCoordinates.symm z.val)))
    {p : ℂ × ℂ} (hp : p ∈ selfPairs β (planeCoordinates ⁻¹' lens)) :
    let U := (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K)
    p.1 ∈ U ∨ p.2 ∈ U := by
  let U := (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K)
  have protect (z : ℂ) (hz : z ∈ planeCoordinates ⁻¹' lens) (hn : z ∉ U) :
      planeCoordinates z ∈ K := by
    by_cases hi : planeCoordinates z ∈ interior lens
    · by_contra hnK
      exact hn ⟨hi,hnK⟩
    · exact interior_subset (hFront ⟨subset_closure hz,hi⟩)
  change p.1 ∈ U ∨ p.2 ∈ U
  by_contra hn
  let x : K := ⟨planeCoordinates p.1,protect p.1 hp.1 (fun h => hn (Or.inl h))⟩
  let y : K := ⟨planeCoordinates p.2,protect p.2 hp.2.1 (fun h => hn (Or.inr h))⟩
  have he : β (planeCoordinates.symm x.val) = β (planeCoordinates.symm y.val) := by
    simpa only [x,y,ContinuousLinearEquiv.symm_apply_apply] using hp.2.2.2
  exact hp.2.2.1 (planeCoordinates.injective (congrArg Subtype.val (hProtected he)))

end Pairs
end Poincare4D.H3.OriginalImmersedLens
