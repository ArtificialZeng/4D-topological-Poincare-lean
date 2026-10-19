import NativeExtensionSliceHomeomorph

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ S]

/-- An actual extension chart transfers to the LITERAL original native
product level, including its boundary point, and reads its physical height.
The actual W producers below construct every extension premise internally. -/
theorem exists_native_product_level_chart_of_extension
    (f : S × unitInterval → ℝ) (c : ℝ) (p : S) (hc : f (p,0)=c)
    (V : Opens (S × ℝ)) (hp : (p,0)∈V)
    (hV : (V : Set (S × ℝ)) ⊆ {z : S × ℝ | z.2<1/2})
    (G : S × ℝ → ℝ)
    (hG : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V)
    (heq : ∀ q : S × unitInterval, nativeProductCoordinates q∈V →
      G (nativeProductCoordinates q)=f q)
    (hs : Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z-c,z.2)) (p,0))) :
    ∃ e : OpenPartialHomeomorph (NativeProductLevel f c) (EuclideanHalfSpace 4),
      (⟨(p,0),hc⟩ : NativeProductLevel f c)∈e.source ∧
      ∀ q∈e.source, (q.val.2 : ℝ)<1/2 ∧ (e q).val 0=(q.val.2 : ℝ) := by
  have hGc : G (p,0)=c := (heq (p,0) hp).trans hc
  obtain ⟨eZ,hz,hread⟩ := exists_extension_slice_chart V G hG p hp c hGc hs
  let O := nativeExtensionLevelOpen f c V
  let q₀ : NativeProductLevel f c := ⟨(p,0),hc⟩
  have hq₀ : q₀∈O := hp
  let x₀ : O := ⟨q₀,hq₀⟩
  let i := O.openPartialHomeomorphSubtypeCoe ⟨x₀⟩
  let h := nativeExtensionSliceHomeomorph f c V hV G heq
  let e := i.symm.trans (h.toOpenPartialHomeomorph.trans eZ)
  have hi₀ : i.symm q₀=x₀ := i.left_inv (mem_univ x₀)
  have hh₀ : h x₀=(⟨⟨(p,0),hp⟩,hGc,le_rfl⟩ : ExtensionSlice V G c) := rfl
  refine ⟨e,?_,?_⟩
  · change q₀∈i.target ∧ i.symm q₀∈(h.toOpenPartialHomeomorph.trans eZ).source
    refine ⟨?_,?_⟩
    · exact i.map_source (mem_univ x₀)
    · change i.symm q₀∈univ ∧ h (i.symm q₀)∈eZ.source
      rw [hi₀,hh₀]
      exact ⟨mem_univ _,hz⟩
  · intro q hq
    have hr := hread (h (i.symm q)) hq.2.2
    have hiq : (i.symm q).val=q := i.right_inv hq.1
    refine ⟨?_,?_⟩
    · have hm : nativeProductCoordinates q.val∈V := by
        rw [← hiq]
        exact (i.symm q).property
      exact hV hm
    · change (eZ (h (i.symm q))).val 0=(q.val.2 : ℝ)
      rw [hr]
      change ((i.symm q).val.val.2 : ℝ)=(q.val.2 : ℝ)
      rw [hiq]

end Poincare4D.ActualRegularMiddleLevelBoundary
