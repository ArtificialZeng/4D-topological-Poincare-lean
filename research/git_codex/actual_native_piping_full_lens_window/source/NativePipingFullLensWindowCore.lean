import NativePipingFullLensWindowTarget
import NativePipingFullLensWindowLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingFullLensWindow
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open CleanArcRealization
open CoreReembedding
open ManifoldArcRealization

/-- Exclude every remote branch of the original compact lens, retaining exact
source coordinates and the original ambient chart in both directions. -/
theorem nativePipingFullLensWindowTarget_holds : nativePipingFullLensWindowTarget := by
  intro X _ _ _ _ β hβ γ σ V d _hV hVσ hTV hσγ hdSource hdTarget hRead hFibers D hAxis hPlane
  let δ : complexLens → X := fun p => β p.val
  have hLens : IsCompact complexLens :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
  have : CompactSpace complexLens := isCompact_iff_compactSpace.mp hLens
  have hδ : Continuous δ := hβ.continuous.comp continuous_subtype_val
  let B : Set ℂ := interior {z : ℂ | D (z,0) = β (σ z)}
  have hB : IsOpen B := isOpen_interior
  have hTB : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ B :=
    subset_interior_iff_mem_nhdsSet.mpr hPlane
  let U : Set complexLens := d.source ∩ d ⁻¹'
    {q : {z : ℂ // z.re ≤ 1} | (q.val,(0 : ℂ)) ∈ D.source ∧ q.val ∈ B}
  have hU : IsOpen U := d.continuousOn.isOpen_inter_preimage d.open_source
    ((D.open_source.preimage (continuous_subtype_val.prodMk continuous_const)).inter
      (hB.preimage continuous_subtype_val))
  let C : Set X := (β ∘ γ) '' Icc (0 : ℝ) 1
  have hPre : δ ⁻¹' C ⊆ U := by
    rintro p ⟨t,ht,he⟩
    have hp : p.val = γ t := hFibers p.val p.property t ht he.symm
    have hpD : p ∈ d.source := by
      rw [hdSource]
      exact ⟨(t : ℂ),hTV ⟨t,ht,rfl⟩,(hσγ t).trans hp.symm⟩
    have hCoord : (d p).val = (t : ℂ) := by
      rw [(hRead p hpD).1,hp,← hσγ t]
      exact σ.left_inv (hVσ (hTV ⟨t,ht,rfl⟩))
    refine ⟨hpD,?_⟩
    change ((d p).val,0) ∈ D.source ∧ (d p).val ∈ B
    rw [hCoord]
    exact ⟨hAxis t ht,hTB ⟨t,ht,rfl⟩⟩
  obtain ⟨W,hW,hCW,hδW⟩ :=
    StraightArcWholeMove.exists_clean_neighborhood δ hδ.isClosedMap hU hPre
  let E := manifoldAmbientWindow D W hW
  have hAxisValue (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      D (axis t) = β (γ t) := by
    have h := hPlane.self_of_nhdsSet ⟨t,ht,rfl⟩
    change D (axis t) = β (σ (t : ℂ)) at h
    exact h.trans (congrArg β (hσγ t))
  have hAxisE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : axis t ∈ E.source := by
    refine ⟨hAxis t ht,?_⟩
    change D (axis t) ∈ W
    rw [hAxisValue t ht]
    exact hCW ⟨t,ht,rfl⟩
  refine ⟨E,(fun _ h => h.1),(fun _ h => h.1),rfl,rfl,hPlane,?_,?_⟩
  · intro t ht
    have hVal : E (axis t) = β (γ t) := hAxisValue t ht
    exact ⟨hAxisE t ht,hVal,hVal ▸ E.left_inv (hAxisE t ht)⟩
  · intro z hz hTarget
    let p : complexLens := ⟨z,hz⟩
    have hpU : p ∈ U := hδW hTarget.2
    have hpD : p ∈ d.source := hpU.1
    have hDV : (d p).val ∈ V := by
      have h := d.map_source hpD
      rwa [hdTarget] at h
    have hLocal : D ((d p).val,0) = β (σ (d p).val) :=
      interior_subset (s := {v : ℂ | D (v,0) = β (σ v)}) hpU.2.2
    have hSourceRead : σ (d p).val = z := (hRead p hpD).2
    have hPhysical : β z = D ((d p).val,0) :=
      (congrArg β hSourceRead).symm.trans hLocal.symm
    refine ⟨?_,(d p).val,hDV,(d p).property,hSourceRead,⟨hpU.2.1,?_⟩,hPhysical⟩
    · have h := hpD
      rwa [hdSource] at h
    · change D ((d p).val,0) ∈ W
      exact hPhysical ▸ hTarget.2

end Poincare4D.ActualNativePipingFullLensWindow
#print axioms Poincare4D.ActualNativePipingFullLensWindow.nativePipingFullLensWindowTarget_holds
