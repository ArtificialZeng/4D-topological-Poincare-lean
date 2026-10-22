import FiniteInwardAssembly
import OriginalCollarInteriority

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualRelativeInteriorFilling
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual original filling is pushed into the interior, relative to
an OPEN ambient neighbourhood of its entire frontier. -/
theorem actualRelativeInteriorFillingTarget_holds : actualRelativeInteriorFillingTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N hNo hNf hNC hag
  let f : ℂ→X := fun z=>F (lensClamp (planeCoordinates z))
  have hf : Continuous f := F.continuous.comp (continuous_lensClamp.comp planeCoordinates.continuous)
  have hfF : ∀ z : Lens, f (planeCoordinates.symm z.val)=F z := by
    intro z
    dsimp [f]
    rw [planeCoordinates.apply_symm_apply,lensClamp_eq]
  let B : Set ℂ := planeCoordinates⁻¹'frontier lens
  have hfrontcompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz=>isClosed_lens.closure_eq ▸ hz.1)
  have hB : IsCompact B := compact_coordinate_preimage hfrontcompact
  let U : Set ℂ := planeCoordinates⁻¹'N ∩ {z | JFour.IsInteriorPoint (f z)}
  have hUo : IsOpen U := (hNo.preimage planeCoordinates.continuous).inter
    ((JFour.isOpen_interior (n:=∞) (by simp)).preimage hf)
  have hBU : B⊆U := by
    intro z hz
    refine ⟨hNf hz,?_⟩
    have hzL : planeCoordinates z∈lens := isClosed_lens.closure_eq ▸ hz.1
    let zL : Lens := ⟨planeCoordinates z,hzL⟩
    have he : f z=C.map (planeCoordinates z) := by
      change F (lensClamp zL.val)=C.map zL.val
      rw [lensClamp_eq]
      exact hag zL (hNf hz)
    change JFour.IsInteriorPoint (f z)
    rw [he]
    exact collar_frontier_interior O T Q S a b A C hz
  obtain ⟨ε,hε,hεU⟩ := hB.exists_cthickening_subset_open hUo hBU
  let P : Set ℂ := cthickening ε B
  let Small : Set ℂ := planeCoordinates⁻¹'lens
  have hSmall : IsCompact Small := compact_coordinate_preimage isCompact_lens
  obtain ⟨d,hrep,hdi⟩ := compact_relative_interior f hf Small P hSmall
    isClosed_cthickening (fun z hz=>(hεU hz).2)
  obtain ⟨hd,D,hDc,hDP,hg,H,hEnd,hfix⟩ := hrep
  let N' : Set Plane := planeCoordinates.symm⁻¹'interior P
  have hN'o : IsOpen N' := isOpen_interior.preimage planeCoordinates.symm.continuous
  have hN'f : frontier lens⊆N' := by
    intro z hz
    apply thickening_subset_interior_cthickening ε B
    apply self_subset_thickening hε B
    change planeCoordinates (planeCoordinates.symm z)∈frontier lens
    rwa [planeCoordinates.apply_symm_apply]
  have hN'N : N'⊆N := by
    intro z hz
    have hh := (hεU (interior_subset hz)).1
    change planeCoordinates (planeCoordinates.symm z)∈N at hh
    simpa only [planeCoordinates.apply_symm_apply] using hh
  have hfixed : ∀ t (z : Lens), z.val∈N' → H (t,planeCoordinates.symm z.val)=F z := by
    intro t z hz
    exact (hfix t _ (by simpa only [mem_compl_iff,not_not] using interior_subset hz)).trans (hfF z)
  let F' : C(Lens,X) := ⟨fun z=>d (planeCoordinates.symm z.val),
    hd.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  refine ⟨F',N',hN'o,hN'f,hN'N,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact ((hEnd _).2.symm.trans (hfixed 1 z hz)).trans (hag z (hN'N hz))
  · intro z
    apply hdi
    change planeCoordinates (planeCoordinates.symm z.val)∈lens
    simpa only [planeCoordinates.apply_symm_apply] using z.property
  · exact ⟨fun p=>H (p.1,planeCoordinates.symm p.2.val),H.continuous.comp
      (continuous_fst.prodMk (planeCoordinates.symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))⟩
  · intro z
    exact ⟨((hEnd _).1).trans (hfF z),(hEnd _).2⟩
  · exact hfixed

end Poincare4D.ActualRelativeInteriorFilling
