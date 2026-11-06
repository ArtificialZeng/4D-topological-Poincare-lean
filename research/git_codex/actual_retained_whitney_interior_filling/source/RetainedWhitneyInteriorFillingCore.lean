import RetainedWhitneyInteriorFillingLiteral
import FiniteInwardAssembly
import LensSourceRetraction
import SourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualRetainedWhitneyInteriorFilling
open WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper)
open ManifoldRelativeImmersion (JFour)
open ActualRelativeInteriorFilling (compact_relative_interior)
open ActualCollarImmersionBridge (lensClamp lensClamp_eq continuous_lensClamp
  isCompact_lens planeCoordinates compact_coordinate_preimage)
open CollarFillingInsertion (isClosed_lens lens_frontier_iff frontier_lens_edges)

/-- The actual frontier values supply the protected interior room, with no collar input. -/
theorem retainedWhitneyInteriorFillingTarget_holds : retainedWhitneyInteriorFillingTarget := by
  intro X _ _ _ _ A B F hFA hFB hA hB
  let f : ℂ → X := fun z => F (lensClamp (planeCoordinates z))
  have hf : Continuous f := F.continuous.comp (continuous_lensClamp.comp planeCoordinates.continuous)
  have hflens (z : Lens) : f (planeCoordinates.symm z.val) = F z := by
    dsimp [f]
    rw [planeCoordinates.apply_symm_apply,lensClamp_eq]
  let frontierSource : Set ℂ := planeCoordinates ⁻¹' frontier lens
  have hFrontierCompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun _ hz => isClosed_lens.closure_eq ▸ hz.1)
  have hSourceCompact : IsCompact frontierSource :=
    compact_coordinate_preimage hFrontierCompact
  let U : Set ℂ := {z | JFour.IsInteriorPoint (f z)}
  have hU : IsOpen U := ((JFour.isOpen_interior (n := ∞) (by simp)).preimage hf)
  have hSourceU : frontierSource ⊆ U := by
    intro z hz
    change JFour.IsInteriorPoint (f z)
    obtain ⟨t,ht | ht⟩ := frontier_lens_edges (show planeCoordinates z ∈ frontier lens from hz)
    · have hsrc : z = planeCoordinates.symm (lensDiam t).val := by
        rw [← ht,planeCoordinates.symm_apply_apply]
      rw [hsrc,hflens,hFA]
      exact hA t
    · have hsrc : z = planeCoordinates.symm (lensUpper t).val := by
        rw [← ht,planeCoordinates.symm_apply_apply]
      rw [hsrc,hflens,hFB]
      exact hB t
  obtain ⟨ε,hε,hεU⟩ := hSourceCompact.exists_cthickening_subset_open hU hSourceU
  let P : Set ℂ := cthickening ε frontierSource
  let K : Set ℂ := planeCoordinates ⁻¹' lens
  have hK : IsCompact K := compact_coordinate_preimage isCompact_lens
  obtain ⟨d,hrep,hInt⟩ := compact_relative_interior f hf K P hK
    isClosed_cthickening (fun z hz => hεU hz)
  obtain ⟨hd,_,_,_,_,H,hEnd,hFix⟩ := hrep
  let N : Set Plane := planeCoordinates.symm ⁻¹' interior P
  have hN : IsOpen N := isOpen_interior.preimage planeCoordinates.symm.continuous
  have hFrontierN : frontier lens ⊆ N := by
    intro z hz
    apply thickening_subset_interior_cthickening ε frontierSource
    apply self_subset_thickening hε
    change planeCoordinates (planeCoordinates.symm z) ∈ frontier lens
    rwa [planeCoordinates.apply_symm_apply]
  have hFixed (t : unitInterval) (z : Lens) (hz : z.val ∈ N) :
      H (t,planeCoordinates.symm z.val) = F z :=
    (hFix t _ (by simpa only [mem_compl_iff,not_not] using interior_subset hz)).trans (hflens z)
  let F' : C(Lens,X) := ⟨fun z => d (planeCoordinates.symm z.val),
    hd.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  have hF'Fixed (z : Lens) (hz : z.val ∈ N) : F' z = F z :=
    (hEnd (planeCoordinates.symm z.val)).2.symm.trans (hFixed 1 z hz)
  let H' : C(unitInterval × Lens,X) := ⟨fun p => H (p.1,planeCoordinates.symm p.2.val),
    H.continuous.comp (continuous_fst.prodMk (planeCoordinates.symm.continuous.comp
      (continuous_subtype_val.comp continuous_snd)))⟩
  refine ⟨F',N,hN,hFrontierN,?_,hF'Fixed,?_,?_,H',?_,hFixed⟩
  · intro z
    apply hInt
    change planeCoordinates (planeCoordinates.symm z.val) ∈ lens
    simpa only [planeCoordinates.apply_symm_apply] using z.property
  · intro t
    have h := (lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)
    exact (hF'Fixed _ (hFrontierN h)).trans (hFA t)
  · intro t
    have h := (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
    exact (hF'Fixed _ (hFrontierN h)).trans (hFB t)
  · intro z
    exact ⟨((hEnd _).1).trans (hflens z),(hEnd _).2⟩

/-- Append the inward replacement to the same original circle and continuous filling. -/
theorem matchedCircleInteriorFillingTarget_holds : matchedCircleInteriorFillingTarget := by
  intro X ι _ _ _ _ S g R E i j hS hg hPair
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,E',D,F,hE,hBoundary,hComp,hFA,hFB⟩ := hPair
  exact ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,E',D,F,hE,hBoundary,hComp,hFA,hFB,
    retainedWhitneyInteriorFillingTarget_holds X (S ∘ Γ) (g ∘ Δ) F hFA hFB
      (fun t => hS (Γ t)) (fun t => hg (Δ t))⟩

end Poincare4D.ActualRetainedWhitneyInteriorFilling
#print axioms Poincare4D.ActualRetainedWhitneyInteriorFilling.retainedWhitneyInteriorFillingTarget_holds
#print axioms Poincare4D.ActualRetainedWhitneyInteriorFilling.matchedCircleInteriorFillingTarget_holds
