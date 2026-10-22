import ProtectedCollarShrink

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualProtectedDiskReplacement
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualImmersionSelfPairs ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle CollarFillingInsertion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}
  {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- INTERMEDIATE CONSUMER, not a mixed-position producer. It packages the
actual new beta without perturbing it again. Native rank, self-transversality,
no triples, and boundary cleanness are explicit properties of that new map.
Finite pairs, the isolated packet, a thinner compact collar and the SAME-F
homotopy are constructed internally. No Bnew or FamilyPosition is a premise. -/
theorem protected_disk_of_actual_replacement
    (B : ProtectedGenericDisk C F N)
    (V₀ : Set ℂ) (hV₀o : IsOpen V₀)
    (hV₀f : planeCoordinates ⁻¹' frontier lens ⊆ V₀)
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (hβr : ∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour β z))
    (hβi : ∀ z ∈ planeCoordinates ⁻¹' lens, JFour.IsInteriorPoint (β z))
    (hβt : NativeSelfTransverse β (planeCoordinates ⁻¹' lens))
    (hβn : selfTriples β (planeCoordinates ⁻¹' lens) = ∅)
    (hβb : ∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ planeCoordinates ⁻¹' lens,
      β z = β y → z = y)
    (hrep : RelativeReplacement B.beta β
      ((planeCoordinates ⁻¹' interior lens) \ closure V₀)) :
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk C F N),
      Bnew.beta = β ∧ IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      V ⊆ planeCoordinates ⁻¹' interior B.K ∧
      V ⊆ planeCoordinates ⁻¹' interior Bnew.K ∧
      EqOn Bnew.beta B.beta V ∧
      RelativeReplacement B.beta Bnew.beta
        ((planeCoordinates ⁻¹' interior lens) \ closure V) ∧
      closure V ⊆ V₀ := by
  obtain ⟨K,hK,hKf,hKU,hKemb,hVcl⟩ := shrink_protected_collar B V₀ hV₀o hV₀f
  have hKB : K ⊆ B.K := fun z hz => interior_subset (hKU hz).1
  have hrepK : RelativeReplacement B.beta β
      ((planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K)) := by
    apply relativeReplacement_mono hrep
    intro z hz
    refine ⟨hz.1,?_⟩
    intro hk
    apply hz.2
    apply subset_closure
    simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using (hKU hk).2
  obtain ⟨hβC,H,hHend,hHfix⟩ := append_protected_replacement B.beta β B.smooth hβ
    F C.map K (fun z hz => B.eq_K z (hKB hz)) B.homotopy B.homotopy_ends
    (fun t z hz => B.homotopy_fixed t z ((hKU (interior_subset hz)).1)) hrepK
  obtain ⟨_,hβp,hβs,hβim⟩ := finiteTransverseSelfPairsTarget_holds X β hβ
    (planeCoordinates ⁻¹' lens) (compact_coordinate_preimage isCompact_lens) hβr hβi hβt
  have hsource := OriginalBoundaryCleanWhitneyFilling.boundary_clean_selfPairs_interior β hβb
  obtain ⟨P⟩ := finite_isolated_double_point_packet β hβ (planeCoordinates ⁻¹' lens)
    (compact_coordinate_preimage isCompact_lens) hβi hβt hβn hβp hβs hβim
  have hcenters : ∀ i : P.representatives,
      i.val.val.1 ∈ interior (planeCoordinates ⁻¹' lens) ∧
      i.val.val.2 ∈ interior (planeCoordinates ⁻¹' lens) := by
    intro i
    simpa only [←OriginalBoundaryCleanWhitneyFilling.coordinate_preimage_interior,Set.mem_prod]
      using hsource i.val.property
  have hnatives := native_comparisons_on_protected_open hβC
  let Bnew : ProtectedGenericDisk C F N := {
    beta := β, smooth := hβ, rank := hβr, interior_target := hβi, transverse := hβt,
    no_triples := hβn, pairs_finite := hβp, pair_swap := hβs, images_finite := hβim,
    boundary_clean := hβb, pairs_interior := hsource, points := P, centers_interior := hcenters,
    K := K, compact_K := hK, frontier_K := hKf,
    K_sub := fun z hz => B.K_sub (hKB hz), embedded_K := hKemb, eq_K := hβC,
    eq_open := fun z hz => hβC z (interior_subset hz),
    left := fun t => (hβC _ (interior_subset (hKf
      ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl))))).trans (C.left t t.property),
    right := fun t => (hβC _ (interior_subset (hKf
      ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl))))).trans (C.right t t.property),
    homotopy := H, homotopy_ends := hHend, homotopy_fixed := hHfix,
    native_plane := hnatives.1, native_complex := hnatives.2 }
  let V := planeCoordinates ⁻¹' interior K
  refine ⟨V,Bnew,rfl,isOpen_interior.preimage planeCoordinates.continuous,
    fun z hz => hKf hz,fun z hz => (hKU (interior_subset hz)).1,subset_rfl,?_,?_,hVcl⟩
  · intro z hz
    have h := (hβC (planeCoordinates z) (interior_subset hz)).trans
      (B.eq_K (planeCoordinates z) (hKB (interior_subset hz))).symm
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  · apply relativeReplacement_mono hrep
    intro z hz
    exact ⟨hz.1,fun h => hz.2 (subset_closure (hVcl h))⟩

end Poincare4D.ActualProtectedDiskReplacement
#print axioms Poincare4D.ActualProtectedDiskReplacement.protected_disk_of_actual_replacement
