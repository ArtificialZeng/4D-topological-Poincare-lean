import SameRichRelative

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- Fixed-C core: no original existential wrapper is called. The actual
producer is parameterized by THIS collar and inserted F/N; all later changes
preserve THIS K and its open interior germ. -/
theorem fixed_collar_generic_core
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (F : C(Lens,X)) (N : Set Plane) (hNo : IsOpen N)
    (hNf : frontier lens⊆N) (hNC : N⊆C.neighborhood)
    (hagree : ∀ z : Lens, z.val∈N → F z=C.map z.val) :
    Nonempty (ProtectedGenericDisk C F N) := by
  obtain ⟨d,hd,hdr,hdi,hdt,_hdp,_hds,_hdim,K,hK,hKf,hKN,hKemb,hdC,
    _hdleft,_hdright,H,hHend,hHfix⟩ :=
    ActualEmbeddedCollarGenericDisk.actualGenericDiskFinal X r s O T Q S a b A C F N
      hNo hNf hNC hagree
  obtain ⟨e,he,her,hei,het,hrep,hen,_hep,_hes,_heim⟩ :=
    protected_collar_no_triple_step d hd hdr hdi hdt C.map K hK hKf hKemb hdC
  obtain ⟨heC,H₁,hH₁end,hH₁fix⟩ :=
    append_protected_replacement d e hd he F C.map K hdC H hHend hHfix hrep
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,hrep₂,hboundary,hβp,hβs,hβim⟩ :=
    OriginalBoundaryCleanWhitneyFilling.protected_boundary_clean_step
      e he her hei het hen C.map K hK hKf hKemb heC
  obtain ⟨hβC,H₂,hH₂end,hH₂fix⟩ :=
    append_protected_replacement e β he hβ F C.map K heC H₁ hH₁end hH₁fix hrep₂
  have hsource := OriginalBoundaryCleanWhitneyFilling.boundary_clean_selfPairs_interior β hboundary
  obtain ⟨P⟩ := finite_isolated_double_point_packet β hβ (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) hβi hβt hβn hβp hβs hβim
  have hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior (planeCoordinates⁻¹'lens) ∧
      i.val.val.2∈interior (planeCoordinates⁻¹'lens) := by
    intro i
    simpa only [←OriginalBoundaryCleanWhitneyFilling.coordinate_preimage_interior,Set.mem_prod]
      using hsource i.val.property
  have hnatives := native_comparisons_on_protected_open hβC
  refine ⟨{
    beta:=β, smooth:=hβ, rank:=hβr, interior_target:=hβi, transverse:=hβt,
    no_triples:=hβn, pairs_finite:=hβp, pair_swap:=hβs, images_finite:=hβim,
    boundary_clean:=hboundary, pairs_interior:=hsource, points:=P, centers_interior:=hcenters,
    K:=K, compact_K:=hK, frontier_K:=hKf, K_sub:=hKN, embedded_K:=hKemb, eq_K:=hβC,
    eq_open:=fun z hz=>hβC z (interior_subset hz), left:=?_, right:=?_,
    homotopy:=H₂, homotopy_ends:=hH₂end, homotopy_fixed:=hH₂fix,
    native_plane:=hnatives.1, native_complex:=hnatives.2
  }⟩
  · intro t
    exact (hβC _ (interior_subset (hKf ((CollarFillingInsertion.lens_frontier_iff (lensDiam t)).mpr
      (Or.inl rfl))))).trans (C.left t t.property)
  · intro t
    exact (hβC _ (interior_subset (hKf ((CollarFillingInsertion.lens_frontier_iff (lensUpper t)).mpr
      (Or.inr rfl))))).trans (C.right t t.property)

end Poincare4D.SameRichCollarGenericDisk
