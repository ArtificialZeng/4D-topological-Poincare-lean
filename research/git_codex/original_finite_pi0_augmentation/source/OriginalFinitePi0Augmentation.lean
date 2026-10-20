import OriginalFiniteStageGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.OriginalFinitePi0Augmentation
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualPhysicalForestConnectivity ActualFiniteBoundaryComponentSelection
  ActualWholeCalibratedHalfhandle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
  {low mid deep : ℕ} {hmd : mid ≤ deep}

namespace FiniteStageGeometry
variable (D : FiniteStageGeometry R low mid deep hmd)

/-- ONE literal finite augmentation on the SAME W, built from the SAME saved
whole bottom AND top G images. It is the existing DS140 actual Aplus. -/
def Aplus : Set (CappedCylinder (U:Set P)) :=
  ActualWholeHalfhandleTailAdjunction.Aplus R mid
    (fun x => (D.bottom_geometry.G x).calibrated)
    (fun x => (D.top_geometry.G x).calibrated)

/-- Actual finite closed augmentation, not a rounded manifold assertion. -/
theorem Aplus_closed : IsClosed D.Aplus :=
  ActualWholeHalfhandleTailAdjunction.Aplus_closed R mid
    (fun x => (D.bottom_geometry.G x).calibrated)
    (fun x => (D.top_geometry.G x).calibrated)

/-- Exact bottom trace of THIS common Aplus; the top family adds no bottom points. -/
theorem Aplus_bottom_trace :
    bottom (U:Set P) ⁻¹' D.Aplus = bottom (U:Set P) ⁻¹' retainedSet R mid ∪
      ⋃ x, range (D.bottom_geometry.G x).calibrated.base.map :=
  ActualWholeHalfhandleTailAdjunction.Aplus_bottom_preimage R mid
    (fun x => (D.bottom_geometry.G x).calibrated)
    (fun x => (D.top_geometry.G x).calibrated)

/-- Exact U-valued top trace of the SAME common Aplus. -/
theorem Aplus_top_trace :
    top (U:Set P) ⁻¹' D.Aplus = top (U:Set P) ⁻¹' retainedSet R mid ∪
      ⋃ x, range (D.top_geometry.G x).calibrated.base.map :=
  ActualWholeHalfhandleTailAdjunction.Aplus_top_preimage R mid
    (fun x => (D.bottom_geometry.G x).calibrated)
    (fun x => (D.top_geometry.G x).calibrated)

/-- The actual original middle tail is contained in this literal union. -/
theorem middle_subset_Aplus : retainedSet R mid ⊆ D.Aplus :=
  ActualWholeHalfhandleTailAdjunction.Aold_subset_Aplus R mid
    (fun x => (D.bottom_geometry.G x).calibrated)
    (fun x => (D.top_geometry.G x).calibrated)

/-- Every whole image is protected by the OLD lower stage; no control is
inferred only from foot/base containment. -/
theorem Aplus_subset_lower (hlo : low ≤ mid) : D.Aplus ⊆ retainedSet R low := by
  rintro z ((hmid | hb) | ht)
  · exact original_retained_stage_antitone R hlo hmid
  · obtain ⟨x,hx⟩ := mem_iUnion.mp hb
    obtain ⟨u,rfl⟩ := hx
    exact interior_subset (D.bottom_geometry.whole_protected x u)
  · obtain ⟨x,hx⟩ := mem_iUnion.mp ht
    obtain ⟨u,rfl⟩ := hx
    exact interior_subset (D.top_geometry.whole_protected x u)

/-- The same original deep tail lies in Aplus, by the proved original-stage inclusion. -/
theorem deep_subset_Aplus : retainedSet R deep ⊆ D.Aplus :=
  (original_retained_stage_antitone R hmd).trans D.middle_subset_Aplus

/-- The ENTIRE original bottom parent, with all removed excursions, gives
each selected pair's path in common Aplus. No cut piece replaces that parent. -/
theorem bottom_original_endpoints_joined (i : Fin D.bottom_endpoints.count) :
    JoinedIn (bottom (U:Set P) ⁻¹' D.Aplus)
      (D.bottom_endpoints.p i).val (D.bottom_endpoints.q i).val := by
  have h := ActualHalfhandleEndpointConnections.Bottom.original_endpoints_joined
    D.bottom_geometry.C D.bottom_geometry.F D.bottom_geometry.G i
  exact h.mono (fun _ hz => Or.inl hz)

/-- The same complete-parent argument on the U-valued top physical end. -/
theorem top_original_endpoints_joined (i : Fin D.top_endpoints.count) :
    JoinedIn (top (U:Set P) ⁻¹' D.Aplus)
      (D.top_endpoints.p i).val (D.top_endpoints.q i).val := by
  have h := ActualHalfhandleEndpointConnections.Top.original_endpoints_joined
    D.top_geometry.C D.top_geometry.F D.top_geometry.G i
  exact h.mono (fun _ hz => hz.elim (fun hmid => Or.inl (Or.inl hmid))
    (fun ht => Or.inr ht))

/-- Uniform actual bottom relation control. The endpoint selection, every
selected-edge path and all topology inputs are now DISCHARGED internally. -/
theorem bottom_uniform_connectivity
    (x y : physicalTrace R (bottom (U:Set P)) deep)
    (hxy : physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk x) =
      physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk y)) :
    JoinedIn (bottom (U:Set P) ⁻¹' D.Aplus) x.val y.val := by
  apply original_bottom_forest_connectivity R hmd
    (fun _ hz => D.middle_subset_Aplus hz)
    (fun edge => D.bottom_endpoints.p (D.bottom_endpoints.index.symm edge))
    (fun edge => D.bottom_endpoints.q (D.bottom_endpoints.index.symm edge))
    (fun edge => ?_) (fun edge => ?_)
    (fun edge => D.bottom_original_endpoints_joined (D.bottom_endpoints.index.symm edge)) x y hxy
  · rw [D.bottom_endpoints.left, D.bottom_endpoints.index.apply_symm_apply]
  · rw [D.bottom_endpoints.right, D.bottom_endpoints.index.apply_symm_apply]

/-- Uniform actual top relation control for the SAME common Aplus. -/
theorem top_uniform_connectivity
    (x y : physicalTrace R (top (U:Set P)) deep)
    (hxy : physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk x) =
      physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk y)) :
    JoinedIn (top (U:Set P) ⁻¹' D.Aplus) x.val y.val := by
  apply original_top_forest_connectivity R hmd
    (fun _ hz => D.middle_subset_Aplus hz)
    (fun edge => D.top_endpoints.p (D.top_endpoints.index.symm edge))
    (fun edge => D.top_endpoints.q (D.top_endpoints.index.symm edge))
    (fun edge => ?_) (fun edge => ?_)
    (fun edge => D.top_original_endpoints_joined (D.top_endpoints.index.symm edge)) x y hxy
  · rw [D.top_endpoints.left, D.top_endpoints.index.apply_symm_apply]
  · rw [D.top_endpoints.right, D.top_endpoints.index.apply_symm_apply]

end FiniteStageGeometry

/-- Actual closed finite augmentation and its uniform component relation
control. The complete original halfhandle geometry is retained in D. -/
def FiniteStageControl (R : OriginalRealization U) {low mid deep : ℕ}
    {hmd : mid ≤ deep} (D : FiniteStageGeometry R low mid deep hmd) : Prop :=
  IsClosed D.Aplus ∧
  retainedSet R mid ⊆ D.Aplus ∧
  retainedSet R deep ⊆ D.Aplus ∧
  D.Aplus ⊆ retainedSet R low ∧
  (∀ x y : physicalTrace R (bottom (U:Set P)) deep,
    physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk x) =
      physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk y) →
    JoinedIn (bottom (U:Set P) ⁻¹' D.Aplus) x.val y.val) ∧
  (∀ x y : physicalTrace R (top (U:Set P)) deep,
    physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk x) =
      physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk y) →
    JoinedIn (top (U:Set P) ⁻¹' D.Aplus) x.val y.val)

/-- From a real stage witness, every statement of the finite control contract
is proved, including both ALL-points conclusions. -/
theorem finite_stage_control (D : FiniteStageGeometry R low mid deep hmd) (hlo : low ≤ mid) :
    FiniteStageControl R D :=
  ⟨D.Aplus_closed,D.middle_subset_Aplus,D.deep_subset_Aplus,D.Aplus_subset_lower hlo,
    D.bottom_uniform_connectivity,D.top_uniform_connectivity⟩

/-- Actual finite π₀-relation augmentation from the SAME ORIGINAL R alone.
The SAME original protected-family j/k and ALL original B/C/Q/F/G/N geometry
are witnesses. No endpoints, edge connections, selected augmentation, topology
certificates or desired relation-control conclusions are input hypotheses.
This does NOT assert a rounded manifold, global π₀ isomorphism, an index-one
exchange, a product structure, DET or the original Poincaré theorem. -/
theorem exists_original_finite_pi0_augmentation (R : OriginalRealization U) :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      ∃ hjk : ∀ n : ℕ, j n < k n ∧ k n < j (n+1),
      ∀ n : ℕ, ∃ D : FiniteStageGeometry R (j n) (k n) (j (n+1)) (hjk n).2.le,
        FiniteStageControl R D := by
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hsupply⟩ := exists_original_family_supply R
  refine ⟨j,k,hj0,hjmono,hjcofinal,hjk,?_⟩
  intro n
  obtain ⟨D⟩ := exists_finite_stage_geometry R hjk hsupply n
  exact ⟨D,finite_stage_control D (hjk n).1.le⟩

end Poincare4D.OriginalFinitePi0Augmentation
