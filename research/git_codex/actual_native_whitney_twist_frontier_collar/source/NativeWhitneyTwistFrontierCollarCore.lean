import NativeWhitneyTwistFrontierCollarLiteral
import CompactInjectionRoom
import LocalCollarInjection

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistFrontierCollar
open WholeWhitneyCollar (Plane lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualEmbeddedNormalNeighborhood (compact_injection_room)
open ActualEmbeddedCollarGenericDisk (exists_open_injOn_of_native_rank_at)

/-- In an actual interior chart, openness of injectivity of the Euclidean
first derivative supplies full rank throughout a source neighborhood. -/
private theorem native_rank_interior_room {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (z : ℂ)
    (hr : Injective (mfderiv IPlane JFour d z)) (hi : JFour.IsInteriorPoint (d z)) :
    z ∈ interior {y | Injective (mfderiv IPlane JFour d y) ∧ JFour.IsInteriorPoint (d y)} := by
  let e := nativeInteriorChart (d z)
  let c := e ∘ d
  let A := d ⁻¹' e.source
  let O : Set (ℂ →L[ℝ] Ambient) := {L | Injective L}
  let I : Set X := {x | JFour.IsInteriorPoint x}
  have hA : IsOpen A := e.open_source.preimage hd.continuous
  have hI : IsOpen I := JFour.isOpen_interior (n:=∞) (by simp)
  have hz : z ∈ A := mem_nativeInteriorChart_source (d z) hi
  have hc : ContDiffOn ℝ ∞ c A :=
    (e.contMDiffOn.comp hd.contMDiffOn (fun _ hy => hy)).contDiffOn
  have hAO : IsOpen (A ∩ fderiv ℝ c ⁻¹' O) :=
    (hc.continuousOn_fderiv_of_isOpen hA (by simp)).isOpen_inter_preimage
      hA ContinuousLinearMap.isOpen_injective
  have hzO : z ∈ A ∩ fderiv ℝ c ⁻¹' O := ⟨hz,chart_injective_derivative e d hz hr⟩
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset ((hAO.inter (hI.preimage hd.continuous)).mem_nhds ⟨hzO,hi⟩) ?_
  intro y hy
  have hNative : Injective (mfderiv IPlane ICoord (e ∘ d) y) :=
    (self_mfderiv_injective_iff c y).mpr hy.1.2
  have he := (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy.1.1)).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [mfderiv_comp y he (hd.mdifferentiableAt (by simp))] at hNative
  refine ⟨?_,hy.2⟩
  intro v w hvw
  apply hNative
  exact congrArg (mfderiv JFour ICoord e (d y)) hvw

/-- The compact original frontier and its clean fibers produce a smaller
embedded room in the actual corrected map and a physical exterior separator. -/
theorem nativeWhitneyTwistFrontierCollarTarget_holds : nativeWhitneyTwistFrontierCollarTarget := by
  intro X ι _ _ _ _ S g R E i j D C
  let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
  let F := planeCoordinates ⁻¹' frontier lens
  let I : Set X := {x | JFour.IsInteriorPoint x}
  let G : Set ℂ := {z | Injective (mfderiv IPlane JFour d z) ∧ JFour.IsInteriorPoint (d z)}
  have hd : ContMDiff IPlane JFour ∞ d := C.twist.smooth
  have hI : IsOpen I := JFour.isOpen_interior (n:=∞) (by simp)
  have hCompact (A : Set Plane) (hA : IsCompact A) : IsCompact (planeCoordinates ⁻¹' A) := by
    rw [show planeCoordinates ⁻¹' A = planeCoordinates.symm '' A by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨q,hq,rfl⟩
        change planeCoordinates (planeCoordinates.symm q) ∈ A
        rwa [planeCoordinates.apply_symm_apply]]
    exact hA.image planeCoordinates.symm.continuous
  have hF : IsCompact F := hCompact _
    (isCompact_lens.of_isClosed_subset isClosed_frontier isCompact_lens.isClosed.frontier_subset)
  have hLens : IsCompact complexLens := hCompact lens isCompact_lens
  have hFL : F ⊆ complexLens := fun _ hz => isCompact_lens.isClosed.frontier_subset hz
  have hRank (z : ℂ) (hz : z ∈ F) : z ∈ G :=
    ⟨C.twist.rank z (hFL hz),C.twist.homotopy_interior 1 z (hFL hz)⟩
  have hFInj : InjOn d F := fun x hx y hy hxy =>
    C.twist.whole_boundary_clean x hx y (hFL hy) hxy
  obtain ⟨W,hW,hFW,hWInj⟩ := compact_injection_room d F hF
    (fun _ _ => hd.continuous.continuousAt)
    (fun z hz => by
      obtain ⟨T,hT,hzT,hTInj⟩ := exists_open_injOn_of_native_rank_at d z hd.contMDiffAt
        (hRank z hz).1 (hRank z hz).2
      exact ⟨T,hT.mem_nhds hzT,hTInj⟩) hFInj
  have hFG : F ⊆ interior G := fun z hz => native_rank_interior_room d hd z
    (hRank z hz).1 (hRank z hz).2
  obtain ⟨U,hU,hFU,hUW,hUc⟩ := exists_open_between_and_isCompact_closure hF
    (hW.inter isOpen_interior) (fun z hz => ⟨hFW hz,hFG hz⟩)
  have hUInj : InjOn d (closure U) := hWInj.mono (hUW.trans inter_subset_left)
  have hUG : closure U ⊆ G := hUW.trans (inter_subset_right.trans interior_subset)
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hUc
  have hEmb : IsClosedEmbedding (fun z : closure U => d z.val) :=
    (hd.continuous.comp continuous_subtype_val).isClosedEmbedding (injOn_iff_injective.mp hUInj)
  let B := d '' (complexLens \ U)
  have hB : IsClosed B := ((hLens.diff hU).image hd.continuous).isClosed
  let V := I \ B
  have hVFront : d '' F ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨(hRank z hz).2,?_⟩
    rintro ⟨y,hy,he⟩
    exact hy.2 ((C.twist.whole_boundary_clean z hz y hy.1 he.symm) ▸ hFU hz)
  exact ⟨U,V,hU,hFU,hUc,hd,(fun z hz => hUG hz),hEmb,
    hEmb.isEmbedding.comp (IsEmbedding.inclusion subset_closure),C.twist.whole_frontier_fixed 1,
    hI.sdiff hB,hVFront,sdiff_subset,Set.disjoint_left.mpr (fun _ hv hb => hv.2 hb)⟩

end Poincare4D.ActualNativeWhitneyTwistFrontierCollar
