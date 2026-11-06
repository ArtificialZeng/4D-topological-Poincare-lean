import NativeWhitneyCleanCapLedgerLiteral
import NativeWhitneyTwistSelfPairsCore
import OriginalMixedPreparationCore
import OriginalMixedCollaredCore
import OriginalMixedTransportCore
import CrossFiniteOpenFamily
import CompactDiskSphereCoverCore
import TargetCurveRankCore
import CircleBoundaryParameter

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCleanCapLedger
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneyTwistSelfPairs (nativeWhitneyTwistSelfPairsTarget_holds)
open ActualOriginalMixedTransversality
  (originalMixedTransportTarget_holds finite_plane_mixed_coincidences)
open ActualCrossFiniteOpenControls (finiteFixedSheetsFiniteOpenControlsTarget_holds)
open ActualCompactDiskSphereCover (compactDiskSphereCoverTarget_holds)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualTargetCurveRankExclusion (theta smooth_theta target_curve_disjoint_of_native_mixed)
open ActualControlledBoundarySelfCleaning (boundaryCircle boundaryCircle_smooth boundaryCircle_covers)
open ActualImmersionSelfPairs (doublePointImages selfPairs)
open ActualCollaredFiniteHits (replacement_eq_outside)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

private theorem scaled_boundaryCircle_covers (R : ℝ) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
    ∃ t ∈ Icc (0 : ℝ) 1, R • boundaryCircle t = z := by
  have hn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
  by_cases hR : R = 0
  · have hz0 : z = 0 := norm_eq_zero.mp (hn.trans hR)
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [hR,hz0]⟩
  have hR0 : 0 ≤ R := hn ▸ norm_nonneg z
  have hpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR)
  have hunit : R⁻¹ • z ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hpos,hn,
      inv_mul_cancel₀ hR]
  obtain ⟨t,ht,hcircle⟩ := boundaryCircle_covers _ hunit
  refine ⟨t,ht,?_⟩
  rw [hcircle,smul_smul,mul_inv_cancel₀ hR,one_smul]

theorem nativeWhitneyCleanCapLedgerTarget_holds :
    nativeWhitneyCleanCapLedgerTarget := by
  intro X ι _ _ _ _ S g R E i j D C hg hDbl d x s h V P A O cap Q K hA hO hKO hOI hCap hQ hdQ
  have hLens : IsCompact complexLens :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
  have hFrontier : IsCompact (frontier complexLens) :=
    hLens.of_isClosed_subset isClosed_frontier hLens.isClosed.frontier_subset
  have hClean : ∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, d z = d y → z = y := by
    intro z hz y hy hEq
    have he : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
      planeCoordinates.toHomeomorph.preimage_frontier lens
    exact C.twist.whole_boundary_clean z (he.symm ▸ hz) y hy hEq
  obtain ⟨_,_,hSelf,hTrip,_⟩ := nativeWhitneyTwistSelfPairsTarget_holds X ι S g R E i j
    D C.Ψ C.ε C.r C.δ C.V C.m C.original_open_inverse C.exterior_avoid C.twist
  have hOcompact : IsCompact (closure O) :=
    hLens.of_isClosed_subset isClosed_closure (hOI.trans interior_subset)
  let B (b : Bool) : Set ℂ := b.rec (closure O ∩ closure A) (closure O)
  let T (b : Bool) : Set X := b.rec capᶜ Qᶜ
  have hB : ∀ b, IsCompact (B b) := fun
    | false => hOcompact.inter_right isClosed_closure
    | true => hOcompact
  have hCapCompact : IsCompact cap := (isCompact_closedBall _ _).image hg.continuous
  have hT : ∀ b, IsOpen (T b) := fun
    | false => hCapCompact.isClosed.isOpen_compl
    | true => hQ.isClosed.isOpen_compl
  have hdBT : ∀ b, MapsTo d (B b) (T b) := fun
    | false => fun z hz => hCap z ⟨hz.2,hOI hz.1⟩
    | true => hdQ
  have hCapSource : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  obtain ⟨_r,q,_hr,_hq,hqSmooth,hCover⟩ :=
    compactDiskSphereCoverTarget_holds (closedBall (0 : ℂ) R) hCapSource
  let γ : ℝ → X := g ∘ fun t => R • boundaryCircle t
  have hγ : ContMDiff 𝓘(ℝ, ℝ) JFour ∞ γ :=
    hg.comp (contMDiff_iff_contDiff.mpr (boundaryCircle_smooth.const_smul R))
  let Dbl := doublePointImages g (closedBall (0 : ℂ) R)
  let : Fintype Dbl := hDbl.fintype
  let fixed : Bool ⊕ Dbl → CellBoundary 3 → X
    | .inl false => g ∘ q
    | .inl true => γ ∘ theta
    | .inr p => fun _ => p.val
  have hFixed (p : Bool ⊕ Dbl) : ContMDiff SphereModel JFour ∞ (fixed p) := by
    rcases p with b | p
    · cases b
      · exact hg.comp hqSmooth
      · exact hγ.comp smooth_theta
    · exact contMDiff_const
  obtain ⟨β,hβ,hRank,hInterior,hβSelf,hβTrip,hβClean,hRel,hFixedMixed,hβBT⟩ :=
    finiteFixedSheetsFiniteOpenControlsTarget_holds X (Bool ⊕ Dbl) Bool fixed d hFixed
      C.twist.smooth complexLens K O (frontier complexLens) B T hLens (hLens.diff hA)
      sdiff_subset hKO hO hFrontier hLens.isClosed.frontier_subset C.twist.rank
      (C.twist.homotopy_interior 1) hSelf hTrip hClean hB hT hdBT
  obtain ⟨hPlane,hCompl⟩ := originalMixedTransportTarget_holds X β g q hβ hg hqSmooth
    K (closedBall (0 : ℂ) R) hCover (hFixedMixed (.inl false))
  have hPairs := finite_plane_mixed_coincidences β g hβ hg K (closedBall (0 : ℂ) R)
    (hLens.diff hA) hCapSource hPlane
  have hAvoidRimK :=
    target_curve_disjoint_of_native_mixed β γ hβ hγ K (hFixedMixed (.inl true))
  have hAvoidDblK (p : Dbl) (z : ℂ) (hz : z ∈ K) : β z ≠ p.val :=
    target_curve_disjoint_of_native_mixed β (fun _ => p.val) hβ contMDiff_const
      K (hFixedMixed (.inr p)) z hz 0 ⟨le_rfl,zero_le_one⟩
  have hOutside : EqOn β d (closure O)ᶜ := fun _ hz =>
    replacement_eq_outside hRel (fun hzo => hz (subset_closure hzo))
  have hβQ : MapsTo β (closure O) Qᶜ := hβBT true
  have hβA : MapsTo β (closure O ∩ closure A) capᶜ := hβBT false
  have hHit (z : ℂ) (hz : z ∈ interior complexLens) (hc : β z ∈ cap) : z ∈ K := by
    refine ⟨interior_subset hz,?_⟩
    intro hzA
    by_cases hzO : z ∈ closure O
    · exact hβA ⟨hzO,subset_closure hzA⟩ hc
    · rw [hOutside hzO] at hc
      exact hCap z ⟨subset_closure hzA,hz⟩ hc
  have hAvoidRim : Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,hgy⟩
    have hzK := hHit z hz ⟨y,sphere_subset_closedBall hy,hgy⟩
    obtain ⟨t,ht,hyt⟩ := scaled_boundaryCircle_covers R y hy
    exact hAvoidRimK z hzK t ht (hgy.symm.trans (congrArg g hyt).symm)
  have hDblCap : Dbl ⊆ cap := by
    rintro v ⟨a,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p.1,hp.1,rfl⟩
  have hAvoidDbl : Disjoint (β '' interior complexLens) Dbl := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ hzD
    exact hAvoidDblK ⟨β z,hzD⟩ z (hHit z hz (hDblCap hzD)) rfl
  have hCapUnique (z : ℂ) (hz : z ∈ interior complexLens)
      (y : ℂ) (hy : y ∈ closedBall (0 : ℂ) R) (he : β z = g y) :
      y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y) := by
    have hzImage : β z ∈ β '' interior complexLens := ⟨z,hz,rfl⟩
    constructor
    · rw [← closedBall_sdiff_sphere]
      exact ⟨hy,fun hs => disjoint_left.mp hAvoidRim hzImage ⟨y,hs,he.symm⟩⟩
    · intro y' hy' he'
      by_contra hne
      have hp : (y',y) ∈ selfPairs g (closedBall (0 : ℂ) R) := ⟨hy',hy,hne,he'⟩
      have hv : β z ∈ Dbl := ⟨y',⟨(y',y),hp,rfl⟩,he'.trans he.symm⟩
      exact disjoint_left.mp hAvoidDbl hzImage hv
  have hOldCell (q : _) {z : ℂ} (hz : d z ∈ mixedCell (P q).plumbing) :
      z ∉ closure O := fun ho => hdQ ho (mem_iUnion.mpr ⟨q,hz⟩)
  have hNewCell (q : _) {z : ℂ} (hz : β z ∈ mixedCell (P q).plumbing) :
      z ∉ closure O := fun ho => hβQ ho (mem_iUnion.mpr ⟨q,hz⟩)
  refine ⟨β,hβ,hRank,hInterior,hβSelf,hβTrip,hβClean,hRel,hOutside,hβQ,?_,hHit,?_,?_,?_,
    hAvoidRim,hAvoidDbl,hCapUnique⟩
  · intro q
    constructor
    · rw [← (P q).disk_original_preimage]
      ext z
      constructor
      · rintro ⟨hz,hcell⟩
        refine ⟨hz,?_⟩
        change β z ∈ mixedCell (P q).plumbing at hcell
        change d z ∈ mixedCell (P q).plumbing
        rwa [hOutside (hNewCell q hcell)] at hcell
      · rintro ⟨hz,hcell⟩
        refine ⟨hz,?_⟩
        change β z ∈ mixedCell (P q).plumbing
        rw [hOutside (hOldCell q hcell)]
        exact hcell
    · ext p
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hc⟩
        exact ⟨⟨z,hz,(hOutside (hNewCell q hc)).symm⟩,hc⟩
      · rintro ⟨⟨z,hz,rfl⟩,hc⟩
        exact ⟨⟨z,hz,hOutside (hOldCell q hc)⟩,hc⟩
  · intro p hp heq
    exact hPlane p ⟨hHit p.1 hp.1 ⟨p.2,hp.2,heq.symm⟩,hp.2⟩ heq
  · intro z hz y hy heq
    exact hCompl z (hHit z hz ⟨y,hy,heq⟩) y hy heq
  · apply hPairs.subset
    rintro p ⟨hz,hy,heq⟩
    exact ⟨hHit p.1 hz ⟨p.2,hy,heq.symm⟩,hy,heq⟩

end Poincare4D.ActualNativeWhitneyCleanCapLedger
#print axioms Poincare4D.ActualNativeWhitneyCleanCapLedger.nativeWhitneyCleanCapLedgerTarget_holds
