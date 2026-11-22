import I3CDoubleFlow
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
open Manifold

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Topology.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus I3RelativeNormal I3MarkedAmbient
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
  {S : OriginalMarkedNormalField E K}

theorem DoubleFlowRead.rank_at_zero (F : DoubleFlowRead S) (z : Circle) :
    Injective (mfderiv radialModel productModel F.read (z,0)) := by
  let w := diskBoundaryRead E K z
  let Wd := mfderiv nativeModel productModel capInProduct w
  let Cd := mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z
  let e : Circle → Circle × ℝ := fun z => (z,0)
  let j : ℝ → Circle × ℝ := fun t => (z,t)
  have he : ContMDiff (𝓡 1) radialModel ∞ e := contMDiff_id.prodMk contMDiff_const
  have hj : ContMDiff 𝓘(ℝ) radialModel ∞ j := contMDiff_const.prodMk contMDiff_id
  have heD (u : TangentSpace (𝓡 1) z) : mfderiv (𝓡 1) radialModel e z u = (u,0) := by
    have h := mfderiv_prodMk
      (mdifferentiableAt_id (I := 𝓡 1) (x := z))
      (mdifferentiableAt_const (I := 𝓡 1) (I' := 𝓘(ℝ)) (x := z) (c := (0:ℝ)))
    rw [mfderiv_id, mfderiv_const] at h
    exact DFunLike.congr_fun h u
  have hjD : mfderiv 𝓘(ℝ) radialModel j 0 1 = (0,1) := by
    have h := mfderiv_prodMk
      (mdifferentiableAt_const (I := 𝓘(ℝ)) (I' := 𝓡 1) (x := (0:ℝ)) (c := z))
      (mdifferentiableAt_id (I := 𝓘(ℝ)) (x := (0:ℝ)))
    rw [mfderiv_const, mfderiv_id] at h
    exact DFunLike.congr_fun h (1:ℝ)
  have hc : F.read ∘ e = capInProduct ∘ diskBoundaryRead E K := funext F.initial
  have hComp := mfderiv_comp z (F.smooth.mdifferentiableAt (by simp) (x := (z,0)))
    (he.mdifferentiableAt (by simp) (x := z))
  rw [hc, mfderiv_comp z (capInProduct_smooth.mdifferentiableAt (by simp) (x := w))
    ((diskBoundaryRead_smooth E K).mdifferentiableAt (by simp) (x := z))] at hComp
  have htime := mfderiv_comp (0:ℝ) (F.smooth.mdifferentiableAt (by simp) (x := (z,0)))
    (hj.mdifferentiableAt (by simp) (x := (0:ℝ)))
  have hWD : Injective Wd := capInProduct_rank _
  have hNormal : Wd (S.field z).2 ∉ LinearMap.range (Wd.comp Cd).toLinearMap := by
    rintro ⟨u, hu⟩
    exact S.normal z ⟨u, hWD hu⟩
  apply injective_of_transverse_radial_column _ (Wd.comp Cd)
    (hWD.comp (diskBoundaryRead_derivative_injective E K z)) _ hNormal
  · intro u
    have h := DFunLike.congr_fun hComp u
    change (Wd.comp Cd) u =
      mfderiv radialModel productModel F.read (z,0) (mfderiv (𝓡 1) radialModel e z u) at h
    rw [heD] at h
    exact h.symm
  · have h := DFunLike.congr_fun htime (1:ℝ)
    change mfderiv 𝓘(ℝ) productModel (fun t => F.read (z,t)) 0 1 =
      mfderiv radialModel productModel F.read (z,0) (mfderiv 𝓘(ℝ) radialModel j 0 1) at h
    rw [hjD, F.velocity] at h
    exact h.symm

theorem DoubleFlowRead.immersionAt_zero (F : DoubleFlowRead S) (z : Circle) :
    IsImmersionAt radialModel productModel ∞ F.read (z,0) :=
  DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) F.smooth _ (F.rank_at_zero z)

theorem DoubleFlowRead.rank_near_circle (F : DoubleFlowRead S) :
    ∃ ε ∈ Ioc 0 F.width, ∀ x ∈ radialDomain ε,
      Injective (mfderiv radialModel productModel F.read x) := by
  let G := {x | IsImmersionAt radialModel productModel ∞ F.read x}
  have hG : IsOpen G := IsOpen.isImmersionAt
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : Circle, (z,t) ∈ G := by
    have h := (isCompact_univ : IsCompact (univ : Set Circle)).eventually_forall_of_forall_eventually
      (P := fun t z => (z,t) ∈ G) (by
        intro z _
        have ho : IsOpen ((fun w : ℝ × Circle => (w.2,w.1)) ⁻¹' G) := hG.preimage continuous_swap
        exact ho.mem_nhds (show ((0:ℝ),z) ∈ (fun w : ℝ × Circle => (w.2,w.1)) ⁻¹' G from
          F.immersionAt_zero z))
    filter_upwards [h] with t ht
    exact fun z => ht z (mem_univ z)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp he
  let ε := min F.width (r/2)
  have hε : 0 < ε := lt_min F.width_pos (half_pos hr)
  refine ⟨ε, ⟨hε, min_le_left ..⟩, ?_⟩
  intro x hx
  have ht : x.2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.2.1]
    exact (hx.2.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  exact (hB ht x.1).mfderiv_injective (by simp)

theorem DoubleFlowRead.locally_inj_at_zero (F : DoubleFlowRead S) (z : Circle) :
    ∃ O : Set (Circle × ℝ), IsOpen O ∧ (z,0) ∈ O ∧ InjOn F.read O := by
  let h := F.immersionAt_zero z
  let e := h.domChart.extend radialModel
  let c := h.codChart.extend productModel
  refine ⟨h.domChart.source, h.domChart.open_source, h.mem_domChart_source, ?_⟩
  intro x hx y hy hxy
  have hex : x ∈ e.source := by simpa [e, OpenPartialHomeomorph.extend_source] using hx
  have hey : y ∈ e.source := by simpa [e, OpenPartialHomeomorph.extend_source] using hy
  have hRead (a : Circle × ℝ) (ha : a ∈ e.source) :
      c (F.read a) = h.equiv (e a,0) := by
    have hC := h.writtenInCharts (e.map_source ha)
    change c (F.read (e.symm (e a))) = h.equiv (e a,0) at hC
    rwa [e.left_inv ha] at hC
  apply e.injOn hex hey
  have hC : h.equiv (e x,0) = h.equiv (e y,0) :=
    (hRead x hex).symm.trans ((congrArg c hxy).trans (hRead y hey))
  exact congrArg Prod.fst (h.equiv.injective hC)

end Poincare4D.H1.Handle.I3C
