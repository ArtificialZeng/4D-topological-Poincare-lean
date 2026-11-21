import I3UCutChecks
import I3UInteriorPi1
import I3CHalfArcSite

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I5X

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Exercise the closed-tail topological calculation on the cylinder's
actual interior cut and a genuine handle result. -/
theorem cylinder_internal_cut_topology :
    ∃ (M : InteriorExchange univ boundaryWitnessNeat) (r : M.Result),
      M.site.disk = cutWitnessResult.read '' cutWitnessCircle.closedCut ∧
        ((M.mode = .attach ∧ ∃ h : witnessTail ⊆ r.tail, pi1Surj witnessTail r.tail h) ∨
          (M.mode = .subtract ∧ ∃ h : r.tail ⊆ witnessTail, Pi1Iso r.tail witnessTail h)) := by
  obtain ⟨M,hSite,⟨r⟩⟩ := cylinder_internal_cut_nonvacuity
  have hm : M.mode = .attach ∨ M.mode = .subtract := by
    cases M with
    | mk mode site index placement window open_window disk_in band_in =>
      cases mode <;> simp
  refine ⟨M,r,hSite,?_⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨hm,by simpa only [hm,Nested] using r.nested,interior_attach_tail_pi1_surj M r hm⟩
  · exact Or.inr ⟨hm,by simpa only [hm,Nested] using r.nested,interior_subtract_tail_pi1_iso M r hm⟩

private def axisOne : Euclidean4 := EuclideanSpace.single 1 1

private def halfArc (t : ℝ) : W witnessU :=
  witnessPoint ((t * (t - 1)) • witnessNormal + t • axisOne,0)

private theorem halfArc_smooth : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ halfArc := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t * (t - 1)) • witnessNormal + t • axisOne) :=
    ((contDiff_id.mul (contDiff_id.sub contDiff_const)).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  exact witnessPoint_smooth.comp (h.contMDiff.prodMk contMDiff_const)

private def readAxis (w : W witnessU) : ℝ := witnessCoord 1 w.val.1

private theorem readAxis_smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ readAxis :=
  (witnessCoord 1).contDiff.contMDiff.comp
    (contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen witnessU)))

private theorem halfArc_axis : readAxis ∘ halfArc = id := by
  funext t
  change witnessCoord 1 ((t * (t - 1)) • witnessNormal + t • axisOne) = t
  simp [axisOne,witnessNormal,witnessCoord]

private theorem halfArc_scalar : boundaryWitnessNeat.ρ ∘ halfArc = fun t : ℝ => t * (t - 1) := by
  funext t
  change witnessCoord 0 ((t * (t - 1)) • witnessNormal + t • axisOne) = (t * (t - 1))
  simp [axisOne,witnessNormal,witnessCoord]

private theorem halfArc_deriv (t : ℝ) :
    deriv (boundaryWitnessNeat.ρ ∘ halfArc) t = t - 1 + t := by
  rw [halfArc_scalar]
  have h : HasDerivAt (fun x : ℝ => x * (x - 1)) (1 * (t - 1) + t * 1) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)
  simpa using h.deriv

private theorem halfArc_side (t : ℝ) : halfArc t ∈ sideSet witnessU .bottom :=
  ⟨(t * (t - 1)) • witnessNormal + t • axisOne,rfl⟩

private theorem halfArc_feet : JoinedIn (frontier witnessTail) (halfArc 0) (halfArc 1) := by
  let γ (t : unitInterval) := witnessPoint ((t.val : ℝ) • axisOne,0)
  have hg : Continuous γ :=
    witnessPoint_smooth.continuous.comp ((continuous_subtype_val.smul continuous_const).prodMk continuous_const)
  refine ⟨⟨⟨γ,hg⟩,?_,?_⟩,?_⟩
  · change γ 0 = halfArc 0
    apply Subtype.ext
    simp [γ,halfArc,witnessPoint]
  · change γ 1 = halfArc 1
    apply Subtype.ext
    simp [γ,halfArc,witnessPoint]
  · intro t
    change γ t ∈ frontier witnessTail
    rw [neat_frontier_eq boundaryWitnessNeat]
    change witnessCoord 0 (t.val • axisOne) = 0
    simp [axisOne,witnessCoord]

/-- A nonconstant flat arc of the cylinder's bottom has a genuine half
exchange result with the exact prescribed core. -/
theorem cylinder_half_cut_nonvacuity :
    ∃ M : HalfExchange univ boundaryWitnessNeat, M.side = .bottom ∧
      M.site.disk = halfArc '' Icc 0 1 ∧ Nonempty M.Result := by
  have hInj : Injective halfArc := by
    intro x y he
    exact (congrFun halfArc_axis x).symm.trans
      ((congrArg readAxis he).trans (congrFun halfArc_axis y))
  have hRank (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) nativeModel halfArc t 1 ≠ 0 := by
    intro h
    have hh := mfderiv_comp t (readAxis_smooth.mdifferentiableAt (by simp))
      (halfArc_smooth.mdifferentiableAt (by simp))
    have h1 := DFunLike.congr_fun hh 1
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h,map_zero] at h1
    rw [halfArc_axis,mfderiv_id] at h1
    change (1 : ℝ) = 0 at h1
    exact one_ne_zero h1
  have hZ (t : ℝ) : boundaryWitnessNeat.ρ (halfArc t) = t * (t - 1) :=
    congrFun halfArc_scalar t
  obtain ⟨M,hSide,_,hSite⟩ := half_exchange_of_interval_on_side (B := univ) isOpen_univ Subset.rfl
    .bottom halfArc halfArc_smooth (a := 0) (b := 1) zero_lt_one hInj.injOn
    (fun t _ => hRank t) (fun t _ => ⟨mem_univ _,halfArc_side t⟩)
    (by change boundaryWitnessNeat.ρ (halfArc 0) = 0; rw [hZ]; norm_num)
    (by change boundaryWitnessNeat.ρ (halfArc 1) = 0; rw [hZ]; norm_num)
    (by rw [halfArc_deriv]; norm_num) (by rw [halfArc_deriv]; norm_num)
    (fun t ht => by change boundaryWitnessNeat.ρ (halfArc t) ≠ 0
                    rw [hZ]
                    exact mul_ne_zero ht.1.ne' (sub_ne_zero.mpr ht.2.ne))
    halfArc_feet
  exact ⟨M,hSide,hSite,M.result_nonempty⟩

end Poincare4D.H1.Handle.I3U
