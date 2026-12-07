import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_06_MeridianProjectionObstruction4D

/-! A raw-model carrier exit theorem: every continuous filling of the
degree-one B circle in the whole lifted raw model framing must meet
the forbidden sheet. It need not be a normal graph or an immersion. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}

def cdxUltra25B_rawModel (m : Qv.Q.S.κ) (p : StandardHandle) : M :=
  (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p)

theorem cdxUltra25B_rawModel_embedding (m : Qv.Q.S.κ) :
    IsEmbedding (cdxUltra25B_rawModel (Qv := Qv) m) := by
  have : CompactSpace StandardHandle := inferInstance
  have h4 (p : StandardHandle) : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p,rfl⟩))
  have hc : Continuous (cdxUltra25B_rawModel (Qv := Qv) m) :=
    ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).comp_continuous
      swarmModelMeridianB.framing.continuous h4
  have hi : Function.Injective (cdxUltra25B_rawModel (Qv := Qv) m) := fun p q h =>
    swarmMeridianB_handle_injective ((Qv.Q.cornerChart m).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart m).scale_four.le (h4 p) (h4 q) h)
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- Degree-one boundary data force a sheet hit for any filling kept in
the full raw carrier, even when it is not given by a normal graph. -/
theorem cdxUltra25B_rawCarrier_filling_hits_sheet
    (m : Qv.Q.S.κ) (F : C(ClosedD2,M))
    (hSub : Set.range F ⊆ Set.range (cdxUltra25B_rawModel (Qv := Qv) m))
    (hBdy : ∀ z : BoundaryS1, ∃ w : ClosedD2,
      F (boundaryS1ToD2 z) = cdxUltra25B_rawModel (Qv := Qv) m (boundaryS1ToD2 z,w)) :
    ∃ u : ClosedD2, F u ∈ Set.range (Qv.Q.S.F' (Qv.Q.S.whitneyPair m).firstDisc).core := by
  let L := cdxUltra25B_rawModel (Qv := Qv) m
  let e := (cdxUltra25B_rawModel_embedding (Qv := Qv) m).toHomeomorph
  let f (u : ClosedD2) : Set.range L := ⟨F u,hSub ⟨u,rfl⟩⟩
  have hf : Continuous f := F.continuous.subtype_mk _
  let p (u : ClosedD2) : StandardHandle := e.symm (f u)
  have hp : Continuous p := e.symm.continuous.comp hf
  have hval (u : ClosedD2) : L (p u) = F u :=
    congrArg Subtype.val (e.apply_symm_apply (f u))
  let π (u : ClosedD2) : Euc 2 := (p u).1.1
  have hπ : Continuous π := continuous_subtype_val.comp (continuous_fst.comp hp)
  have hπb (z : BoundaryS1) : π (boundaryS1ToD2 z) = z.1 := by
    obtain ⟨w,hw⟩ := hBdy z
    have he : p (boundaryS1ToD2 z) = (boundaryS1ToD2 z,w) :=
      (cdxUltra25B_rawModel_embedding (Qv := Qv) m).injective
        ((hval _).trans hw)
    exact congrArg (fun q : StandardHandle => q.1.1) he
  obtain ⟨u,hu⟩ := cdx25B_disk_extension_hits_zero π hπ hπb
  have he : (p u).1 = cdxUltra25B_diskCenter := Subtype.ext hu
  refine ⟨u,?_⟩
  have hEq : F u = L (cdxUltra25B_diskCenter,(p u).2) := by
    rw [← hval u, ← he]
  rw [hEq]
  exact cdxUltra25B_model_center_fibre_hits_sheet (Qv := Qv) m (p u).2

/-- Any obstacle-disjoint cap with this degree-one boundary must leave
the entire lifted raw B carrier; not just its central normal fibre. -/
theorem cdxUltra25B_cap_must_exit_rawCarrier
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) (m : Qv.Q.S.κ)
    (hBdy : ∀ z : BoundaryS1, ∃ w : ClosedD2,
      C.disc.core (boundaryS1ToD2 z) =
        cdxUltra25B_rawModel (Qv := Qv) m (boundaryS1ToD2 z,w)) :
    ∃ u : ClosedD2, C.disc.core u ∉ Set.range (cdxUltra25B_rawModel (Qv := Qv) m) := by
  by_contra! h
  obtain ⟨u,hu⟩ := cdxUltra25B_rawCarrier_filling_hits_sheet (Qv := Qv) m C.disc.core
    (fun x hx => by rcases hx with ⟨v,rfl⟩; exact h v) hBdy
  exact Set.disjoint_left.mp C.disc.disjoint_K (C.disc.range_core_subset ⟨u,rfl⟩)
    (Or.inr (mem_iUnion.mpr ⟨(Qv.Q.S.whitneyPair m).firstDisc,hu⟩))

section ActualParallel

variable {η_cap η_pre2 η_sep : ControlRadius}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- For every genuine B-side parallel branch, the complete half-collar
has raw-model coordinates with the norm-preserving puncture reparametrization. -/
theorem cdxUltra25B_parallelB_outer_raw
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (u : ClosedD2) (hu : (1/2 : ℝ) ≤ ‖(u : Euc 2)‖) :
    let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    ∃ (v w : ClosedD2), v.1 = swarmPuncDiskDiffeo2D.toEquiv u.1 ∧
      (sep.C_parB k j h).disc.core u = cdxUltra25B_rawModel (Qv := Qv) m (v,w) := by
  dsimp only
  let j' := j.cast (sep.hG_eq k)
  let l := S1.parTorusLabel k j' h
  let sgn := S1.parTorusSgn k j' h
  let hb := S1.parTorus_bounds k j' h
  let C := outCaps.toF3S2.clean.capB l
  have hcol : (sep.C_parB k j h).disc.core u =
      (C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.core u :=
    (sep.hCpar_collar k j h (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).2
  let v : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
    rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2⟩
  let w : ClosedD2 := ⟨SwarmV5.swarmCapOffset (-(8 * S1.parTorusAlpha k j' h)), by
    rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
    exact (extra05E_abs_neg_eight_le_half hb.1).trans (by norm_num)⟩
  have hcore : (C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.core u =
      C.disc.framing (v, w) := by
    let D := C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2
    change D.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = C.disc.framing (v, w)
    rw [← D.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact (C.swarm_parallel_coreMap_eq_v5 sgn
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 u.1).trans (C.disc.extMap_eq (v, w))
  have hv : (1/2 : ℝ) ≤ ‖(v : Euc 2)‖ := by
    change (1/2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖
    rwa [norm_swarmPuncDiskDiffeo2D]
  exact ⟨v,w,rfl,hcol.trans (hcore.trans (outCaps.toF3S2.clean.capB_outer_eq l (v,w) hv))⟩

/-- In every actual separated B parallel cap, at least one strict inner-half
core point is outside its target corner's full raw B-meridian carrier.
This holds for every choice of separated caps. -/
theorem cdxUltra25B_parallelB_inner_exits_rawCarrier
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    ∃ u : ClosedD2, ‖(u : Euc 2)‖ < 1/2 ∧
      (sep.C_parB k j h).disc.core u ∉ Set.range (cdxUltra25B_rawModel (Qv := Qv) m) := by
  dsimp only
  let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
  let C := sep.C_parB k j h
  let ψ := swarmPuncDiskDiffeo2D.toEquiv
  have hψ_norm (u : Euc 2) : ‖ψ.symm u‖ = ‖u‖ := by
    have he := norm_swarmPuncDiskDiffeo2D (ψ.symm u)
    change ‖ψ (ψ.symm u)‖ = ‖ψ.symm u‖ at he
    rw [ψ.apply_symm_apply] at he
    exact he.symm
  let inv (u : ClosedD2) : ClosedD2 := ⟨ψ.symm u.1,
    mem_closedBall_zero_iff.mpr ((hψ_norm u.1).trans_le (mem_closedBall_zero_iff.mp u.2))⟩
  have hinv : Continuous inv :=
    (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp continuous_subtype_val).subtype_mk _
  let F : C(ClosedD2,M) := ⟨fun u => C.disc.core (inv u), C.disc.core.continuous.comp hinv⟩
  by_contra! hNo
  have hSub : Set.range F ⊆ Set.range (cdxUltra25B_rawModel (Qv := Qv) m) := by
    rintro _ ⟨z,rfl⟩
    change C.disc.core (inv z) ∈ _
    by_cases hz : ‖((inv z) : Euc 2)‖ < 1/2
    · exact hNo (inv z) hz
    · obtain ⟨v,w,_,he⟩ := cdxUltra25B_parallelB_outer_raw (sep := sep) k j h (inv z) (not_lt.mp hz)
      exact ⟨(v,w),he.symm⟩
  have hBdy (z : BoundaryS1) : ∃ w : ClosedD2,
      F (boundaryS1ToD2 z) = cdxUltra25B_rawModel (Qv := Qv) m (boundaryS1ToD2 z,w) := by
    let u := inv (boundaryS1ToD2 z)
    have hu : (1/2 : ℝ) ≤ ‖(u : Euc 2)‖ := by
      change (1/2 : ℝ) ≤ ‖ψ.symm z.1‖
      rw [hψ_norm, mem_sphere_zero_iff_norm.mp z.2]
      norm_num
    obtain ⟨v,w,hv,he⟩ := cdxUltra25B_parallelB_outer_raw (sep := sep) k j h u hu
    have hv' : v = boundaryS1ToD2 z := by
      apply Subtype.ext
      change v.1 = z.1
      rw [hv]
      change ψ (ψ.symm z.1) = z.1
      exact ψ.apply_symm_apply _
    subst v
    exact ⟨w,he⟩
  obtain ⟨u,hu⟩ := cdxUltra25B_rawCarrier_filling_hits_sheet (Qv := Qv) m F hSub hBdy
  exact Set.disjoint_left.mp C.disc.disjoint_K (C.disc.range_core_subset ⟨inv u,rfl⟩)
    (Or.inr (mem_iUnion.mpr ⟨(Qv.Q.S.whitneyPair m).firstDisc,hu⟩))

end ActualParallel

#print axioms cdxUltra25B_rawModel
#print axioms cdxUltra25B_rawModel_embedding
#print axioms cdxUltra25B_rawCarrier_filling_hits_sheet
#print axioms cdxUltra25B_cap_must_exit_rawCarrier
#print axioms cdxUltra25B_parallelB_outer_raw
#print axioms cdxUltra25B_parallelB_inner_exits_rawCarrier
end Poincare4DModern.Core
