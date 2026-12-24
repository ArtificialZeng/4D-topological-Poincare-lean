import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 Fine-Scale Proposition 16.1 Output (Audit #2 Finding S3)

Exports `exists_twoScale_prop16_1_output_fine_of_stage3`, strengthening
`exists_twoScale_prop16_1_output_of_stage3` so that the produced `OG : TwoScaleProp16_1Output P δ_out η_fill`
also certifies the fine-scale diameter bound
`HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 _)
  (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)`
(and on `(OG.transverseCapSurf k).carrier`) directly required by `TwoScaleProp16_2Stage4Data.small`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def minControlRadius4D (r₁ r₂ : ControlRadius) : ControlRadius where
  toFun t := min (r₁ t) (r₂ t)
  continuous_toFun := r₁.continuous_toFun.min r₂.continuous_toFun
  pos t := lt_min (r₁.pos t) (r₂.pos t)

private def trivialCapSelfIntersectionFine
    {M : Type} [MetricSpace M] {r : M → HalfLine} {η_fill : ControlRadius}
    (f : C(ClosedD2, M)) (hinj : Function.Injective f) (A : Set M) :
    SignedDiscSelfIntersectionTrivial4D r η_fill A f :=
  let h := signedDiscSelfIntersectionTrivial_of_injective (r := r) (δ := η_fill) (K := A) hinj
  { points := h.points
    eq_offdiag_coincidence := h.eq_offdiag_coincidence
    finite := h.finite
    sign := h.sign
    pairInvolution := h.pairInvolution
    involutive := h.involutive
    no_fixed := h.no_fixed
    opposite_sign := h.opposite_sign
    controlled_whitney := h.controlled_whitney }

private lemma cInfFramedDisc_outerCollar_seam_nonempty
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K K_int : Set M} {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_int) (C : OuterWhitneyCollar4D b_int b_full) :
    (Set.range W.framing ∩ Set.range C.collarMap).Nonempty := by
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  refine ⟨b_int.map p₀, ⟨p₀.1, W.agrees_boundary p₀⟩, ⟨_, C.seam_eq p₀⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Fine-Scale Proposition 16.1 Output (Audit #2 Finding S3)**:
Given a clean Stage 3 dual output `S : Stage3CleanDualOutput P δ_3` whose scale `δ_3` satisfies both
`δ_3 ≤ δ_out` and `δ_3 ≤ chainControlRadius (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 _) 3 _`,
produces `OG : TwoScaleProp16_1Output P δ_out η_fill` together with the fine-scale diameter bounds
on `Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap` and
`(OG.transverseCapSurf k).carrier` required by Stage 4 (`TwoScaleProp16_2Stage4Data.small`). -/
theorem exists_twoScale_prop16_1_output_fine_of_stage3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (hscale : ∀ t : HalfLine, δ_3 t ≤ δ_out t)
    (hscale_fine : ∀ t : HalfLine,
      δ_3 t ≤ chainControlRadius
        (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega)) 3 (by omega) t)
    (pushTubes : S.Stage3FramingPushoutTubes)
    (hcharts : S.OuterCollarMatchesTwistedModel)
    (collarTubes : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (collarTubes k).map))
    (hTlf : LocallyFinite (fun k => Set.range (collarTubes k).map))
    (hCenter : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), p.2.1 = 0 →
      (collarTubes k).map p ∈ stage3WhitneyObstacle P S.F')
    (hRay : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (collarTubes k).map p ∉ stage3WhitneyObstacle P S.F' →
      (collarTubes k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F')
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (collarTubes k).map))
    (hpipe : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (q : S.κ → M)
    (hq : ∀ k, q k ∈ Set.range (S.whitney k).core)
    (hq_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core) :
    ∃ OG : TwoScaleProp16_1Output P δ_out η_fill,
      (∀ k : OG.κ,
        HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
          (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ,
        HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
          (OG.transverseCapSurf k).carrier) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let δ_fine : ControlRadius := chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega)
  let δ_surf : ControlRadius := minControlRadius4D δ_out δ_fine
  have hq_avoid (k : S.κ) : q k ∉ stage3WhitneyObstacle P S.F' :=
    Set.disjoint_left.mp (S.whitney k).disjoint_K ((S.whitney k).range_core_subset (hq k))
  have hq_lf : LocallyFinite (fun k => ({q k} : Set M)) :=
    S.whitney_lf.subset fun k => Set.singleton_subset_iff.mpr ((S.whitney k).range_core_subset (hq k))
  have hq_pw : Pairwise (Disjoint on fun k => ({q k} : Set M)) := fun i j hij =>
    Set.disjoint_singleton.mpr fun eq => hq_clean i j hij (eq ▸ hq j)
  obtain ⟨N, _, hqN, _, hN_pw, hN_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds (r := r) (ε := δ_surf)
      P.continuous_r P.proper_r S.isClosed_obstacleW
      (fun _ => isCompact_singleton) (fun k => Set.disjoint_singleton_left.mpr (hq_avoid k))
      hq_pw hq_lf
      (fun k x hx y hy => by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self]
        exact (chainControlRadius δ_surf 3 (by omega)).pos (r (q k)))
  have hOther_closed (k : S.κ) :
      IsClosed (⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core) :=
    ((S.whitney_lf.comp_injective Subtype.val_injective).subset
      fun l => (S.whitney l.1).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (S.whitney l.1).core.continuous).isClosed
  let U (k : S.κ) := interior (N k) \ ⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core
  have hqU (k : S.κ) : q k ∈ U k := by
    refine ⟨hqN k (Set.mem_singleton _), ?_⟩
    rintro h
    obtain ⟨⟨l, hl⟩, hmem⟩ := Set.mem_iUnion.mp h
    exact hq_clean k l hl.symm hmem
  have hclifford (k : S.κ) :=
    exists_shifted_genus1_clifford_cappedSurface_at_point P.continuous_r δ_surf
      S.isClosed_obstacleW (isOpen_interior.sdiff (hOther_closed k)) (hqU k) (hq_avoid k)
  choose bSigma T hgenus hhit hTU hsmall hinjA hinjB hdisjAB using hclifford
  have hTN (k : S.κ) : (T k).carrier ⊆ N k :=
    (hTU k).trans (Set.sdiff_subset.trans interior_subset)
  have hbody (k : S.κ) : (T k).body.thickening ⊆ (T k).carrier :=
    Set.subset_union_left.trans Set.subset_union_left
  have hcap (k : S.κ) (j : Fin (T k).body.genus ⊕ Fin (T k).body.genus) :
      Set.range ⇑(Sum.elim (fun a => ((T k).capA a).core)
        (fun a => ((T k).capB a).core) j) ⊆ N k := by
    refine Set.Subset.trans ?_ (hTN k)
    rcases j with j | j
    · exact ((T k).capA j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capA a).framing) j).trans
          (Set.subset_union_right.trans Set.subset_union_left))
    · exact ((T k).capB j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capB a).framing) j).trans
          (Set.subset_union_right))
  let OG : TwoScaleProp16_1Output P δ_out η_fill :=
    { disc' := S.F'
      disc'_small := fun i => hasControlDiameter_mono_radius hscale (S.F'_small i)
      disc'_lf := S.FG'_lf.subset fun _ => Set.subset_union_left
      framing_open_on_interior := S.framing_open_on_interior
      dual' := S.G'
      dual'_small := fun i => hasControlDiameter_mono_radius hscale (S.G'_small i)
      geom_dual_diag := S.geom_dual_diag
      geom_dual_diag_unique := S.geom_dual_diag_unique
      geom_dual_off_diag := S.geom_dual_off_diag
      κ := S.κ
      b_W := S.b_W
      b_W_pw := S.b_W_pw
      whitney := S.whitney
      whitney_small := fun k => hasControlDiameter_mono_radius hscale (S.whitney_small k)
      whitney_lf := S.whitney_lf
      whitney_bij_fderiv := S.whitney_bij_fderiv
      whitney_dp_open := S.whitney_dp_open
      whitney_finite_dp := S.whitney_finite_dp
      b_Sigma := bSigma
      transverseCapSurf := T
      transverse_pos_genus := fun k => (hgenus k).ge
      transverseCapSurf_small := fun k =>
        hasControlDiameter_mono_radius (fun t => min_le_left (δ_out t) (δ_fine t)) (hsmall k)
      transverseCapSurf_lf := hN_lf.subset hTN
      transverseBody_pw := fun i j hij => (hN_pw hij).mono
        ((hbody i).trans (hTN i)) ((hbody j).trans (hTN j))
      transverse_hit := fun k => ⟨q k, hhit k, hq k⟩
      transverse_off_diag := fun k l hkl =>
        Set.disjoint_left.mpr fun x hx hy =>
          (hTU k (hbody k ((T k).body.coreSurface_subset hx))).2
            (Set.mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hy⟩)
      caps_alg_trivial_distinct := fun k l j j' hne => by
        by_cases hkl : k = l
        · subst l
          have hj : j ≠ j' := fun eq => hne (congrArg (Sigma.mk k) eq)
          have hfin (a b : Fin (T k).body.genus) : a = b := by
            apply Fin.ext
            have ha := a.isLt
            have hb := b.isLt
            have hg := hgenus k
            omega
          rcases j with a | a <;> rcases j' with b | b
          · exact (hj (congrArg Sum.inl (hfin a b))).elim
          · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k a b)⟩
          · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k b a).symm⟩
          · exact (hj (congrArg Sum.inr (hfin a b))).elim
        · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint
            ((hN_pw hkl).mono (hcap k j) (hcap l j'))⟩
      caps_self_trivial := fun k j => by
        rcases j with a | a
        · exact ⟨trivialCapSelfIntersectionFine _ (hinjA k a) _⟩
        · exact ⟨trivialCapSelfIntersectionFine _ (hinjB k a) _⟩
      b_W_K := S.b_W_K
      outerCollar := S.outerCollar
      outerCollar_small := fun k => hasControlDiameter_mono_radius hscale (S.outerCollar_small k)
      outerCollar_lf := S.outerCollar_lf
      outerCollar_pw := S.outerCollar_pw
      outerCollar_avoid_bdy := S.outerCollar_avoid_bdy
      one_connected_compl_eta :=
        S.one_connected_compl_eta_of_P collarTubes hTpw hTlf hCenter hRay hTsmall hpipe hgeom hloop
      collar_extension_of_flat_interior := fun ε hle W _ =>
        S.collar_extension_of_flat_interior_of_twisted_model pushTubes hcharts ε
          (fun t => (hscale t).trans (hle t)) W }
  refine ⟨OG, fun k => ?_, fun k =>
    hasControlDiameter_mono_radius (fun t => min_le_right (δ_out t) (δ_fine t)) (hsmall k)⟩
  have hstar :
      HasControlDiameter r δ_fine
        (Set.range (S.whitney k).framing ∪ ⋃ _ : Unit, Set.range (S.outerCollar k).collarMap) :=
    hasControlDiameter_star_union
      (hasControlDiameter_mono_radius hscale_fine (S.whitney_small k))
      (fun _ => hasControlDiameter_mono_radius hscale_fine (S.outerCollar_small k))
      (fun _ => cInfFramedDisc_outerCollar_seam_nonempty (S.whitney k) (S.outerCollar k))
  simpa only [Set.iUnion_const] using hstar

#print axioms exists_twoScale_prop16_1_output_fine_of_stage3

end Poincare4DModern.Core
