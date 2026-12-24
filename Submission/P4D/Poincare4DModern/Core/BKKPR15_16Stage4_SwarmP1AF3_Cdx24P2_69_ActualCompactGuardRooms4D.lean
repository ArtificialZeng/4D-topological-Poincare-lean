import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_68_CompactRadialClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Compact frontier patch construction in the actual corner chart.
The interior part of H is covered by the existing carrier and only
the exterior collar of its boundary part needs radial displacement. -/
theorem cdx24P2_exists_compact_carrierRoom
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ)
    (H : Set M) (hH : IsCompact H) (hHcar : H ⊆ Qv.swarmClosedTorusCarrier k)
    (O : Set M) (hO : IsOpen O) (hHO : H ⊆ O) :
    ∃ (e : ℝ) (T : Set (Euc4 × ℝ × ℝ)) (V : Set M),
      0 < e ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧ IsClosed T ∧
      IsOpen V ∧ H ⊆ V ∧ V ⊆ O ∧
      V ⊆ Qv.swarmClosedTorusCarrier k ∪
        (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+e) T ∧
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+4*e) T ⊆
        O ∩ (Qv.Q.cornerChart k).chart.imgBall := by
  let C := (Qv.Q.cornerChart k).chart
  have hR := (Qv.Q.cornerChart k).scale_four
  have hcar := sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift k
  let A : Set Euc4 := {z | cliffRhoSq z = cliffR0^2}
  have hA : IsClosed A := isClosed_eq continuous_cliffRhoSq continuous_const
  have hA4 : A ⊆ Metric.ball (0:Euc4) 4 := fun z hz =>
    Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.le).2.2.2.2
  have hAc := (isCompact_closedBall (0:Euc4) 4).of_isClosed_subset hA
    (hA4.trans Metric.ball_subset_closedBall)
  let H' := A ∩ C.scaledEmbed ⁻¹' H
  have hcont : ContinuousOn C.scaledEmbed A :=
    (C.scaledEmbed_continuousOn hR.le).mono (hA4.trans Metric.ball_subset_closedBall)
  have hH' : IsCompact H' := hAc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hA hH.isClosed) inter_subset_left
  let U : Set Euc4 := Metric.ball 0 4 ∩ C.scaledEmbed ⁻¹' O
  have hU : IsOpen U :=
    ((C.scaledEmbed_continuousOn hR.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball hO
  obtain ⟨e,T,W,he,he16,heR,hT,hW,hHW,hBig,hSmall⟩ :=
    cdx24P2_exists_compact_radialGuard H' hH' (fun _ hz => hz.1) U hU
      (fun _ hz => ⟨hA4 hz.1,hHO hz.2⟩)
  let V := (interior (Qv.swarmClosedTorusCarrier k) ∩ O) ∪ C.scaledEmbed '' (W ∩ U)
  have hV : IsOpen V := (isOpen_interior.inter hO).union
    (isOpen_scaledEmbed_image hR (hW.inter hU) (inter_subset_right.trans inter_subset_left))
  refine ⟨e,T,V,he,he16,heR,hT,hV,?_,?_,?_,?_⟩
  · intro y hy
    by_cases hi : y ∈ interior (Qv.swarmClosedTorusCarrier k)
    · exact Or.inl ⟨hi,hHO hy⟩
    · have hycar := hHcar hy
      rw [hcar] at hycar
      rcases hycar with ⟨z,hz,rfl⟩
      have hz4 : z ∈ Metric.ball (0:Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
          (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2
      have heq : cliffRhoSq z = cliffR0^2 := by
        refine le_antisymm hz (le_of_not_gt fun hlt => ?_)
        let G : Set Euc4 := {w | cliffRhoSq w < cliffR0^2} ∩ Metric.ball 0 4
        have hG : IsOpen G := (isOpen_lt continuous_cliffRhoSq continuous_const).inter Metric.isOpen_ball
        have hGim : IsOpen (C.scaledEmbed '' G) := isOpen_scaledEmbed_image hR hG inter_subset_right
        have hGsub : C.scaledEmbed '' G ⊆ Qv.swarmClosedTorusCarrier k := by
          rw [hcar]
          exact Set.image_mono (fun w (hw : w ∈ G) => (show cliffRhoSq w < cliffR0^2 from hw.1).le)
        exact hi ((interior_maximal hGsub hGim) ⟨z,⟨hlt,hz4⟩,rfl⟩)
      exact Or.inr ⟨z,⟨hHW ⟨heq,hy⟩,hz4,hHO hy⟩,rfl⟩
  · rintro y (hy|⟨z,hz,rfl⟩)
    · exact hy.2
    · exact hz.2.2
  · rintro y (hy|⟨z,hz,rfl⟩)
    · exact Or.inl (interior_subset hy.1)
    · by_cases hh : cliffRhoSq z ≤ cliffR0^2
      · left; rw [hcar]; exact ⟨z,hh,rfl⟩
      · right; exact ⟨z,hSmall z hz.1 (le_of_lt (lt_of_not_ge hh)),rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hu := hBig hz
    exact ⟨hu.2,C.scaledEmbed_subset_imgBall hR.le ⟨z,Metric.ball_subset_closedBall hu.1,rfl⟩⟩

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The actual narrow-shell/Whitney core contact compact set has a
radially clearable exterior neighborhood avoiding all static body
obstacles, the original boundary caps, all contraction spheres and
all foreign Whitney cores and outer collars. The neighborhood is
selected before the native Stage-1 thinning. -/
theorem cdx24P2_exists_actual_narrowContact_room
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (k : Qv.Q.S.κ)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : Disjoint (Set.range (Qv.Q.S.whitney k).core ∩ sub24NarrowClosedShellUnion Qv) Z) :
    ∃ (e : ℝ) (T : Set (Euc4 × ℝ × ℝ)) (V : Set M),
      0 < e ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧ IsClosed T ∧
      IsOpen V ∧
      Set.range (Qv.Q.S.whitney k).core ∩ sub24NarrowClosedShellUnion Qv ⊆ V ∧
      V ⊆ Qv.swarmClosedTorusCarrier k ∪
        (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+e) T ∧
      Disjoint
        ((Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+4*e) T)
        (sub24BodyNeckObsWithoutCarrier Qv k ∪ Z ∪
          (⋃ m, Set.range (sph m).sphere.core) ∪
          (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.whitney m.1).core) ∪
          (⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap)) ∧
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0+4*e) T ⊆
        (Qv.Q.cornerChart k).chart.imgBall := by
  let G := sub24NarrowClosedShellUnion Qv
  let H := Set.range (Qv.Q.S.whitney k).core ∩ G
  have hH : IsCompact H := (isCompact_range (Qv.Q.S.whitney k).core.continuous).inter_right
    (sub24_narrowClosedShellUnion_isClosed Qv hEx.toFull.cornerChart_lf)
  have hHcar : H ⊆ Qv.swarmClosedTorusCarrier k := by
    intro y hy
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (cdx24P2_narrowShell_sub_carrierUnion Qv hLift hy.2)
    by_cases he : l = k
    · exact he ▸ hl
    · exact False.elim (Set.disjoint_left.mp
        (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l k he) hl hy.1)
  let F := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.whitney m.1).core
  let C := ⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap
  let S := ⋃ m, Set.range (sph m).sphere.core
  have hF : IsClosed F :=
    ((Qv.Q.S.whitney_lf.subset fun m => (Qv.Q.S.whitney m).range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun m => (isCompact_range (Qv.Q.S.whitney m.1).core.continuous).isClosed
  have hAnn_cpt : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  have hC : IsClosed C := Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
    (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  have hS : IsClosed S := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hEx.toFull oc sph
  let Bad := sub24BodyNeckObsWithoutCarrier Qv k ∪ Z ∪ S ∪ F ∪ C
  have hBad : IsClosed Bad :=
    ((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf k).union hZ).union hS).union hF).union hC
  have hHBad : H ⊆ Badᶜ := by
    intro y hy
    rintro ((((hW|hZ')|hS')|hF')|hC')
    · obtain ⟨x,hx⟩ := hy.1
      obtain ⟨D,hDsmall,_,hDcover,_⟩ := hEx.body_quarter_chart k
      have hxsmall : ‖(x:Euc 2)‖ < 1 :=
        (mem_ball_zero_iff.mp (hDsmall (hDcover x (hx.symm ▸ hHcar hy)).1)).trans (by norm_num)
      exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift k)
        ⟨x,hxsmall,hx⟩ hW
    · exact Set.disjoint_left.mp hZw hy hZ'
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hS'
      obtain ⟨l,z,hz,he⟩ := Set.mem_iUnion.mp hy.2
      exact Set.disjoint_left.mp ((sph m).clear_parTorusShell l) hm ⟨z,hz.1,he⟩
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hF'
      exact Set.disjoint_left.mp
        (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k m.1 m.2.symm) (hHcar hy) hm
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hC'
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k m) (hHcar hy) hm
  obtain ⟨e,T,V,he,he16,heR,hT,hV,hHV,_hVBad,hVpatch,hBig⟩ :=
    cdx24P2_exists_compact_carrierRoom hLift k H hH hHcar Badᶜ hBad.isOpen_compl hHBad
  exact ⟨e,T,V,he,he16,heR,hT,hV,hHV,hVpatch,
    Set.disjoint_left.mpr (fun _ hx hy => (hBig hx).1 hy),fun _ hx => (hBig hx).2⟩

end
#print axioms cdx24P2_exists_compact_carrierRoom
#print axioms cdx24P2_exists_actual_narrowContact_room
end Poincare4DModern.Core
