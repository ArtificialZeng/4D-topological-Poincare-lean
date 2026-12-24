import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_63_SelectiveHitProtection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NarrowWhitneyFraming4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

omit [SecondCountableTopology M] in
/-- Narrow a single Whitney framing to avoid an arbitrary closed guard
which misses its actual core, without changing that core. -/
theorem cdx24_exists_narrow_tube_clear
    {δW : ControlRadius} {K_fill : Set M} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)
    {G : Set M} (hG : IsClosed G)
    (hCore : Disjoint (W.wCore '' parabLens2D) G) :
    ∃ a : ℝ, 0 < a ∧ a ≤ W.r_W ∧
      Disjoint (W.Ψ_W '' Metric.thickening a parabLens4D) G := by
  let U := Metric.thickening W.r_W parabLens4D ∩ W.Ψ_W ⁻¹' Gᶜ
  have hU : IsOpen U := W.contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage
    Metric.isOpen_thickening hG.isOpen_compl
  have hsub : parabLens4D ⊆ U := by
    intro z hz
    refine ⟨Metric.self_subset_thickening W.hrW_pos _ hz,?_⟩
    have hp : (WithLp.toLp 2 ![z 1,z 2] : Euc 2) ∈ parabLens2D := by
      exact ⟨hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2⟩
    have he : (WithLp.toLp 2 ![(0 : ℝ),(WithLp.toLp 2 ![z 1,z 2] : Euc 2) 0,
        (WithLp.toLp 2 ![z 1,z 2] : Euc 2) 1,0] : Euc4) = z := by
      ext i; fin_cases i <;> simp [hz.1,hz.2.1]
    exact fun h => Set.disjoint_left.mp hCore ⟨_,hp,congrArg W.Ψ_W he⟩ h
  obtain ⟨a,ha,haSub⟩ := isCompact_parabLens4D.exists_thickening_subset_open hU hsub
  refine ⟨min a W.r_W,lt_min ha W.hrW_pos,min_le_right _ _,?_⟩
  rw [Set.disjoint_left]
  rintro y ⟨z,hz,rfl⟩ hy
  exact (haSub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 hy

/-- Selective exact restoration after E.1: only the core of each Whitney
disc carrying at least one original interior B hit has to avoid the
closed exact guard. All the other Whitney discs can cross that guard.
Narrowing the framings does not create or delete any hits. -/
theorem cdx24_exact_sep_of_Bhit_core_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZcl : IsClosed Z_slab) (hZdisj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hKcl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hCore : ∀ i : B.Idx, (∃ k p v, p ∈ parabLensInt2D ∧
      (D.W i).wCore p = (oc.toF3S2.clean.capB k).disc.core v) →
      Disjoint ((D.W i).wCore '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  have hChoice : ∀ i : B.Idx, ∃ a : ℝ, 0 < a ∧ a ≤ (D.W i).r_W ∧
      ((∃ k p v, p ∈ parabLensInt2D ∧
        (D.W i).wCore p = (oc.toF3S2.clean.capB k).disc.core v) →
        Disjoint ((D.W i).Ψ_W '' Metric.thickening a parabLens4D) (cdx24ExactClosedParGuardUnion Qv)) := by
    intro i
    by_cases h : ∃ k p v, p ∈ parabLensInt2D ∧
        (D.W i).wCore p = (oc.toF3S2.clean.capB k).disc.core v
    · obtain ⟨a,ha,haW,hd⟩ := cdx24_exists_narrow_tube_clear (D.W i)
        (cdx24_exactClosedParGuardUnion_isClosed hFull) (hCore i h)
      exact ⟨a,ha,haW,fun _ => hd⟩
    · exact ⟨(D.W i).r_W,(D.W i).hrW_pos,le_rfl,fun hh => (h hh).elim⟩
  choose a ha haW hd using hChoice
  let D' : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par :=
    { D with
      W := fun i => (D.W i).narrow (a i) (ha i) (haW i)
      hrtop_le_strip := fun i => (min_le_left _ _).trans (D.hrtop_le_strip i)
      hW_shell := fun i y hy => D.hW_shell i y (Set.image_mono (Metric.thickening_mono (haW i) _) hy)
      hF_eq := fun i s t hs ht => D.hF_eq i s t
        ((show |s| ≤ 1 + min (D.W i).r_top (a i) / 8 from hs).trans
          (by linarith [min_le_left (D.W i).r_top (a i)]))
        ((show |t| ≤ min (D.W i).r_top (a i) / 8 from ht).trans
          (by linarith [min_le_left (D.W i).r_top (a i)]))
      hG_eq := fun i t s hs ht => D.hG_eq i t s
        ((show |s| ≤ 1 + min (D.W i).r_top (a i) / 8 from hs).trans
          (by linarith [min_le_left (D.W i).r_top (a i)]))
        ((show |t| ≤ min (D.W i).r_top (a i) / 8 from ht).trans
          (by linarith [min_le_left (D.W i).r_top (a i)])) }
  apply cdx24_exact_sep_of_Bhit_tube_clear hFull hClear hZcl hZdisj hKcl D'
  intro h hb
  rcases h with ⟨⟨i,⟨k,b⟩,p,v⟩,hp,he⟩
  change b = true at hb
  subst b
  exact (hd i ⟨k,p,v,hp,he⟩).mono_right cdx24_fullParUnion_sub_exactClosed

end
#print axioms cdx24_exists_narrow_tube_clear
#print axioms cdx24_exact_sep_of_Bhit_core_clear
end Poincare4DModern.Core
