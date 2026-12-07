import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_05B_M3WitnessGoal4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Close_01_PerCapPipingA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Fill_03_DistinctAndSelfPairFillA14D

/-!
# AGY #73 — Frontier #2 Witness-Form M3.4 Part 04: End-to-End Unconditional A1 Witness Bridge (`SwarmV5FinalM3Fill_04_BridgeWitness4D`)

Wires our standalone M3.4 Clause-6 pairing & filling-disc engine (`SwarmV5FinalM3Fill_01`–`03`)
together with compiled M3.1 (`SwarmV5FinalA1_06B_M3GlobalVoronoiArcsA14D`) and compiled M3.2
per-cap piping (`SwarmV5FinalM3Close_01_PerCapPipingA14D`) into unconditional closure of
Frontier #2 directly on frozen Amendment **A1** (`SwarmV5FinalM2_A1`):

- `swarmV5FinalM3Fill_exists_tubedCaps_A1`: unconditional `Nonempty (SwarmV5TubedCapsPackage m2.S3')`
  for every `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)`.
- `swarmV5FinalM3Fill_thinnedHyp_A1 : SwarmV5FinalM3ThinnedHyp_A1`
- `swarmV5FinalM3Fill_m3Hyp_A1 : SwarmV5FinalM3Hyp_A1`
- `swarmV5FinalM3Fill_m3WitnessHyp_A1 : SwarmV5FinalM3WitnessHyp_A1`
  (via Claude-gated `swarmV5Final_exists_base_m1_and_m2_A1`, `visited = 60,706`).
- **`swarmV5FinalM3Fill_p1aWhitneyCompletionHyp_v5_canon : P1AWhitneyCompletionHyp_v5_canon`**
  (**UNCONDITIONAL**, zero extra hypotheses!).

*(Imports `SwarmV5FinalA1_05B_M3WitnessGoal4D` only — NOT `SwarmV5FinalA1Witness_01_Target4D`.
Does NOT create `Accept/Swarm_P1A_Stage4_V5.lean` or `Final/Frontier_Swarm_V5.lean`.)*

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section WitnessBridgeA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Convert an unconditional `SwarmV5FinalM3FillSpec_A1` into `SwarmV5FinalM3CapDodge_A1`. -/
def swarmV5FinalM3Fill_toCapDodge_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2) :
    SwarmV5FinalM3CapDodge_A1 fb pre m2 where
  ψ := spec.ψ
  ψ_cd := spec.ψ_cd
  ψ_fix_outer := spec.ψ_fix_outer
  ρ_cap_max := spec.ρ_cap_max
  ρ_cap_max_pos := spec.ρ_cap_max_pos
  ρ_loc_max := spec.ρ_loc_max
  ρ_loc_max_pos := fun l => by rw [spec.ρ_loc_eq l]; linarith [spec.poleSep_pos l]

/-- Package a compiled `SwarmV5FinalM3SingleCapData_A1` family as a `SwarmV5FinalM3PipedAtlas`. -/
def swarmV5FinalM3Fill_atlasOfCaps_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 spec.ε_tol spec.δ_pole)
    (cap : ∀ k b, SwarmV5FinalM3SingleCapData_A1 fb pre m2 plan
      (swarmV5FinalM3Fill_toCapDodge_A1 spec) k b) :
    SwarmV5FinalM3PipedAtlas fb pre m2
      (fun k => swarmV5FinalM3Close_weakenCapA_A1 fb k (cap k false).D_cap)
      (fun k => swarmV5FinalM3Close_weakenCapB_A1 fb k (cap k true).D_cap) where
  ψ := spec.ψ
  ψ_cd := spec.ψ_cd
  ψ_fix_outer := spec.ψ_fix_outer
  Idx := fun k b => swarmV5FinalM3FillHitsOnU_A1 m2 k b
  l_hit := fun _ _ h => h.1.1
  x_hit := fun _ _ h => h.1.2.1
  hit_on_W' := fun _ _ h => ⟨h.1.2.2, h.2⟩
  vOff := fun _ _ h => plan.vOff h.1.1 (swarmV5FinalM3FillHitUToW'_A1 h)
  vOff_inj_global := by
    intro k₁ k₂ b₁ b₂ i₁ i₂ hl hv
    have htr : ∀ (l₁ l₂ : fb.B.S3.S.κ) (he : l₁ = l₂)
        (a : swarmV5FinalM3HitsOnW'_A1 m2 l₁) (b : swarmV5FinalM3HitsOnW'_A1 m2 l₂),
        plan.vOff l₁ a = plan.vOff l₂ b →
        (⟨l₁, a⟩ : Σ l, swarmV5FinalM3HitsOnW'_A1 m2 l) = ⟨l₂, b⟩ := by
      rintro l _ rfl a b hv'; congr 1; exact plan.vOff_inj l hv'
    have hs := htr _ _ hl (swarmV5FinalM3FillHitUToW'_A1 i₁) (swarmV5FinalM3FillHitUToW'_A1 i₂) hv
    have hkb : (k₁, b₁) = (k₂, b₂) := congrArg (fun s => s.2.1.1) hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
    congr 1; apply Subtype.ext
    exact Prod.ext hl (congrArg (fun s => s.2.1.2) hs)
  u_g := fun _ _ h => plan.u_g h.1.1 (swarmV5FinalM3FillHitUToW'_A1 h)
  flip_b := fun k b h => (cap k b).flip_b h
  ρ_exc := fun k b h => (cap k b).ρ_exc h
  c_cap := fun k b h => (cap k b).c_cap h
  ρ_pos := fun k b h => (cap k b).ρ_pos h
  c_pos := fun k b h => (cap k b).c_pos h
  in_half := fun k b h => (cap k b).in_half h
  pw := fun k b => (cap k b).pw
  core_outer := fun k b x hx => by
    cases b <;> exact (cap k _).core_outer x hx
  coreMap_outer_ev := fun k b x hx hgt => by
    have hev : discCoreMap4D (cap k b).D_cap =ᶠ[𝓝 x.1]
        fun z => swarmV5FinalM3FillUMap fb k b (spec.ψ k b z) := by
      refine ((cap k b).coreMap_outer_ev x hx hgt).trans (Filter.Eventually.of_forall fun z => ?_)
      dsimp only; rw [swarmV5FinalUDisc_discCoreMap]; rfl
    cases b <;> exact hev
  core_inner := fun k b h x hx => by
    cases b <;> exact (cap k _).core_inner h x hx
  coreMap_inner_ev := fun k b h x hx => by
    cases b <;> exact (cap k _).coreMap_inner_ev h x hx
  no_tube_hit := fun hne h h1 h2 =>
    swarmV5FinalM3Fill_no_tube_hit_of_voronoi plan
      (fun k b x => swarmV5FinalM3FillCapCore
        (fun k => swarmV5FinalM3Close_weakenCapA_A1 fb k (cap k false).D_cap)
        (fun k => swarmV5FinalM3Close_weakenCapB_A1 fb k (cap k true).D_cap) k b x)
      (fun k b h => (spec.ψ k b).symm h.1.2.1.1)
      (fun k b h => (cap k b).ρ_exc h)
      (fun k b h => (cap k b).imgBall h)
      (fun k b h => (cap k b).imgBall_sub_V h)
      (fun k b h m hml => (cap k b).imgBall_avoid_foreign_sym h m hml)
      (fun k b h h' hh' => (cap k b).imgBall_avoid_other_g h h' hh')
      (fun k b h k' b' hkb => (cap k b).imgBall_avoid_other_U h k' b' hkb)
      (fun k b x hx => by
        cases b
        · exact ⟨_, ((cap k false).core_outer x hx).symm⟩
        · exact ⟨_, ((cap k true).core_outer x hx).symm⟩)
      (fun k b h x hx =>
        ⟨swarmV5FinalM3FillInnerCapMap (plan.u_g h.1.1 (swarmV5FinalM3FillHitUToW'_A1 h))
          ((cap k b).flip_b h) ((cap k b).c_cap h) (x.1 - (spec.ψ k b).symm h.1.2.1.1), by
          rw [plan.gSphere_core]
          cases b
          · exact ((cap k false).core_inner h x hx.le).symm
          · exact ((cap k true).core_inner h x hx.le).symm⟩)
      (fun k b h x hlo hhi => by cases b <;> exact (cap k _).core_tube_mem h x hlo hhi)
      (fun k b h => by cases b <;> exact (cap k _).core_tube_inj h)
      (fun k b h x₁ x₂ hlo hhi ho => by
        cases b <;> exact (cap k _).core_tube_disj_own_outer h x₁ x₂ hlo hhi ho)
      (fun k b h x₁ x₂ hlo hhi hi => by
        cases b <;> exact (cap k _).core_tube_disj_own_inner h x₁ x₂ hlo hhi hi)
      hne h h1 h2

lemma swarmV5FinalM3Fill_atlasOfCaps_compat
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 spec.ε_tol spec.δ_pole)
    (cap : ∀ k b, SwarmV5FinalM3SingleCapData_A1 fb pre m2 plan
      (swarmV5FinalM3Fill_toCapDodge_A1 spec) k b) :
    SwarmV5FinalM3FillAtlasCompat spec (swarmV5FinalM3Fill_atlasOfCaps_A1 spec plan cap) where
  ψ_eq := fun _ _ => rfl
  ρ_lt_max := fun k b h => (cap k b).ρ_lt_max h
  vOff_lt := fun k b h => (plan.vOff_lt h.1.1 _).trans_le (min_le_left _ _)
  u_g_close := fun k b h => plan.u_g_close h.1.1 _
  c_small := fun k b h => (cap k b).c_small h

/-- **UNCONDITIONAL 28+2 Thinned M3 on Frozen Amendment A1 (`swarmV5FinalM3Fill_thinnedHyp_A1`)**. -/
theorem swarmV5FinalM3Fill_thinnedHyp_A1 : SwarmV5FinalM3ThinnedHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A fb pre m2
  obtain ⟨spec⟩ := swarmV5FinalM3Fill_exists_spec_A1 fb pre m2
  obtain ⟨plan⟩ := swarmV5FinalM3_A1_exists_global_arc_plan fb pre m2
    spec.ε_tol spec.δ_pole spec.ε_tol_pos spec.δ_pole_pos
  let dodge := swarmV5FinalM3Fill_toCapDodge_A1 spec
  let cap := swarmV5FinalM3Close_piped_caps_family_A1 fb pre m2 plan dodge
  let at_ := swarmV5FinalM3Fill_atlasOfCaps_A1 spec plan cap
  have compat := swarmV5FinalM3Fill_atlasOfCaps_compat spec plan cap
  have htr : ∀ k₁ k₂ (b₁ b₂ : Bool) (x₁ x₂ : ClosedD2), (k₁, b₁, x₁) ≠ (k₂, b₂, x₂) →
      IsManifoldTransverseAt 4
        (discCoreMap4D (cap k₁ b₁).D_cap) (discCoreMap4D (cap k₂ b₂).D_cap) x₁.1 x₂.1 := by
    intro k₁ k₂ b₁ b₂ x₁ x₂ hne
    have h := swarmV5FinalM3Fill_cap_transverse spec at_ compat k₁ k₂ b₁ b₂ x₁ x₂ hne
    cases b₁ <;> cases b₂ <;> exact h
  refine ⟨swarmV5FinalM3Close_build_thinned28_of_transverse cap htr,
    swarmV5FinalM3Fill_distinct_pair_fill spec at_ compat,
    swarmV5FinalM3Fill_self_pair_fill spec at_ compat⟩

/-- **UNCONDITIONAL Per-Instance 30/30 Package (`swarmV5FinalM3Fill_exists_tubedCaps_A1`)**. -/
theorem swarmV5FinalM3Fill_exists_tubedCaps_A1
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    Nonempty (SwarmV5TubedCapsPackage m2.S3') :=
  swarmV5FinalM3_A1_of_thinned swarmV5FinalM3Fill_thinnedHyp_A1 η_fill P A fb pre m2

/-- **UNCONDITIONAL Universal M3 on Frozen Amendment A1 (`swarmV5FinalM3Fill_m3Hyp_A1`)**. -/
theorem swarmV5FinalM3Fill_m3Hyp_A1 : SwarmV5FinalM3Hyp_A1 :=
  swarmV5FinalM3_A1_of_thinned swarmV5FinalM3Fill_thinnedHyp_A1

/-- **UNCONDITIONAL Witness-Form M3 on Frozen Amendment A1 (`swarmV5FinalM3Fill_m3WitnessHyp_A1`)**:
Habitability witness `swarmV5Final_exists_base_m1_and_m2_A1` (Claude PASS `60,706`). -/
theorem swarmV5FinalM3Fill_m3WitnessHyp_A1 : SwarmV5FinalM3WitnessHyp_A1 :=
  swarmV5FinalM3Witness_A1_of_M3 swarmV5FinalM3Fill_m3Hyp_A1

/-- **UNCONDITIONAL Frontier #2 Closure (`swarmV5FinalM3Fill_p1aWhitneyCompletionHyp_v5_canon`)**:
Zero extra hypotheses; depends strictly on `[propext, Classical.choice, Quot.sound]`. -/
theorem swarmV5FinalM3Fill_p1aWhitneyCompletionHyp_v5_canon :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_of_M3Witness swarmV5FinalM3Fill_m3WitnessHyp_A1

end WitnessBridgeA1

#print axioms swarmV5FinalM3Fill_thinnedHyp_A1
#print axioms swarmV5FinalM3Fill_exists_tubedCaps_A1
#print axioms swarmV5FinalM3Fill_m3Hyp_A1
#print axioms swarmV5FinalM3Fill_m3WitnessHyp_A1
#print axioms swarmV5FinalM3Fill_p1aWhitneyCompletionHyp_v5_canon

end Poincare4DModern.Core
