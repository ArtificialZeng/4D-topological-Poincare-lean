import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_03_StrictNeckPath4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The cap attachment walls are contained in the original prepared cap carriers. -/
theorem cdx24P2_allCapBdy_sub_outCaps
    (oc : Sub24OutwardCaps Qv hLift) :
    v0AllCapBdy Qv ⊆ oc.toF3S2.clean.carrierUnion := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨m, hA | hB⟩
  · rcases hA with ⟨p, hp⟩
    exact Set.mem_iUnion.mpr ⟨m, Or.inl ⟨p.1,
      ((oc.toF3S2.clean.capA m).disc.agrees_boundary p).trans hp⟩⟩
  · rcases hB with ⟨p, hp⟩
    exact Set.mem_iUnion.mpr ⟨m, Or.inr ⟨p.1,
      ((oc.toF3S2.clean.capB m).disc.agrees_boundary p).trans hp⟩⟩

/-- A strict neck is disjoint from the full static base obstacle as long as
the additional shell guard is predeclared. No avoidance of the exterior torus
by that guard is required. -/
theorem cdx24P2_strictNeck_disj_baseObs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hPar : K_par ⊆ Z_extra)
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j) :
    Disjoint ((S1.t l).torusMap j '' cdx24Neck516Domain) (s24cBaseObs Qv K_par) := by
  have hStatic := (cdx24_stage1_torus_static_noWalls Qv hLift hFull hCr S1 hClear.1 l j).2.mono_left
    (Set.image_mono (show cdx24Neck516Domain ⊆ modelPuncturedTorus4D from fun _ h => h.1))
  have hNeck := cdx24P2_strictNeck_disj_extra S1 hClear.2.2.1 l j hp
  have hB := hNeck.mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans hCar)
  have heq : s24cBaseObs Qv K_par =
      ((v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∪ v0AllCapBdy Qv) ∪ K_par := by
    rw [← cdx24_baseObs_empty_split]
    simp [s24cBaseObs]
  rw [heq]
  exact (hStatic.union_right hB).union_right (hNeck.mono_right hPar)

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A meridian based at any strict-neck chord parameter admits a cap preserving
the accumulated guard even when that guard contains the exterior of the same
torus. The path stays in the strict neck and the existing Round-1 contraction
sphere supplies the cap at the retained base. -/
theorem cdx24P2_guarded_strictNeck_meridian
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hPar : K_par ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j)
    (sph : S24CRound1SphereOne Qv hLift S1 l ∅)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph.sphere.core) K_ext)
    (hSph_shell : Set.range sph.sphere.core ⊆ U_shell)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hK_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D)
    (hK_tor : K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv K_par)
    (q : Euc 2) (hlo : 1 / 4 ≤ ‖q‖) (hhi : ‖q‖ < 5 / 16) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      ∃ D : C(ClosedD2, M),
        (∀ w : BoundaryS1, D (boundaryS1ToD2 w) =
          (S1.t l).torusMap j (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) ((1 + e) • w.1))) ∧
        Disjoint (Set.range D) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
        Set.range D ⊆ U_shell := by
  obtain ⟨γ, hγ0θ, hγ0φ, hγ1, hγp, hγn⟩ := cdx24P2_strictNeck_path q hlo hhi
  obtain ⟨ownProbe, hOwn⟩ := hClear.1.2.2.2
  have hKret_empty : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D := by
    rintro y hy
    rcases hK_ret hy with ((hb | hguard) | hLoc) | hPrev
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact False.elim (Set.disjoint_left.mp (hClear.1.1.2.2.2.2.1 l) hy.2 (hPar hguard))
    · exact Or.inl (Or.inr hLoc)
    · exact Or.inr hPrev
  have hBase := cdx24_round1_strict_base_avoid_noOwn Qv hLift oc probe
    hCar hProbe hCr S1 hClear.1.1 hClear.2 l j hKret_empty
  have hNeck := cdx24P2_strictNeck_disj_baseObs hFull oc S1 hCar hCr hPar hClear.1 l j hp
  have hγavoid (s : unitInterval) (v : ClosedD2) :
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext := by
    intro hk
    have hn := hγn s v
    exact Set.disjoint_left.mp hNeck ⟨_, hn, rfl⟩ (hK_tor ⟨hk, _, hn.1, rfl⟩)
  obtain ⟨δ, hδ, hD⟩ := cdx24_round1_str_torus_cap_path Qv hLift ownProbe S1 hOwn l j sph γ hγp hγ1
    hK_cl hU_open hSph_avoid hSph_shell hBase hS1_shell hγavoid
  refine ⟨δ, hδ, fun e he0 he => ?_⟩
  obtain ⟨D, hb, hd, hs⟩ := hD e he0 he
  exact ⟨D, fun w => by rw [hb w, hγ0θ, hγ0φ], hd, hs⟩

end

#print axioms cdx24P2_allCapBdy_sub_outCaps
#print axioms cdx24P2_strictNeck_disj_baseObs
#print axioms cdx24P2_guarded_strictNeck_meridian
end Poincare4DModern.Core
