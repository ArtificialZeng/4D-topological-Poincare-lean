import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C2_NarrowShellPass2A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D2_PreS1NarrowBundle4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05C1_BaseClearStepC4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06D3: Guard Factory & Combined Pass 0 + 1 + 2A Driver (`< 7/20 * R`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D3_GuardFactoryAndPass012A_4D`)

Connects the pre-Stage-1 narrow-shell bundle (`Sub24_06D2`) to ANY monotone-entry Stage-1 handoff
`S1` respecting `(bundle.ρ_cap, bundle.δ_cap, bundle.Z_for)` (such as the output of
`Sub24Prot_02C2.sub24Prot_exists_monotone_stage1_handoff_V3`), discharging:

1. **`sub24_mk_pass2A_narrowGuardData`**: builds `Sub24Pass2ANarrowGuardData` at `c_out = 1 / 256`
   with `G.D_nar = bundle.D_nar l`, `G.B_box = (bundle.boxSpec l).B_box`, plus explicit
   `sub24_guardData_nar_disj_notCar` (`D_nar.disc` disjoint from every puncture ball centered outside
   `Qv.swarmClosedTorusCarrier l`, hence from every `.parallelTorus` puncture ball!).
2. **`sub24_mk_pass1_boxLocalClass`**: discharges the exact 3-way trichotomy
   `Sub24Pass1BoxLocalClass` for every `.localFill` ball `(l, j)`.
3. **`sub24_pass012A_rawFamily_narrowShell_256`**: one-call Pass 0 (`< 27/100 * R`) + box-preserving
   radial-sector Pass 1 (`< 3/10 * R`) + opaque-puncture-proof Pass 2A (`< 7/20 * R`) driver taking
   `B : S24CStepBRawCollars` directly and producing `f₂ : B.Idx → Euc 2 → M` avoiding
   `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪ s24cLocalFillUnion S1 ∪
    ⋃ l, S1.B.swarmRetainedBase S1.ρ l` — ready for Pass 2B (`Sub24Prot_03A`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section GuardAndPass1Factory

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: on `‖u‖ ≤ 7 / 16 = bandStart l ≤ S1.B.a l`, `(S1.B.base l).F (S1.ρ l)` is pure
normal scaling by `(S1.ρ l).1`. -/
private lemma sub24_baseF_eq_extMap_le716
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) {u v : Euc 2} (hu : ‖u‖ ≤ 7 / 16) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) =
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, (S1.ρ l).1 • v)) := by
  have ha_ge : (7 / 16 : ℝ) ≤ S1.B.a l := by
    rw [← hEx.bandStart_eq l]; exact (S1.B.a_room l).1.le
  have ha_lt : 2 * S1.B.a l < 1 := by linarith [(S1.B.a_room l).2]
  change (Qv.Q.S.whitney l).extMap
    (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u, v))) = _
  rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho ha_lt (by linarith)]

/-- Helper: for any `p : StandardHandle`, `(S1.B.base l).F (S1.ρ l) (handleToEuc4 p)` equals
`(Qv.Q.S.whitney l).framing q` for a handle point `q` with `q.1 = p.1`. -/
private lemma sub24_baseF_handle_eq_framing
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (p : StandardHandle) :
    ∃ q : StandardHandle, q.1 = p.1 ∧
      (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).framing q := by
  let s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
  have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  refine ⟨q, rfl, ?_⟩
  change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) =
    (Qv.Q.S.whitney l).framing q
  have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 q := by
    unfold handleToEuc4 q s; exact preparedThinMap_product_eq_v3 _ _ _ _
  rw [hprep, (Qv.Q.S.whitney l).extMap_eq q]

/-- Helper: every `p : StandardHandle` maps under `(S1.B.base l).F (S1.ρ l)` into the thinned
Whitney disc image guarded by `bundle.Z_for l`. -/
private lemma sub24_baseF_handle_mem_thinned
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (p : StandardHandle) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
      ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (S1.ρ l).1 (S1.B.a l)) ''
        (handleToEuc4 '' Set.univ) :=
  ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩

/-- **Pass 2A Narrow-Guard Constructor (`sub24_mk_pass2A_narrowGuardData`)**:
Upgrades `bundle : Sub24PreS1NarrowBundle` to literal `Sub24Pass2ANarrowGuardData` at `c_out = 1 / 256`
for any `S1` meeting `(bundle.ρ_cap, bundle.δ_cap, bundle.Z_for)`. -/
def sub24_mk_pass2A_narrowGuardData
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {starSet : Qv.Q.S.κ → Set M} {Z_bdry : Set M}
    {sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m}
    (bundle : Sub24PreS1NarrowBundle Qv hLift Z_bdry sph₀)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hρ_le : ∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ bundle.ρ_cap k)
    (hδ_le : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), (S1.δ k).1 j ≤ bundle.δ_cap k j)
    (hZfor_disj : ∀ k : Qv.Q.S.κ,
      Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (bundle.Z_for k))
    (l : Qv.Q.S.κ) :
    Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
      (sph₀ l).x_hit.1 (Set.range (sph₀ l).sphere.core) where
  D_nar := bundle.D_nar l
  hNar_sub := (bundle.hNar_sub l).trans (Metric.ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1))
  hNar_punc_dichot := fun j => by
    rcases bundle.hNar_punc_dichot l j with hSub | hDisj
    · exact Or.inl ((Metric.closedBall_subset_closedBall (hδ_le l j)).trans hSub)
    · exact Or.inr (hDisj.mono_right (Metric.closedBall_subset_closedBall (hδ_le l j)))
  B_box := (bundle.boxSpec l).B_box
  hBbox_cl := (bundle.boxSpec l).B_box_isClosed
  r_nar := bundle.r_nar l
  ε_box := bundle.ε_box l
  hrnar0 := bundle.hrnar0 l
  hεbox0 := bundle.hεbox0 l
  hNar_in_box := fun u hu v hv => by
    obtain ⟨hu716, hExt⟩ := bundle.hNar_in_box_ext l u hu
    rw [sub24_baseF_eq_extMap_le716 hEx S1 l hu716.le]
    refine hExt ((S1.ρ l).1 • v) ?_
    rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
    exact mul_le_mul (hρ_le l) hv (norm_nonneg v) (bundle.hρ_cap l).le
  hBbox_disj_sph := (bundle.hBout_disj_sph l l).mono_left (bundle.boxSpec l).B_box_sub_B_out
  hOutside_Bnar_clear := fun u hu1 _ huNot v hmem => by
    by_cases hu716 : ‖u‖ ≤ 7 / 16
    · rw [sub24_baseF_eq_extMap_le716 hEx S1 l hu716] at hmem
      have hw_le : ‖(S1.ρ l).1 • (v : Euc 2)‖ ≤ bundle.ρ_cap l := by
        rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
        exact (mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp v.2)).trans (hρ_le l)
      exact bundle.hOutside_nar_ext l u hu716 huNot ((S1.ρ l).1 • (v : Euc 2)) hw_le hmem
    · push Not at hu716
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, v)
      obtain ⟨q, hq1, hqEq⟩ := sub24_baseF_handle_eq_framing S1 l p
      have hmem_thin := sub24_baseF_handle_mem_thinned S1 l p
      have hmem_Z : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ bundle.Z_for l := by
        refine bundle.hBandCar_sub_Zfor l
          ⟨⟨q, by show (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖; rw [hq1]; exact hu716.le, hqEq.symm⟩, ?_⟩
        rcases hmem with hSh | hNk
        · left; left
          rcases hSh with ⟨z, hz, hzEq⟩
          rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
          exact ⟨z, hz.1.1, hzEq⟩
        · exact Or.inr hNk
      exact Set.disjoint_left.mp (hZfor_disj l) hmem_thin hmem_Z
  hx_not_Bnar := bundle.hx_not_Bnar l

/-- Explicit disjointness of `(G_all l).D_nar.disc` from every puncture closed ball centered
outside `Qv.swarmClosedTorusCarrier l` (in particular every `.parallelTorus` puncture ball!). -/
lemma sub24_guardData_nar_disj_notCar
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {starSet : Qv.Q.S.κ → Set M} {Z_bdry : Set M}
    {sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m}
    (bundle : Sub24PreS1NarrowBundle Qv hLift Z_bdry sph₀)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hρ_le : ∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ bundle.ρ_cap k)
    (hδ_le : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), (S1.δ k).1 j ≤ bundle.δ_cap k j)
    (hZfor_disj : ∀ k : Qv.Q.S.κ,
      Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (bundle.Z_for k))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hNotCar : (Qv.Q.S.whitney l).core ⟨(S1.C l).u j,
      mem_closedBall_zero_iff.mpr (by linarith [(S1.C l).half j, (S1.C l).radiusMax_pos j])⟩ ∉
      Qv.swarmClosedTorusCarrier l) :
    Disjoint
      (sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l).D_nar.disc
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)) :=
  (bundle.hNar_disj_notCar l j hNotCar).mono_right (Metric.closedBall_subset_closedBall (hδ_le l j))

/-- Foreign Pass-0 box disjointness from retained bases `S1.B.swarmRetainedBase S1.ρ l`. -/
lemma sub24_guardData_forBbox_disj_ret
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {starSet : Qv.Q.S.κ → Set M} {Z_bdry : Set M}
    {sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m}
    (bundle : Sub24PreS1NarrowBundle Qv hLift Z_bdry sph₀)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hZfor_disj : ∀ k : Qv.Q.S.κ,
      Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (bundle.Z_for k))
    {l m : Qv.Q.S.κ} (hml : m ≠ l) :
    Disjoint (bundle.boxSpec m).B_box (S1.B.swarmRetainedBase S1.ρ l) := by
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆
      ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (S1.ρ l).1 (S1.B.a l)) ''
        (handleToEuc4 '' Set.univ) := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
  exact ((hZfor_disj l).mono hRet_sub (bundle.hForBox_sub_Zfor l m hml)).symm

/-- **Pass-1 3-Way Classification Constructor (`sub24_mk_pass1_boxLocalClass`)**:
Unconditionally discharges `Sub24Pass1BoxLocalClass` for every `.localFill` ball `(l, j)`. -/
theorem sub24_mk_pass1_boxLocalClass
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {starSet : Qv.Q.S.κ → Set M} {Z_bdry : Set M}
    {sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m}
    (bundle : Sub24PreS1NarrowBundle Qv hLift Z_bdry sph₀)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hρ_le : ∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ bundle.ρ_cap k)
    (hδ_le : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), (S1.δ k).1 j ≤ bundle.δ_cap k j)
    (hZfor_disj : ∀ k : Qv.Q.S.κ,
      Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (bundle.Z_for k))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hnot : ¬ S1.isParTorus l j) :
    Sub24Pass1BoxLocalClass Qv hLift S1 bundle.boxSpec l j := by
  have hBaseEmpty := sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCresc_sub S1 hClear l j hnot
  rcases bundle.puncClass l j with hA | hB |
      ⟨ε_s, a, b, c, d, D_dir, hε0, hε16, hD_cl, hInSec, hStat, hForZ, hBandZ, hOth⟩
  · -- Case A: interior covered
    refine Sub24Pass1BoxLocalClass.interior_covered ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hu716, hExt⟩ := hA p.1.1 (hp.trans (hδ_le l j))
    rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
      sub24_baseF_eq_extMap_le716 hEx S1 l hu716.le]
    refine hExt ((S1.ρ l).1 • p.2.1) ?_
    rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
    exact (mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le l)
  · -- Case B: exterior
    refine Sub24Pass1BoxLocalClass.exterior ?_
    rw [Set.disjoint_left]
    rintro y hy ((((hW | hCol) | hCar) | hNS) | hBox)
    · exact Set.disjoint_left.mp hBaseEmpty hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW)))))
    · exact Set.disjoint_left.mp hBaseEmpty hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol)))))
    · rcases Set.mem_iUnion.mp hCar with ⟨m, hm⟩
      rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      by_cases hml : m = l
      · subst hml
        by_cases hp716 : ‖(p.1 : Euc 2)‖ ≤ 7 / 16
        · rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
            sub24_baseF_eq_extMap_le716 hEx S1 m hp716] at hm
          have hw_le : ‖(S1.ρ m).1 • p.2.1‖ ≤ bundle.ρ_cap m := by
            rw [norm_smul, Real.norm_of_nonneg (S1.ρ m).2.1.le]
            exact (mul_le_of_le_one_right (S1.ρ m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le m)
          exact hB p.1.1 (hp.trans (hδ_le m j)) ((S1.ρ m).1 • p.2.1) hw_le (Or.inl hm)
        · push Not at hp716
          obtain ⟨q, hq1, hqEq⟩ := sub24_baseF_handle_eq_framing S1 m p
          exact Set.disjoint_left.mp (hZfor_disj m) (sub24_baseF_handle_mem_thinned S1 m p)
            (bundle.hBandCar_sub_Zfor m
              ⟨⟨q, by show (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖; rw [hq1]; exact hp716.le, hqEq.symm⟩,
                Or.inl (Or.inl hm)⟩)
      · exact Set.disjoint_left.mp (hZfor_disj l) (sub24_baseF_handle_mem_thinned S1 l p)
          (bundle.hForCar_sub_Zfor l m hml hm)
    · exact Set.disjoint_left.mp hBaseEmpty hy (Or.inl (Or.inl (Or.inr hNS)))
    · rcases Set.mem_iUnion.mp hBox with ⟨m, hm⟩
      rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      by_cases hml : m = l
      · subst hml
        by_cases hp716 : ‖(p.1 : Euc 2)‖ ≤ 7 / 16
        · rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
            sub24_baseF_eq_extMap_le716 hEx S1 m hp716] at hm
          have hw_le : ‖(S1.ρ m).1 • p.2.1‖ ≤ bundle.ρ_cap m := by
            rw [norm_smul, Real.norm_of_nonneg (S1.ρ m).2.1.le]
            exact (mul_le_of_le_one_right (S1.ρ m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le m)
          exact hB p.1.1 (hp.trans (hδ_le m j)) ((S1.ρ m).1 • p.2.1) hw_le (Or.inr hm)
        · push Not at hp716
          obtain ⟨q, hq1, hqEq⟩ := sub24_baseF_handle_eq_framing S1 m p
          exact Set.disjoint_left.mp (hZfor_disj m) (sub24_baseF_handle_mem_thinned S1 m p)
            (bundle.hBandCar_sub_Zfor m
              ⟨⟨q, by show (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖; rw [hq1]; exact hp716.le, hqEq.symm⟩,
                Or.inl (Or.inr hm)⟩)
      · exact Set.disjoint_left.mp (hZfor_disj l) (sub24_baseF_handle_mem_thinned S1 l p)
          (bundle.hForBox_sub_Zfor l m hml hm)
  · -- Case C: sector boundary
    refine Sub24Pass1BoxLocalClass.sector_boundary ε_s a b c d D_dir hε0 hε16 hD_cl ?_ hStat ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨hu716, hExt⟩ := hInSec p.1.1 (hp.trans (hδ_le l j))
      rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
        sub24_baseF_eq_extMap_le716 hEx S1 l hu716.le]
      refine hExt ((S1.ρ l).1 • p.2.1) ?_
      rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
      exact (mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le l)
    · intro l' j' _ hne hNotInt
      rw [Set.disjoint_right]
      rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hS
      by_cases hll' : l' = l
      · subst hll'
        have hjne : j' ≠ j := fun h => hne (by subst h; rfl)
        have hNotA : ¬ ∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l').u j'‖ ≤ bundle.δ_cap l' j' →
            ‖u‖ < 7 / 16 ∧
            ∀ w : Euc 2, ‖w‖ ≤ bundle.ρ_cap l' →
              (Qv.Q.S.whitney l').extMap (euc2ProdToEuc4 (u, w)) ∈
                Qv.swarmClosedTorusCarrier l' ∪ (bundle.boxSpec l').B_box := by
          intro hA'
          apply hNotInt
          rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          obtain ⟨hu716, hExt⟩ := hA' q.1.1 (hq.trans (hδ_le l' j'))
          rw [show handleToEuc4 q = euc2ProdToEuc4 (q.1.1, q.2.1) from rfl,
            sub24_baseF_eq_extMap_le716 hEx S1 l' hu716.le]
          refine hExt ((S1.ρ l').1 • q.2.1) ?_
          rw [norm_smul, Real.norm_of_nonneg (S1.ρ l').2.1.le]
          exact (mul_le_of_le_one_right (S1.ρ l').2.1.le (mem_closedBall_zero_iff.mp q.2.2)).trans (hρ_le l')
        by_cases hp716 : ‖(p.1 : Euc 2)‖ ≤ 7 / 16
        · rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
            sub24_baseF_eq_extMap_le716 hEx S1 l' hp716] at hS
          have hw_le : ‖(S1.ρ l').1 • p.2.1‖ ≤ bundle.ρ_cap l' := by
            rw [norm_smul, Real.norm_of_nonneg (S1.ρ l').2.1.le]
            exact (mul_le_of_le_one_right (S1.ρ l').2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le l')
          exact hOth j' hjne hNotA p.1.1 (hp.trans (hδ_le l' j')) ((S1.ρ l').1 • p.2.1) hw_le hS
        · push Not at hp716
          obtain ⟨q, hq1, hqEq⟩ := sub24_baseF_handle_eq_framing S1 l' p
          exact Set.disjoint_left.mp (hZfor_disj l') (sub24_baseF_handle_mem_thinned S1 l' p)
            (hBandZ ⟨⟨q, by show (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖; rw [hq1]; exact hp716.le, hqEq.symm⟩, hS⟩)
      · exact Set.disjoint_left.mp (hZfor_disj l') (sub24_baseF_handle_mem_thinned S1 l' p)
          (hForZ l' hll' hS)

end GuardAndPass1Factory

/-! ## Section 2: Combined Pass 0 + Pass 1 + Pass 2A Driver (`< 7/20 * R`, `c_out = 1 / 256`) -/

section CombinedPass012A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **One-Call Combined Pass 0 + Pass 1 + Pass 2A Driver (`sub24_pass012A_rawFamily_narrowShell_256`)**:
Takes `B : S24CStepBRawCollars` (`< 1/4 * R`), runs:
- Pass 0 (`< 27/100 * R`, clearing `⋃ m, (bundle.boxSpec m).B_box`),
- Pass 1 (`< 3/10 * R`, clearing all `.localFill` balls via two-slope radial sectors while preserving
  `extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m, (bundle.boxSpec m).B_box`),
- Pass 2A (`< 7/20 * R`, clearing ALL Stage-1 retained bases `⋃ l, S1.B.swarmRetainedBase S1.ρ l`
  while preserving `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪ s24cLocalFillUnion S1`),
and returns `f₂ : B.Idx → Euc 2 → M` ready for Pass 2B (`Sub24Prot_03A_Pass2BParTorusClear4D`)! -/
theorem sub24_pass012A_rawFamily_narrowShell_256
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m)
    (bundle : Sub24PreS1NarrowBundle Qv hLift outCaps.toF3S2.clean.carrierUnion sph₀)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hSphTor : ∀ m l j,
      Disjoint (Set.range (sph₀ m).sphere.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D))
    (hSphForRet : ∀ m l, m ≠ l →
      Disjoint (Set.range (sph₀ m).sphere.core) (S1.B.swarmRetainedBase S1.ρ l))
    (hSphLoc : ∀ m l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint (Set.range (sph₀ m).sphere.core)
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})))
    (hρ_le : ∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ bundle.ρ_cap k)
    (hδ_le : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), (S1.δ k).1 j ≤ bundle.δ_cap k j)
    (hZfor_disj : ∀ k : Qv.Q.S.κ,
      Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (bundle.Z_for k))
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    ∃ f₂ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₂ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₂ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₂ i '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
          s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₂ i p)) <
          (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Sub24Pass1BoxLocalClass Qv hLift S1 bundle.boxSpec l j := fun l j hnot =>
    sub24_mk_pass1_boxLocalClass hEx bundle hCresc_sub S1 hClear hρ_le hδ_le hZfor_disj l j hnot
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
    sub24_pass01_rawFamily_preserve_bodyAndBoxes Qv hLift hEx.toFull outCaps S1 hCL
      bundle.boxSpec hClass C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  let G_all : ∀ l : Qv.Q.S.κ,
      Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
        (sph l).x_hit.1 (Set.range (sph l).sphere.core) := fun l =>
    sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l
  have hForBbox_ret : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (S1.B.swarmRetainedBase S1.ρ l) := fun _ _ hml =>
    sub24_guardData_forBbox_disj_ret bundle S1 hZfor_disj hml
  have hForBbox_sph : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (Set.range (sph l).sphere.core) := fun l m _ =>
    (bundle.hBout_disj_sph m l).mono_left (bundle.boxSpec m).B_box_sub_B_out
  have hBase_sub : s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ⊆
      extra05_bodyAndNeckSlabObs Qv :=
    s24cBaseObs_subset_bodyAndNeckSlab Qv hLift (sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 256))
  have hf₁_d2 : ∀ i, Disjoint (f₁ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, (G_all m).B_box) := fun i =>
    (hf₁_d i).mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hBase_sub))
  exact sub24_pass2A_rawFamily_narrowShell Qv hLift hEx.toFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClear hCL (1 / 256) sph G_all
    hForBbox_ret hForBbox_sph C0 B f₁ hf₁_c hf₁_b hf₁_d2 hf₁_s

end CombinedPass012A

#print axioms sub24_mk_pass2A_narrowGuardData
#print axioms sub24_guardData_nar_disj_notCar
#print axioms sub24_guardData_forBbox_disj_ret
#print axioms sub24_mk_pass1_boxLocalClass
#print axioms sub24_pass012A_rawFamily_narrowShell_256

end Poincare4DModern.Core
