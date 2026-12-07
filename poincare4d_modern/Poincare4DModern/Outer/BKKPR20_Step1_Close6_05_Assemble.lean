-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05_Assemble.lean (sha256 8c4a4f3b7e010d9894573d03fd9af31c29bf4dbb2dd015919af85e4fa3d9b8e0), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_01C_BeltFamily
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_03_ScheduledTwists
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_04B_LowerAndCancel
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05B_CollarFinalize
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05D_BirthBounds

/-!
# Swarm trade assembly: preparation of the shared middle level

This module establishes the simultaneous source, belt-circle and strip product
data needed by both directed trades. It does not assert the frontier theorem
before the two directed trades have actually been constructed.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- The actual regular strip around the common middle level of a leveled
wall-trapped source. No change of the source function or field is made. -/
theorem w2_swarm_middle_strip_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel S.toBoundedSpread) :
    Nonempty (W2SwarmStripProduct5D (S.F_self ∘ Subtype.val) S.F_self_smooth_int
      S.X_self (9 / 4) (((2 : Fin 5).1 : ℝ) + 1 / 2) (11 / 4)
      (S.toBoundedSpread.regular_five_levels 2)) := by
  have hN : ∀ x : CappedInterior U, ∃ N : ℕ, S.r_sm x.1 < S.slabCut (2 * N + 2) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (S.r_sm x.1)
    refine ⟨N, ?_⟩
    have h := (S.slabCut_Ioo (2 * N + 2)).1
    push_cast at h
    linarith
  have hPos : ∀ x : CappedInterior U, (9 / 4 : ℝ) ≤ S.F_self x.1 →
      S.F_self x.1 ≤ 11 / 4 → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x := by
    intro x h1 h2
    apply (S.X_self_pos x).mpr
    intro hc
    have he := hSame x hc
    change S.F_self x.1 = ((S.critIdx x).1 : ℝ) at he
    have hn : (S.critIdx x).1 < 6 := (S.critIdx x).isLt
    have hnat : (S.critIdx x).1 ≤ 2 ∨ 3 ≤ (S.critIdx x).1 := by omega
    rcases hnat with h | h
    · have h' : ((S.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast h
      linarith
    · have h' : (3 : ℝ) ≤ ((S.critIdx x).1 : ℝ) := by exact_mod_cast h
      linarith
  have hmid : ∃ x : CappedInterior U,
      (S.F_self ∘ Subtype.val) x = (((2 : Fin 5).1 : ℝ) + 1 / 2) := by
    -- The vertical segment over any point of the top end is a path from
    -- the lower to the upper boundary.
    let u := eU.symm 0
    let γ : Path (cappedBottom U u.1) (cappedTop U u) :=
      { toFun := fun t => ⟨(u.1, t), by
          change _ ∨ u.1 ∈ U
          exact Or.inr u.2⟩
        continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk (fun _ => Or.inr u.2)
        source' := rfl
        target' := rfl }
    let f : unitInterval → ℝ := S.F_self ∘ γ
    have hf : Continuous f := S.F_self_continuous.comp γ.continuous
    have h0 : f 0 = -(1 / 2 : ℝ) := by simp [f, S.F_self_bot]
    have h1 : f 1 = (11 / 2 : ℝ) := by simp [f, S.F_self_top]
    have hconn : IsPreconnected (Set.range f) := isPreconnected_range hf
    have hmid_mem : (((2 : Fin 5).1 : ℝ) + 1 / 2) ∈ Set.range f :=
      hconn.ordConnected.out ⟨0, h0⟩ ⟨1, h1⟩ (by norm_num)
    obtain ⟨t, ht⟩ := hmid_mem
    have hInt := S.toBoundedSpread.mem_cappedInterior_of_F_Ioo
      (w := γ t) (by change -(1 / 2 : ℝ) < f t; rw [ht]; norm_num)
      (by change f t < (11 / 2 : ℝ); rw [ht]; norm_num)
    exact ⟨⟨γ t, hInt⟩, ht⟩
  exact w2_swarm_wallTrapped_strip_product_5d S.F_self_smooth_int S.r_sm_smooth_int
    S.slabCut_strictMono hN (fun k => (S.δ_wall_bounds k).1) S.X_self_walls
    (by norm_num) (by norm_num)
    (fun k => S.toBoundedSpread.compact_int_band_sublevel (S.slabCut k) _ _ (by norm_num) (by norm_num))
    hPos (S.toBoundedSpread.regular_five_levels 2) hmid

/-- Simultaneously adapt the source to the exact Morse charts and obtain the
two mutually disjoint families of belt-crossing circles. The same adapted
source provides the regular strip used in the subsequent collar twists. -/
theorem w2_swarm_adapted_belt_and_strip_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (hNo05 : W2No05 S.toBoundedSpread)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.F_self = S.F_self ∧ T.critIdx = S.critIdx ∧
      let I₁ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 1}
      let I₄ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 4}
      ∃ (dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) i.1)
        (dataHi : ∀ j : I₄, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) j.1),
        (∀ i₁ i₂ : I₁, i₁ ≠ i₂ → ∀ θ₁ θ₂ : ℝ, (dataLo i₁).γ θ₁ ≠ (dataLo i₂).γ θ₂) ∧
        (∀ j₁ j₂ : I₄, j₁ ≠ j₂ → ∀ θ₁ θ₂ : ℝ, (dataHi j₁).γ θ₁ ≠ (dataHi j₂).γ θ₂) ∧
        (∀ (i : I₁) (j : I₄) (θ₁ θ₂ : ℝ), (dataLo i).γ θ₁ ≠ (dataHi j).γ θ₂) ∧
        Nonempty (W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int
          T.X_self (9 / 4) (((2 : Fin 5).1 : ℝ) + 1 / 2) (11 / 4)
          (T.toBoundedSpread.regular_five_levels 2)) := by
  obtain ⟨T, C', φ, R, hW, hr, _, _, hF, hi, hsrc, hzero, hsm, hsms, hquad, hR, hcb, _, hmodel⟩ :=
    exists_morseGrad2_adapted_structure_5d S C
  have hNo05' : W2No05 T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change (T.critIdx p).1 ≠ 0 ∧ (T.critIdx p).1 ≠ 5
    rw [hF] at hp
    rw [hi]
    exact hNo05 p hp
  have hSame' : W2SameLevel T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change T.F_self p.1 = ((T.critIdx p).1 : ℝ)
    rw [hF] at hp
    rw [hF, hi]
    exact hSame p hp
  let e : {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p} →
      {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} :=
    fun p => ⟨p.1, by rw [← hF]; exact p.2⟩
  obtain ⟨dataLo, dataHi, hlo, hhi, hcross⟩ := w2_swarm_belt_circle_family_5d T C' hNo05'
    (W2HasControlledEndPaths5D.congr_radius hEnd hr) hSame' (φ ∘ e) (R ∘ e)
    (fun p => hsrc (e p)) (fun p => hzero (e p)) (fun p => hsm (e p)) (fun p => hsms (e p))
    (fun p y hy => by
      change T.F_self ((φ (e p)).symm y).1 = T.F_self p.1.1 + morseQuad (T.critIdx p.1).1 5 y
      rw [congrFun hF ((φ (e p)).symm y).1, congrFun hF p.1.1, congrFun hi p.1]
      exact hquad (e p) y hy)
    (fun p => hR (e p)) (fun p => hcb (e p))
    (fun p y hy => by rw [hi]; exact hmodel (e p) y hy)
  exact ⟨T, C', hW, hr, hF, hi, dataLo, dataHi, hlo, hhi, hcross, w2_swarm_middle_strip_5d T hSame'⟩

#print axioms w2_swarm_middle_strip_5d
#print axioms w2_swarm_adapted_belt_and_strip_5d
end Poincare4DModern.Outer.Close6
